module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import TauCeti.Probability.Kernel.ProbabilityMeasure

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Measurable Selection of Optimal Transport Plans

This module formalizes Villani (2008), *Optimal Transport: Old and New*, Chapter 5, Corollary 5.22
(measurable selection of optimal transport plans) on Polish Borel spaces. Given a measurable space
$\Omega$, Polish Borel spaces $X$ and $Y$, a lower semicontinuous cost
$c : X \times Y \to [0, \infty]$, and a measurable family of marginal pairs
$\omega \mapsto (\mu_\omega, \nu_\omega) \in \mathcal{P}(X) \times \mathcal{P}(Y)$, there exists a
Borel measurable map $\omega \mapsto \pi_\omega \in \mathcal{P}(X \times Y)$ such that $\pi_\omega$
is an optimal transport plan between $\mu_\omega$ and $\nu_\omega$ for every $\omega \in \Omega$.
In particular, any two Markov kernels $\kappa_1 : \Omega \rightsquigarrow X$ and
$\kappa_2 : \Omega \rightsquigarrow Y$ admit a measurable optimal coupling Markov kernel
$\kappa : \Omega \rightsquigarrow X \times Y$.

The proof proceeds in two stages:
1. For a bounded continuous nonnegative cost $c_b : X \times Y \to \mathbb{R}_{\ge 0}$, gluing a
   limiting coupling with optimal couplings for the truncated metric $\min(d, 1)$ produces recovery
   plans along weakly convergent marginal sequences, proving continuity of the optimal transport
   cost functional on $\mathcal{P}(X) \times \mathcal{P}(Y)$. Consequently, the optimal coupling
   correspondence is upper hemicontinuous with nonempty compact values, hence Effros measurable, and
   the Kuratowski–Ryll-Nardzewski selection theorem yields a measurable optimal plan selector.
2. For a general lower semicontinuous cost $c : X \times Y \to [0, \infty]$, approximating $c$ from
   below by the monotone sequence of bounded Lipschitz functions `TauCeti.lscApprox c n` yields a
   sequence of measurable optimal selectors $(\pi_n)_{n \in \mathbb{N}}$. Passing to the compact
   cluster-point correspondence $C(\omega) = \bigcap_{N \in \mathbb{N}}
   \overline{\{\pi_{N+k}(\omega) \mid k \in \mathbb{N}\}}$ preserves nonemptiness, closedness,
   and Effros measurability while guaranteeing optimality of every cluster point by weak stability
   of optimal transport plans.

## Main declarations

- `MeasureTheory.continuous_transportCost_of_continuous_bounded`: continuity of the optimal
  transport cost on $\mathcal{P}(X) \times \mathcal{P}(Y)$ for bounded continuous costs.
- `MeasureTheory.upperHemicontinuous_setOfPred_isOptimalCoupling_of_continuous_bounded`,
  `MeasureTheory.exists_measurable_isOptimalCoupling_of_continuous_bounded`: upper hemicontinuity
  and measurable optimal plan selection for bounded continuous costs.
- `MeasureTheory.exists_measurable_isOptimalCoupling`,
  `MeasureTheory.exists_measurable_isOptimalCoupling_pair`,
  `MeasureTheory.measurableOptimalCoupling`,
  `MeasureTheory.measurableOptimalCoupling_measurable`,
  `MeasureTheory.measurableOptimalCoupling_isOptimalCoupling`: Villani's measurable selection
  theorem for lower semicontinuous costs on Polish Borel spaces and its extracted selector.
- `MeasureTheory.optimalCouplingKernel`,
  `MeasureTheory.optimalCouplingKernel_apply`,
  `MeasureTheory.isMarkovKernel_optimalCouplingKernel`,
  `MeasureTheory.optimalCouplingKernel_isOptimalCoupling`: measurable optimal coupling Markov
  kernel for two Markov kernels.
- `MeasureTheory.exists_measurable_isOptimalCoupling_of_continuous_nonneg`,
  `MeasureTheory.optimalCouplingKernelOfContinuousNonneg`,
  `MeasureTheory.optimalCouplingKernelOfContinuousNonneg_apply`,
  `MeasureTheory.isMarkovKernel_optimalCouplingKernelOfContinuousNonneg`,
  `MeasureTheory.optimalCouplingKernelOfContinuousNonneg_isOptimalCoupling`: specialization to
  real-valued continuous nonnegative costs.
- `MeasureTheory.optimalCouplingKernel_deterministic_eq`,
  `MeasureTheory.lintegral_optimalCouplingKernel_deterministic`,
  `MeasureTheory.exists_measurable_isOptimalCoupling_graphPlan_of_ae_eq_zero`,
  `MeasureTheory.exists_measurable_isOptimalCoupling_diagonal`,
  `MeasureTheory.not_lowerSemicontinuous_transportCost_indicator_diagonal`: Dirac–Dirac and
  deterministic graph-map base cases together with a sharpness counterexample when lower
  semicontinuity of the cost fails.

## References

* Gennaro Auricchio, *On the Pythagorean Structure of the Optimal Transport for Separable Cost
  Functions*, arXiv:2105.07278 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section BoundedContinuous

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private noncomputable def tripleGlueMeasure
    (α : Measure (X × X))
    (π : ProbabilityMeasure (X × Y))
    (β : Measure (Y × Y)) [IsProbabilityMeasure β]
    (hαπ : α.snd = π.toMeasure.fst) (hπβ : π.toMeasure.snd = β.fst) :
    Measure ((X × X) × Y × Y) :=
  let γ₁ := (MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := α) (σ := π.toMeasure)
    hαπ).choose
  let γ₁' : Measure ((X × X) × Y) := γ₁.map MeasurableEquiv.prodAssoc.symm
  have hγ₁_spec := (MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := α) (σ :=
    π.toMeasure)
    hαπ).choose_spec
  have hγ₁'_snd : γ₁'.snd = β.fst := by
    have h1 : γ₁'.snd = γ₁.snd.snd := by
      rw [Measure.snd, Measure.snd, Measure.snd,
        Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.symm.measurable,
        Measure.map_map measurable_snd measurable_snd]
      rfl
    rw [h1, hγ₁_spec.2, hπβ]
  (MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := γ₁') (σ := β) hγ₁'_snd).choose

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
private lemma tripleGlueMeasure_properties
    (α : Measure (X × X))
    (π : ProbabilityMeasure (X × Y))
    (β : Measure (Y × Y)) [IsProbabilityMeasure β]
    (hαπ : α.snd = π.toMeasure.fst) (hπβ : π.toMeasure.snd = β.fst) :
    let Γ := tripleGlueMeasure α π β hαπ hπβ
    IsProbabilityMeasure Γ ∧
      Γ.map (fun w ↦ w.1) = α ∧
      Γ.map (fun w ↦ (w.1.2, w.2.1)) = π.toMeasure ∧
      Γ.map (fun w ↦ w.2) = β ∧
      TauCeti.IsCoupling (Γ.map fun w ↦ (w.1.1, w.2.2)) α.fst β.snd := by
  dsimp only [tripleGlueMeasure]
  set γ₁ := (MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := α) (σ := π.toMeasure)
    hαπ).choose
  have hγ₁ := (MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := α) (σ := π.toMeasure)
    hαπ).choose_spec
  set γ₁' : Measure ((X × X) × Y) := γ₁.map MeasurableEquiv.prodAssoc.symm
  have hγ₁'_snd : γ₁'.snd = β.fst := by
    have h1 : γ₁'.snd = γ₁.snd.snd := by
      rw [Measure.snd, Measure.snd, Measure.snd,
        Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.symm.measurable,
        Measure.map_map measurable_snd measurable_snd]
      rfl
    rw [h1, hγ₁.2, hπβ]
  set Γ := (MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := γ₁') (σ :=
    β) hγ₁'_snd).choose
  have hΓ := (MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := γ₁') (σ := β)
    hγ₁'_snd).choose_spec
  have hΓ_prob : IsProbabilityMeasure Γ := by
    refine ⟨?_⟩
    have huniv : Γ univ = Γ.snd univ := by
      rw [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ]
      simp
    rw [huniv, hΓ.2, measure_univ]
  have hΓ_α : Γ.map (fun w ↦ w.1) = α := by
    have hcomp : (fun w : (X × X) × Y × Y ↦ w.1) =
        Prod.fst ∘ (Prod.map id Prod.fst) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hΓ.1]
    dsimp only [γ₁']
    rw [Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable]
    have hcomp2 : (Prod.fst ∘ (MeasurableEquiv.prodAssoc.symm : X × X × Y → (X × X) × Y)) =
        Prod.map id Prod.fst := funext fun _ ↦ rfl
    rw [hcomp2, hγ₁.1]
  have hΓ_π : Γ.map (fun w ↦ (w.1.2, w.2.1)) = π.toMeasure := by
    have hcomp : (fun w : (X × X) × Y × Y ↦ (w.1.2, w.2.1)) =
        (fun p : (X × X) × Y ↦ (p.1.2, p.2)) ∘ (Prod.map id Prod.fst) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_fst), hΓ.1]
    dsimp only [γ₁']
    rw [Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.symm.measurable]
    have hcomp2 : ((fun p : (X × X) × Y ↦ (p.1.2, p.2)) ∘
        (MeasurableEquiv.prodAssoc.symm : X × X × Y → (X × X) × Y)) = Prod.snd := rfl
    rw [hcomp2, ← Measure.snd, hγ₁.2]
  have hΓ_β : Γ.map (fun w ↦ w.2) = β := hΓ.2
  have h_coup : TauCeti.IsCoupling (Γ.map fun w ↦ (w.1.1, w.2.2)) α.fst β.snd := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      have h1 : Prod.fst ∘ (fun w : (X × X) × Y × Y ↦ (w.1.1, w.2.2)) =
          Prod.fst ∘ (fun w : (X × X) × Y × Y ↦ w.1) := rfl
      rw [h1, ← Measure.map_map measurable_fst measurable_fst, hΓ_α, Measure.fst]
    · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
      have h2 : Prod.snd ∘ (fun w : (X × X) × Y × Y ↦ (w.1.1, w.2.2)) =
          Prod.snd ∘ (fun w : (X × X) × Y × Y ↦ w.2) := rfl
      rw [h2, ← Measure.map_map measurable_snd measurable_snd, hΓ_β, Measure.snd]
  exact ⟨hΓ_prob, hΓ_α, hΓ_π, hΓ_β, h_coup⟩

private lemma hasRecoveryPlans_of_continuous_bounded
    {c : X × Y → ℝ≥0} (hc : Continuous c) {M : ℝ≥0} (hM : ∀ z, c z ≤ M)
    {μs : ℕ → ProbabilityMeasure X} {νs : ℕ → ProbabilityMeasure Y}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν)) :
    TauCeti.HasRecoveryPlans atTop (fun _ z ↦ (c z : ℝ≥0∞)) μs νs
      (fun z ↦ (c z : ℝ≥0∞)) μ ν := by
  let mX : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let mY : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let dX : X × X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (min (@dist X _ z.1 z.2) 1)
  let dY : Y × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (min (@dist Y _ z.1 z.2) 1)
  have hdX_lsc : LowerSemicontinuous dX :=
    (ENNReal.continuous_ofReal.comp
      ((@continuous_dist X _).min continuous_const)).lowerSemicontinuous
  have hdY_lsc : LowerSemicontinuous dY :=
    (ENNReal.continuous_ofReal.comp
      ((@continuous_dist Y _).min continuous_const)).lowerSemicontinuous
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hdX_eq :
      dX = fun z : X × X ↦ ENNReal.ofReal (min (@dist X _ z.1 z.2) (2 * ((1 : ℝ) / 2))) := by
    ext z
    simp [dX]
  have hdY_eq :
      dY = fun z : Y × Y ↦ ENNReal.ofReal (min (@dist Y _ z.1 z.2) (2 * ((1 : ℝ) / 2))) := by
    ext z
    simp [dY]
  have hdX_tendsto :
      Tendsto (fun k ↦ TauCeti.transportCost dX (μs k).toMeasure μ.toMeasure) atTop (𝓝 0) := by
    rw [hdX_eq]
    exact (@TauCeti.tendsto_probabilityMeasure_iff_transportCost_truncated_dist X
      mX.toPseudoMetricSpace _ _ _ ℕ atTop μs μ (1 / 2) hR).mp hμ
  have hdY_tendsto_raw :
      Tendsto (fun k ↦ TauCeti.transportCost dY (νs k).toMeasure ν.toMeasure) atTop (𝓝 0) := by
    rw [hdY_eq]
    exact (@TauCeti.tendsto_probabilityMeasure_iff_transportCost_truncated_dist Y
      mY.toPseudoMetricSpace _ _ _ ℕ atTop νs ν (1 / 2) hR).mp hν
  have hdY_tendsto :
      Tendsto (fun k ↦ TauCeti.transportCost dY ν.toMeasure (νs k).toMeasure) atTop (𝓝 0) := by
    have hcomm : ∀ k, TauCeti.transportCost dY ν.toMeasure (νs k).toMeasure =
        TauCeti.transportCost dY (νs k).toMeasure ν.toMeasure := fun k ↦
      TauCeti.transportCost_comm (fun y₁ y₂ ↦ by simp [dY, @dist_comm Y _]) _ _
    simp_rw [hcomm]
    exact hdY_tendsto_raw
  refine ⟨fun {π} hπ ↦ ?_⟩
  have hα_ex : ∀ k, ∃ α, TauCeti.IsOptimalCoupling dX α (μs k).toMeasure μ.toMeasure := fun k ↦
    TauCeti.exists_isOptimalCoupling (μs k).toMeasure μ.toMeasure hdX_lsc
  have hβ_ex : ∀ k, ∃ β, TauCeti.IsOptimalCoupling dY β ν.toMeasure (νs k).toMeasure := fun k ↦
    TauCeti.exists_isOptimalCoupling ν.toMeasure (νs k).toMeasure hdY_lsc
  choose αs hαs using hα_ex
  choose βs hβs using hβ_ex
  have hα_prob : ∀ k, IsProbabilityMeasure (αs k) := fun k ↦
    (hαs k).toIsCoupling.isProbabilityMeasure
  have hβ_prob : ∀ k, IsProbabilityMeasure (βs k) := fun k ↦
    (hβs k).toIsCoupling.isProbabilityMeasure
  let Γs : ℕ → Measure ((X × X) × Y × Y) := fun k ↦
    have := hα_prob k
    have := hβ_prob k
    tripleGlueMeasure (αs k) π (βs k)
      ((hαs k).toIsCoupling.snd_eq.trans hπ.fst_eq.symm)
      (hπ.snd_eq.trans (hβs k).toIsCoupling.fst_eq.symm)
  have hΓs_props : ∀ k,
      IsProbabilityMeasure (Γs k) ∧
        (Γs k).map (fun w ↦ w.1) = αs k ∧
        (Γs k).map (fun w ↦ (w.1.2, w.2.1)) = π.toMeasure ∧
        (Γs k).map (fun w ↦ w.2) = βs k ∧
        TauCeti.IsCoupling ((Γs k).map fun w ↦ (w.1.1, w.2.2))
          (μs k).toMeasure (νs k).toMeasure := fun k ↦ by
    have := hα_prob k
    have := hβ_prob k
    have h := tripleGlueMeasure_properties (αs k) π (βs k)
      ((hαs k).toIsCoupling.snd_eq.trans hπ.fst_eq.symm)
      (hπ.snd_eq.trans (hβs k).toIsCoupling.fst_eq.symm)
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    simpa only [(hαs k).toIsCoupling.fst_eq, (hβs k).toIsCoupling.snd_eq] using h.2.2.2.2
  let πs : ℕ → ProbabilityMeasure (X × Y) := fun k ↦
    ⟨(Γs k).map fun w ↦ (w.1.1, w.2.2), (hΓs_props k).2.2.2.2.isProbabilityMeasure⟩
  have h_test : ∀ g : BoundedContinuousFunction (X × Y) ℝ,
      Tendsto (fun k ↦ ∫ z, g z ∂(πs k).toMeasure) atTop (𝓝 (∫ z, g z ∂π.toMeasure)) := by
    intro g
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B : ℝ := ‖g‖
    have hB : 0 ≤ B := norm_nonneg g
    let η' : ℝ := ε / 2
    have hη' : 0 < η' := half_pos hε
    let η : ℝ := ε / (12 * B + 6)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨K, -, hK_comp, hK_compl⟩ :=
      (MeasurableSet.univ (α := X × Y)).exists_isCompact_lt_add
        (μ := π.toMeasure) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hη).ne'
    have hK_compl' : π.toMeasure Kᶜ < ENNReal.ofReal η := by
      rw [measure_compl hK_comp.isClosed.measurableSet (measure_ne_top _ _)]
      exact ENNReal.sub_lt_of_lt_add (measure_mono (subset_univ K)) (by rwa [add_comm] at hK_compl)
    have h_loc : ∀ z : X × Y, ∃ r : ℝ, 0 < r ∧
        ∀ z' : X × Y, dist z' z < r → |g z' - g z| < η' / 2 := fun z ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp g.continuous z (η' / 2) (half_pos hη')
      exact ⟨r, hr, fun z' hz' ↦ by simpa only [Real.dist_eq] using @hball z' hz'⟩
    choose r hr_pos hr_ball using h_loc
    obtain ⟨s, _, hs_fin, hs_cov⟩ := hK_comp.elim_finite_subcover_image
      (fun z _ ↦ Metric.isOpen_ball (x := z) (ε := r z / 2))
      (fun z _ ↦ mem_biUnion (mem_univ z) (Metric.mem_ball_self (half_pos (hr_pos z))))
    let sf : Finset (X × Y) := hs_fin.toFinset
    let δ : ℝ := if hsf : sf.Nonempty then min 1 (sf.inf' hsf fun z ↦ r z / 2) else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hsf
      · refine lt_min zero_lt_one ?_
        rw [Finset.lt_inf'_iff]
        exact fun z _ ↦ half_pos (hr_pos z)
      · exact zero_lt_one
    have hδ_le_one : δ ≤ 1 := by
      dsimp only [δ]
      split_ifs with hsf
      · exact min_le_left _ _
      · exact le_rfl
    have h_unif : ∀ z ∈ K, ∀ z' : X × Y, dist z' z < δ → |g z' - g z| ≤ η' := by
      intro z hzK z' hz'
      obtain ⟨z₀, hz₀s, hz_ball⟩ := mem_iUnion₂.mp (hs_cov hzK)
      rw [Metric.mem_ball] at hz_ball
      have hz₀sf : z₀ ∈ sf := hs_fin.mem_toFinset.mpr hz₀s
      have hsf : sf.Nonempty := ⟨z₀, hz₀sf⟩
      have hδ_z₀ : δ ≤ r z₀ / 2 := by
        dsimp only [δ]
        split_ifs
        exact (min_le_right _ _).trans (Finset.inf'_le _ hz₀sf)
      have hz'_z₀ : dist z' z₀ < r z₀ :=
        (dist_triangle z' z z₀).trans_lt (by linarith)
      have hz_z₀ : dist z z₀ < r z₀ := hz_ball.trans (half_lt_self (hr_pos z₀))
      calc |g z' - g z| ≤ |g z' - g z₀| + |g z₀ - g z| := abs_sub_le _ _ _
        _ = |g z' - g z₀| + |g z - g z₀| := by congr 1; exact abs_sub_comm (g z₀) (g z)
        _ ≤ η' / 2 + η' / 2 := add_le_add (hr_ball z₀ z' hz'_z₀).le (hr_ball z₀ z hz_z₀).le
        _ = η' := add_halves η'
    have hδ_enn_pos : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ_pos
    have hδ_enn_ne_top : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hX_small : ∀ᶠ k in atTop,
        TauCeti.transportCost dX (μs k).toMeasure μ.toMeasure <
          ENNReal.ofReal η * ENNReal.ofReal δ :=
      hdX_tendsto.eventually (gt_mem_nhds (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη).ne'
        hδ_enn_pos.ne'))
    have hY_small : ∀ᶠ k in atTop,
        TauCeti.transportCost dY ν.toMeasure (νs k).toMeasure <
          ENNReal.ofReal η * ENNReal.ofReal δ :=
      hdY_tendsto.eventually (gt_mem_nhds (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη).ne'
        hδ_enn_pos.ne'))
    filter_upwards [hX_small, hY_small] with k hkX hkY
    have : IsProbabilityMeasure (Γs k) := (hΓs_props k).1
    have : IsProbabilityMeasure (αs k) := hα_prob k
    have : IsProbabilityMeasure (βs k) := hβ_prob k
    let projNew : (X × X) × Y × Y → X × Y := fun w ↦ (w.1.1, w.2.2)
    let projOld : (X × X) × Y × Y → X × Y := fun w ↦ (w.1.2, w.2.1)
    have h_int_new : ∫ z, g z ∂(πs k).toMeasure = ∫ w, g (projNew w) ∂(Γs k) :=
      integral_map (by fun_prop) g.continuous.aestronglyMeasurable
    have h_int_old : ∫ z, g z ∂π.toMeasure = ∫ w, g (projOld w) ∂(Γs k) := by
      rw [← (hΓs_props k).2.2.1]
      exact integral_map (by fun_prop) g.continuous.aestronglyMeasurable
    have h_meas_X : (Γs k) {w | δ ≤ @dist X _ w.1.1 w.1.2} < ENNReal.ofReal η := by
      have h_eq : {w : (X × X) × Y × Y | δ ≤ @dist X _ w.1.1 w.1.2} =
          Prod.fst ⁻¹' (dX ⁻¹' Set.Ici (ENNReal.ofReal δ)) := by
        ext w
        simp only [mem_ofPred_eq, mem_preimage, mem_Ici, dX]
        rw [ENNReal.ofReal_le_ofReal_iff (le_min dist_nonneg zero_le_one),
          le_min_iff, and_iff_left hδ_le_one]
      rw [h_eq, ← Measure.map_apply measurable_fst (hdX_lsc.measurable measurableSet_Ici),
        (hΓs_props k).2.1]
      refine (meas_ge_le_lintegral_div hdX_lsc.measurable.aemeasurable hδ_enn_pos.ne'
        hδ_enn_ne_top).trans_lt ?_
      rw [(hαs k).lintegral_eq]
      exact (ENNReal.div_lt_iff (Or.inl hδ_enn_pos.ne') (Or.inl hδ_enn_ne_top)).2 hkX
    have h_meas_Y : (Γs k) {w | δ ≤ @dist Y _ w.2.2 w.2.1} < ENNReal.ofReal η := by
      have h_eq : {w : (X × X) × Y × Y | δ ≤ @dist Y _ w.2.2 w.2.1} =
          Prod.snd ⁻¹' (dY ⁻¹' Set.Ici (ENNReal.ofReal δ)) := by
        ext w
        simp only [mem_ofPred_eq, mem_preimage, mem_Ici, dY, @dist_comm Y _ w.2.2 w.2.1]
        rw [ENNReal.ofReal_le_ofReal_iff (le_min dist_nonneg zero_le_one),
          le_min_iff, and_iff_left hδ_le_one]
      rw [h_eq, ← Measure.map_apply measurable_snd (hdY_lsc.measurable measurableSet_Ici),
        (hΓs_props k).2.2.2.1]
      refine (meas_ge_le_lintegral_div hdY_lsc.measurable.aemeasurable hδ_enn_pos.ne'
        hδ_enn_ne_top).trans_lt ?_
      rw [(hβs k).lintegral_eq]
      exact (ENNReal.div_lt_iff (Or.inl hδ_enn_pos.ne') (Or.inl hδ_enn_ne_top)).2 hkY
    let E : Set ((X × X) × Y × Y) :=
      {w | projOld w ∉ K} ∪
        ({w | δ ≤ @dist X _ w.1.1 w.1.2} ∪ {w | δ ≤ @dist Y _ w.2.2 w.2.1})
    have hE_meas : MeasurableSet E := by
      have h1 : MeasurableSet {w : (X × X) × Y × Y | projOld w ∉ K} :=
        hK_comp.isClosed.isOpen_compl.measurableSet.preimage (by fun_prop)
      have h2 : MeasurableSet {w : (X × X) × Y × Y | δ ≤ @dist X _ w.1.1 w.1.2} :=
        ((@continuous_dist X _).measurable.comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))
          measurableSet_Ici
      have h3 : MeasurableSet {w : (X × X) × Y × Y | δ ≤ @dist Y _ w.2.2 w.2.1} :=
        ((@continuous_dist Y _).measurable.comp
          ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
          measurableSet_Ici
      exact h1.union (h2.union h3)
    have hE_mass : (Γs k).real E ≤ 3 * η := by
      have h1 : (Γs k) {w | projOld w ∉ K} < ENNReal.ofReal η := by
        have hpre : {w | projOld w ∉ K} = projOld ⁻¹' Kᶜ := rfl
        rw [hpre, ← Measure.map_apply (by fun_prop) hK_comp.isClosed.measurableSet.compl,
          (hΓs_props k).2.2.1]
        exact hK_compl'
      have hsum : (Γs k) E ≤ ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal η) :=
        (measure_union_le _ _).trans
          (add_le_add h1.le ((measure_union_le _ _).trans (add_le_add h_meas_X.le h_meas_Y.le)))
      have hreal : (Γs k).real E ≤
          (ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal η)).toReal :=
        ENNReal.toReal_mono (by finiteness) hsum
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),
        ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hη.le] at hreal
      linarith
    have h_int_new_bound : Integrable (fun w ↦ g (projNew w)) (Γs k) :=
      Integrable.of_bound (g.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable
        ‖g‖ (Eventually.of_forall fun w ↦ g.norm_coe_le_norm _)
    have h_int_old_bound : Integrable (fun w ↦ g (projOld w)) (Γs k) :=
      Integrable.of_bound (g.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable
        ‖g‖ (Eventually.of_forall fun w ↦ g.norm_coe_le_norm _)
    have h_int_abs : Integrable (fun w ↦ |g (projNew w) - g (projOld w)|) (Γs k) :=
      (h_int_new_bound.sub h_int_old_bound).norm
    rw [Real.dist_eq, h_int_new, h_int_old, ← integral_sub h_int_new_bound h_int_old_bound]
    calc |∫ w, (g (projNew w) - g (projOld w)) ∂(Γs k)|
        ≤ ∫ w, |g (projNew w) - g (projOld w)| ∂(Γs k) := abs_integral_le_integral_abs
      _ = ∫ w in E, |g (projNew w) - g (projOld w)| ∂(Γs k) +
            ∫ w in Eᶜ, |g (projNew w) - g (projOld w)| ∂(Γs k) :=
          (integral_add_compl hE_meas h_int_abs).symm
      _ ≤ (2 * B) * (Γs k).real E + η' * (Γs k).real Eᶜ := by
          refine add_le_add ?_ ?_
          · refine (setIntegral_mono_on h_int_abs.integrableOn
              (integrable_const (2 * B)).integrableOn hE_meas fun w _ ↦ ?_).trans_eq ?_
            · calc |g (projNew w) - g (projOld w)| ≤ |g (projNew w)| + |g (projOld w)| :=
                    abs_sub _ _
                _ ≤ B + B := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
                _ = 2 * B := by ring
            · rw [setIntegral_const, smul_eq_mul, mul_comm]
          · refine (setIntegral_mono_on h_int_abs.integrableOn
              (integrable_const η').integrableOn hE_meas.compl fun w hwE ↦ ?_).trans_eq ?_
            · simp only [E, mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hwE
              refine h_unif (projOld w) hwE.1 (projNew w) ?_
              rw [Prod.dist_eq, max_lt_iff]
              exact ⟨hwE.2.1, hwE.2.2⟩
            · rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (2 * B) * (3 * η) + η' * 1 := by
          refine add_le_add (mul_le_mul_of_nonneg_left hE_mass (by positivity))
            (mul_le_mul_of_nonneg_left ?_ hη'.le)
          have hle1 : (Γs k) Eᶜ ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
          exact ENNReal.toReal_mono ENNReal.one_ne_top hle1
      _ < ε := by
          have hpos : 0 < 12 * B + 6 := by linarith
          have hmul : (2 * B) * (3 * η) < ε / 2 := by
            dsimp only [η]
            rw [show (2 * B) * (3 * (ε / (12 * B + 6))) = (6 * B * ε) / (12 * B + 6) by ring,
              div_lt_div_iff₀ hpos (by norm_num)]
            linarith
          dsimp only [η']
          linarith
  refine ⟨πs, Eventually.of_forall fun k ↦ (hΓs_props k).2.2.2.2,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h_test, ?_⟩
  let g₀ : BoundedContinuousFunction (X × Y) ℝ :=
    ⟨⟨fun z ↦ (c z : ℝ), NNReal.continuous_coe.comp hc⟩, M, fun z₁ z₂ ↦ by
      rw [Real.dist_eq, abs_le]
      refine ⟨?_, ?_⟩
      · have h0 : (0 : ℝ) ≤ c z₁ := (c z₁).coe_nonneg
        have hM₂ : (c z₂ : ℝ) ≤ M := hM z₂
        linarith
      · have h0 : (0 : ℝ) ≤ c z₂ := (c z₂).coe_nonneg
        have hM₁ : (c z₁ : ℝ) ≤ M := hM z₁
        linarith⟩
  have h_lim_c : Tendsto (fun k ↦ ∫⁻ z, (c z : ℝ≥0∞) ∂(πs k).toMeasure) atTop
      (𝓝 (∫⁻ z, (c z : ℝ≥0∞) ∂π.toMeasure)) := by
    have h_real := (ENNReal.continuous_ofReal.tendsto _).comp (h_test g₀)
    have h_eq : ∀ ρ : ProbabilityMeasure (X × Y),
        ENNReal.ofReal (∫ z, g₀ z ∂ρ.toMeasure) = ∫⁻ z, (c z : ℝ≥0∞) ∂ρ.toMeasure := by
      intro ρ
      rw [ofReal_integral_eq_lintegral_ofReal (g₀.integrable _)
        (Eventually.of_forall fun z ↦ (c z).coe_nonneg)]
      exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
    simpa only [Function.comp_def, h_eq] using h_real
  exact h_lim_c.limsup_eq.le

/-- On Polish Borel spaces $X$ and $Y$, the optimal transport cost functional
$(\mu, \nu) \mapsto \mathcal{T}_c(\mu, \nu)$ of any bounded continuous cost
$c : X \times Y \to \mathbb{R}_{\ge 0}$ is continuous for the weak topology on
$\mathcal{P}(X) \times \mathcal{P}(Y)$. -/
theorem continuous_transportCost_of_continuous_bounded
    {c : X × Y → ℝ≥0} (hc : Continuous c) {M : ℝ≥0} (hM : ∀ z, c z ≤ M) :
    Continuous fun q : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) q.1.toMeasure q.2.toMeasure := by
  let c' : X × Y → ℝ≥0∞ := fun z ↦ (c z : ℝ≥0∞)
  have hc' : LowerSemicontinuous c' := (ENNReal.continuous_coe.comp hc).lowerSemicontinuous
  refine continuous_iff_seqContinuous.mpr fun {qs} {q} hqs ↦ ?_
  exact TauCeti.tendsto_transportCost_of_polishSpace
    (TauCeti.isCostLiminfStable_const hc')
    (hasRecoveryPlans_of_continuous_bounded hc hM
      ((continuous_fst.tendsto q).comp hqs) ((continuous_snd.tendsto q).comp hqs))
    ((continuous_fst.tendsto q).comp hqs) ((continuous_snd.tendsto q).comp hqs)

/-- On Polish Borel spaces $X$ and $Y$, for any bounded continuous cost
$c : X \times Y \to \mathbb{R}_{\ge 0}$, the set-valued map sending $(\mu, \nu) \in
\mathcal{P}(X) \times \mathcal{P}(Y)$ to the set of optimal transport plans for $(\mu, \nu)$ is
upper hemicontinuous. -/
theorem upperHemicontinuous_setOfPred_isOptimalCoupling_of_continuous_bounded
    {c : X × Y → ℝ≥0} (hc : Continuous c) {M : ℝ≥0} (hM : ∀ z, c z ≤ M) :
    UpperHemicontinuous fun q : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      {π : ProbabilityMeasure (X × Y) |
        TauCeti.IsOptimalCoupling (fun z ↦ (c z : ℝ≥0∞))
          π.toMeasure q.1.toMeasure q.2.toMeasure} := by
  let c' : X × Y → ℝ≥0∞ := fun z ↦ (c z : ℝ≥0∞)
  have hc' : LowerSemicontinuous c' := (ENNReal.continuous_coe.comp hc).lowerSemicontinuous
  let Φ : ProbabilityMeasure X × ProbabilityMeasure Y → Set (ProbabilityMeasure (X × Y)) :=
    fun q ↦ {π | TauCeti.IsOptimalCoupling c' π.toMeasure q.1.toMeasure q.2.toMeasure}
  have h_open : ∀ (q : ProbabilityMeasure X × ProbabilityMeasure Y)
      (U : Set (ProbabilityMeasure (X × Y))), IsOpen U → Φ q ⊆ U → ∀ᶠ q' in 𝓝 q, Φ q' ⊆ U := by
    intro q U hU hΦU
    by_contra hnot
    have hfreq : ∃ᶠ q' in 𝓝 q, ¬ Φ q' ⊆ U := Filter.not_eventually.mp hnot
    have hmem_clos : q ∈ closure {q' | ¬ Φ q' ⊆ U} := mem_closure_iff_frequently.mpr hfreq
    obtain ⟨qs, hqs_mem, hqs⟩ := mem_closure_iff_seq_limit.mp hmem_clos
    have hπ_ex : ∀ k, ∃ π, π ∈ Φ (qs k) ∧ π ∉ U := fun k ↦ Set.not_subset.mp (hqs_mem k)
    choose πs hπs_opt hπs_notU using hπ_ex
    have hval : limsup (fun k ↦ TauCeti.transportCost c' (qs k).1.toMeasure (qs k).2.toMeasure)
        atTop ≤ TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure :=
      (((continuous_transportCost_of_continuous_bounded hc hM).tendsto q).comp hqs).limsup_eq.le
    obtain ⟨π, φ, hφ, hconv, hπ_opt⟩ := TauCeti.exists_isOptimalCoupling_tendsto_of_polishSpace
      (TauCeti.isCostLiminfStable_const hc') hval
      ((continuous_fst.tendsto q).comp hqs) ((continuous_snd.tendsto q).comp hqs)
      (Eventually.of_forall hπs_opt)
    have hπU : π ∈ U := hΦU hπ_opt
    have hπ_notU : π ∈ Uᶜ := hU.isClosed_compl.mem_of_tendsto hconv
      (Eventually.of_forall fun k ↦ hπs_notU (φ k))
    exact hπ_notU hπU
  intro q S hS
  obtain ⟨U, hU_open, hΦU, hUS⟩ := mem_nhdsSet_iff_exists.mp hS
  filter_upwards [h_open q U hU_open hΦU] with q' hq'
  exact Filter.mem_of_superset (hU_open.mem_nhdsSet.mpr hq') hUS

/-- Measurable selection of optimal transport plans for bounded continuous nonnegative costs on
Polish Borel spaces. -/
theorem exists_measurable_isOptimalCoupling_of_continuous_bounded
    {Ω : Type*} [MeasurableSpace Ω]
    {c : X × Y → ℝ≥0} (hc : Continuous c) {M : ℝ≥0} (hM : ∀ z, c z ≤ M)
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y} (hf : Measurable f) :
    ∃ π : Ω → ProbabilityMeasure (X × Y),
      Measurable π ∧
        ∀ ω, TauCeti.IsOptimalCoupling (fun z ↦ (c z : ℝ≥0∞))
          (π ω).toMeasure (f ω).1.toMeasure (f ω).2.toMeasure := by
  let c' : X × Y → ℝ≥0∞ := fun z ↦ (c z : ℝ≥0∞)
  have hc' : LowerSemicontinuous c' := (ENNReal.continuous_coe.comp hc).lowerSemicontinuous
  let Φ : ProbabilityMeasure X × ProbabilityMeasure Y → Set (ProbabilityMeasure (X × Y)) :=
    fun q ↦ {π | TauCeti.IsOptimalCoupling c' π.toMeasure q.1.toMeasure q.2.toMeasure}
  have hΦ_ne : ∀ q, (Φ q).Nonempty := fun q ↦ by
    obtain ⟨π, hπ⟩ := TauCeti.exists_coupling_isOptimalCoupling q.1 q.2 hc'
    exact ⟨π.val, hπ⟩
  have hΦ_closed : ∀ q, IsClosed (Φ q) := fun q ↦
    (TauCeti.isCompact_setOfPred_isOptimalCoupling isTightMeasureSet_singleton
      isTightMeasureSet_singleton hc').isClosed
  have hΦ_effros : IsEffrosMeasurable Φ :=
    (upperHemicontinuous_setOfPred_isOptimalCoupling_of_continuous_bounded hc hM).isEffrosMeasurable
  let sel := MeasureTheory.measurableSelection hΦ_ne hΦ_closed hΦ_effros
  exact ⟨sel ∘ f, (MeasureTheory.measurable_measurableSelection hΦ_ne hΦ_closed hΦ_effros).comp hf,
    fun ω ↦ MeasureTheory.measurableSelection_mem hΦ_ne hΦ_closed hΦ_effros (f ω)⟩

end BoundedContinuous

section ClusterDef

private noncomputable def planClusterSet
    {Ω X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (πs : ℕ → Ω → ProbabilityMeasure (X × Y)) (ω : Ω) : Set (ProbabilityMeasure (X × Y)) :=
  ⋂ N : ℕ, closure (Set.range fun k : ℕ ↦ πs (N + k) ω)

private lemma planClusterSet_isClosed
    {Ω X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (πs : ℕ → Ω → ProbabilityMeasure (X × Y)) (ω : Ω) :
    IsClosed (planClusterSet πs ω) :=
  isClosed_iInter fun _ ↦ isClosed_closure

end ClusterDef

section MainSelection

variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace Ω] in
private lemma planClusterSet_nonempty
    {πs : ℕ → Ω → ProbabilityMeasure (X × Y)}
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y}
    (hcoup : ∀ n ω, TauCeti.IsCoupling (πs n ω).toMeasure (f ω).1.toMeasure (f ω).2.toMeasure)
    (ω : Ω) :
    (planClusterSet πs ω).Nonempty := by
  let F : ℕ → Set (ProbabilityMeasure (X × Y)) := fun N ↦
    closure (Set.range fun k : ℕ ↦ πs (N + k) ω)
  have hF_anti : Antitone F := by
    intro N M hNM
    refine closure_mono ?_
    rintro - ⟨k, rfl⟩
    refine ⟨(M - N) + k, ?_⟩
    dsimp only
    have hidx : N + ((M - N) + k) = M + k := by omega
    rw [hidx]
  have hF_ne : ∀ N, (F N).Nonempty := fun N ↦ ⟨πs N ω, subset_closure ⟨0, by simp⟩⟩
  have hF_closed : ∀ N, IsClosed (F N) := fun _ ↦ isClosed_closure
  have hK_comp : IsCompact {p : ProbabilityMeasure (X × Y) |
      TauCeti.IsCoupling p.toMeasure (f ω).1.toMeasure (f ω).2.toMeasure} :=
    TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace (f ω).1 (f ω).2
  have hF0_sub : F 0 ⊆ {p : ProbabilityMeasure (X × Y) |
      TauCeti.IsCoupling p.toMeasure (f ω).1.toMeasure (f ω).2.toMeasure} := by
    refine hK_comp.isClosed.closure_subset_iff.mpr ?_
    rintro - ⟨k, rfl⟩
    simpa using hcoup k ω
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun N ↦ hF_anti (Nat.le_succ N)) hF_ne
    (hK_comp.of_isClosed_subset (hF_closed 0) hF0_sub) hF_closed

private lemma planClusterSet_isEffrosMeasurable
    {πs : ℕ → Ω → ProbabilityMeasure (X × Y)} (hπs : ∀ n, Measurable (πs n))
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y}
    (hcoup : ∀ n ω, TauCeti.IsCoupling (πs n ω).toMeasure (f ω).1.toMeasure (f ω).2.toMeasure) :
    IsEffrosMeasurable (planClusterSet πs) := by
  let P := ProbabilityMeasure (X × Y)
  let mP : MetricSpace P := TopologicalSpace.completelyMetrizableMetric P
  have h_ball_meas : ∀ (p : P) (r : ℝ),
      MeasurableSet {ω : Ω | (planClusterSet πs ω ∩ Metric.closedBall p r).Nonempty} := by
    intro p r
    have h_eq : {ω : Ω | (planClusterSet πs ω ∩ Metric.closedBall p r).Nonempty} =
        ⋂ N : ℕ, ⋂ k : ℕ, ⋃ m : ℕ,
          (fun ω ↦ πs (N + m) ω) ⁻¹' Metric.ball p (r + 1 / ((k : ℝ) + 1)) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, Metric.mem_ball]
      constructor
      · rintro ⟨x, hxC, hxr⟩ N k
        have hxN : x ∈ closure (Set.range fun m : ℕ ↦ πs (N + m) ω) := mem_iInter.mp hxC N
        have hx_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hxr' : dist x p ≤ r := Metric.mem_closedBall.mp hxr
        obtain ⟨y, ⟨m, rfl⟩, hy_ball⟩ := Metric.mem_closure_iff.mp hxN
          (r + 1 / ((k : ℝ) + 1) - dist x p) (by linarith)
        dsimp only at hy_ball
        rw [dist_comm] at hy_ball
        refine ⟨m, ?_⟩
        calc dist (πs (N + m) ω) p ≤ dist (πs (N + m) ω) x + dist x p := dist_triangle _ _ _
          _ < (r + 1 / ((k : ℝ) + 1) - dist x p) + dist x p := add_lt_add_left hy_ball _
          _ = r + 1 / ((k : ℝ) + 1) := sub_add_cancel _ _
      · intro hall
        let F : ℕ → Set P := fun N ↦ closure (Set.range fun m : ℕ ↦ πs (N + m) ω)
        have hK_comp : IsCompact {q : P |
            TauCeti.IsCoupling q.toMeasure (f ω).1.toMeasure (f ω).2.toMeasure} :=
          TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace (f ω).1 (f ω).2
        have hF0_comp : IsCompact (F 0) := by
          refine hK_comp.of_isClosed_subset isClosed_closure
            (hK_comp.isClosed.closure_subset_iff.mpr ?_)
          rintro - ⟨m, rfl⟩
          simpa using hcoup m ω
        let G : ℕ → Set P := fun N ↦ F N ∩ Metric.closedBall p r
        have hG_anti : Antitone G := by
          intro N M hNM
          refine inter_subset_inter_left _ (closure_mono ?_)
          rintro - ⟨m, rfl⟩
          refine ⟨(M - N) + m, ?_⟩
          dsimp only
          have hidx : N + ((M - N) + m) = M + m := by omega
          rw [hidx]
        have hG_closed : ∀ N, IsClosed (G N) := fun _ ↦
          isClosed_closure.inter Metric.isClosed_closedBall
        have hG_ne : ∀ N, (G N).Nonempty := by
          intro N
          choose ms hms using hall N
          have hmem_F0 : ∀ k, πs (N + ms k) ω ∈ F 0 := fun k ↦
            subset_closure ⟨N + ms k, by simp⟩
          obtain ⟨x, -, φ, hφ, hconv⟩ := hF0_comp.tendsto_subseq hmem_F0
          have hxF : x ∈ F N := isClosed_closure.mem_of_tendsto hconv
            (Eventually.of_forall fun j ↦ subset_closure ⟨ms (φ j), rfl⟩)
          have hx_dist : dist x p ≤ r := by
            have hlim1 : Tendsto (fun j ↦ dist (πs (N + ms (φ j)) ω) p) atTop (𝓝 (dist x p)) :=
              (continuous_id.dist continuous_const).tendsto x |>.comp hconv
            have hlim2 : Tendsto (fun j : ℕ ↦ r + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 r) := by
              have h_inv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
              simpa using tendsto_const_nhds.add h_inv
            exact le_of_tendsto_of_tendsto hlim1 hlim2
              (Eventually.of_forall fun j ↦ (hms (φ j)).le)
          exact ⟨x, hxF, Metric.mem_closedBall.mpr hx_dist⟩
        obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          G (fun N ↦ hG_anti (Nat.le_succ N)) hG_ne
          (hF0_comp.of_isClosed_subset (hG_closed 0) inter_subset_left) hG_closed
        exact ⟨x, mem_iInter.mpr fun N ↦ (mem_iInter.mp hx N).1, (mem_iInter.mp hx 0).2⟩
    rw [h_eq]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
      (hπs (N + m)) Metric.isOpen_ball.measurableSet
  rw [isEffrosMeasurable_iff]
  intro U hU
  rcases isEmpty_or_nonempty P with hP_empty | hP_ne
  · have h_empty : SetValuedMap.preimage (planClusterSet πs) U = ∅ := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, mem_empty_iff_false, iff_false,
        not_nonempty_iff_eq_empty]
      exact Set.eq_empty_of_isEmpty _
    rw [h_empty]
    exact MeasurableSet.empty
  · obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq P
    let I : Set (ℕ × ℕ) := {q | Metric.closedBall (u q.1) (1 / ((q.2 : ℝ) + 1)) ⊆ U}
    have hU_eq : U = ⋃ q ∈ I, Metric.closedBall (u q.1) (1 / ((q.2 : ℝ) + 1)) := by
      ext x
      simp only [mem_iUnion, exists_prop, I, mem_ofPred_eq]
      constructor
      · intro hxU
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
        obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk_lt : 2 / ((k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hk_pos]
          have h1 : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
          nlinarith
        have h_half_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu x (1 / ((k : ℝ) + 1)) h_half_pos
        refine ⟨(i, k), fun y hy ↦ hball ?_, Metric.mem_closedBall.mpr hi.le⟩
        rw [Metric.mem_ball]
        have hy' : dist y (u i) ≤ 1 / ((k : ℝ) + 1) := Metric.mem_closedBall.mp hy
        calc dist y x ≤ dist y (u i) + dist (u i) x := dist_triangle _ _ _
          _ = dist y (u i) + dist x (u i) := by rw [dist_comm (u i) x]
          _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add hy' hi.le
          _ = 2 / ((k : ℝ) + 1) := by ring
          _ < ε := hk_lt
      · rintro ⟨q, hq_sub, hxq⟩
        exact hq_sub hxq
    have hpre_eq : SetValuedMap.preimage (planClusterSet πs) U =
        ⋃ q ∈ I, {ω : Ω | (planClusterSet πs ω ∩
          Metric.closedBall (u q.1) (1 / ((q.2 : ℝ) + 1))).Nonempty} := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, hU_eq, inter_iUnion, nonempty_iUnion, mem_iUnion,
        exists_prop, mem_ofPred_eq]
    rw [hpre_eq]
    exact MeasurableSet.biUnion (Set.to_countable I) fun q _ ↦
      h_ball_meas (u q.1) (1 / ((q.2 : ℝ) + 1))

omit [MeasurableSpace Ω] in
private lemma mem_planClusterSet_isOptimalCoupling
    {c : X × Y → ℝ≥0∞}
    {cs : ℕ → X × Y → ℝ≥0∞} (hcs_lsc : ∀ n, LowerSemicontinuous (cs n))
    (hcs_mono : Monotone cs) (hcs_sup : ∀ z, ⨆ n, cs n z = c z)
    {πs : ℕ → Ω → ProbabilityMeasure (X × Y)}
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y}
    (hopt : ∀ n ω, TauCeti.IsOptimalCoupling (cs n)
      (πs n ω).toMeasure (f ω).1.toMeasure (f ω).2.toMeasure)
    (ω : Ω) {p : ProbabilityMeasure (X × Y)} (hp : p ∈ planClusterSet πs ω) :
    TauCeti.IsOptimalCoupling c p.toMeasure (f ω).1.toMeasure (f ω).2.toMeasure := by
  let P := ProbabilityMeasure (X × Y)
  let mP : MetricSpace P := TopologicalSpace.completelyMetrizableMetric P
  have h_subseq_step : ∀ (N k : ℕ), ∃ m : ℕ,
      N ≤ m ∧ dist (πs m ω) p < 1 / ((k : ℝ) + 1) := by
    intro N k
    have hpN : p ∈ closure (Set.range fun j : ℕ ↦ πs (N + j) ω) := mem_iInter.mp hp N
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨j, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hpN (1 / ((k : ℝ) + 1)) hpos
    refine ⟨N + j, Nat.le_add_right N j, ?_⟩
    simpa [dist_comm] using hy
  let φ : ℕ → ℕ := Nat.rec
    (h_subseq_step 0 0).choose
    (fun k prev ↦ (h_subseq_step (prev + 1) (k + 1)).choose)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hk := (h_subseq_step (φ k + 1) (k + 1)).choose_spec.1
    change φ k < (h_subseq_step (φ k + 1) (k + 1)).choose
    omega
  have hφ_conv : Tendsto (fun k ↦ πs (φ k) ω) atTop (𝓝 p) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hdist_k : dist (πs (φ k) ω) p < 1 / ((k : ℝ) + 1) := by
      cases k with
      | zero => exact (h_subseq_step 0 0).choose_spec.2
      | succ k => exact (h_subseq_step (φ k + 1) (k + 1)).choose_spec.2
    refine hdist_k.trans ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk_pos]
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hK.trans_le (Nat.cast_le.mpr hk))
    nlinarith
  let l' : Filter ℕ := Filter.map φ atTop
  have hl'_ne : l'.NeBot := Filter.map_neBot
  have hl'_le : l' ≤ atTop := hφ_strict.tendsto_atTop
  have hcs_stab : TauCeti.IsCostLiminfStable atTop cs
      (fun _ ↦ (f ω).1) (fun _ ↦ (f ω).2) c := by
    refine ⟨fun {l''} hne'' hle'' {ps} {q} hps_coup hq ↦ ?_⟩
    have hN_le : ∀ N : ℕ, ∫⁻ z, cs N z ∂q.toMeasure ≤
        liminf (fun n ↦ ∫⁻ z, cs n z ∂(ps n).toMeasure) l'' := by
      intro N
      have h_lsc_N : ∫⁻ z, cs N z ∂q.toMeasure ≤
          liminf (fun n ↦ ∫⁻ z, cs N z ∂(ps n).toMeasure) l'' :=
        (TauCeti.isCostLiminfStable_const (hcs_lsc N)).le_liminf hne'' hle'' hps_coup hq
      have h_ev_ge : ∀ᶠ n in l'',
          ∫⁻ z, cs N z ∂(ps n).toMeasure ≤ ∫⁻ z, cs n z ∂(ps n).toMeasure := by
        filter_upwards [hle'' (eventually_ge_atTop N)] with n hn
        exact lintegral_mono fun z ↦ hcs_mono hn z
      exact h_lsc_N.trans (liminf_le_liminf h_ev_ge)
    have h_sup_eq : ∫⁻ z, c z ∂q.toMeasure = ⨆ N : ℕ, ∫⁻ z, cs N z ∂q.toMeasure := by
      have hc_eq : c = fun z ↦ ⨆ N : ℕ, cs N z := funext fun z ↦ (hcs_sup z).symm
      rw [hc_eq, lintegral_iSup (fun N ↦ (hcs_lsc N).measurable) hcs_mono]
    rw [h_sup_eq]
    exact iSup_le hN_le
  have hval : limsup (fun n ↦ TauCeti.transportCost (cs n) (f ω).1.toMeasure (f ω).2.toMeasure)
      atTop ≤ TauCeti.transportCost c (f ω).1.toMeasure (f ω).2.toMeasure := by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    exact TauCeti.transportCost_mono fun z ↦ (le_iSup (fun m ↦ cs m z) n).trans_eq (hcs_sup z)
  exact TauCeti.isOptimalCoupling_of_tendsto hcs_stab hval tendsto_const_nhds tendsto_const_nhds
    hl'_ne hl'_le (Eventually.of_forall fun n ↦ hopt n ω) hφ_conv

/-- **Measurable Selection of Optimal Transport Plans (Villani, *Optimal Transport: Old and New*,
Chapter 5, Corollary 5.22)**: let $\Omega$ be a measurable space, let $X$ and $Y$ be Polish spaces
equipped with their Borel $\sigma$-algebras, let $c : X \times Y \to [0, \infty]$ be lower
semicontinuous, and let $f : \Omega \to \mathcal{P}(X) \times \mathcal{P}(Y)$ be measurable.
Then there exists a Borel measurable map $\pi : \Omega \to \mathcal{P}(X \times Y)$ such that
$\pi(\omega)$ is an optimal transport plan between $f(\omega)_1$ and $f(\omega)_2$ for every
$\omega \in \Omega$. -/
theorem exists_measurable_isOptimalCoupling
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y} (hf : Measurable f) :
    ∃ π : Ω → ProbabilityMeasure (X × Y),
      Measurable π ∧
        ∀ ω, TauCeti.IsOptimalCoupling c
          (π ω).toMeasure (f ω).1.toMeasure (f ω).2.toMeasure := by
  let mXY : MetricSpace (X × Y) := TopologicalSpace.metrizableSpaceMetric (X × Y)
  let cs : ℕ → X × Y → ℝ≥0∞ := fun n z ↦ (TauCeti.lscApprox c n z : ℝ≥0∞)
  have hcs_lsc : ∀ n, LowerSemicontinuous (cs n) := fun n ↦
    (ENNReal.continuous_coe.comp (TauCeti.lscApprox c n).continuous).lowerSemicontinuous
  have hcs_mono : Monotone cs := TauCeti.monotone_coe_lscApprox c
  have hcs_sup : ∀ z, ⨆ n, cs n z = c z := fun z ↦ TauCeti.iSup_coe_lscApprox (hc z)
  have h_approx_ex : ∀ n : ℕ, ∃ π : Ω → ProbabilityMeasure (X × Y),
      Measurable π ∧
        ∀ ω, TauCeti.IsOptimalCoupling (cs n)
          (π ω).toMeasure (f ω).1.toMeasure (f ω).2.toMeasure := by
    intro n
    refine exists_measurable_isOptimalCoupling_of_continuous_bounded
      (TauCeti.lscApprox c n).continuous (M := (n : ℝ≥0)) (fun z ↦ ?_) hf
    rw [← NNReal.coe_le_coe, TauCeti.lscApprox_apply, Real.coe_toNNReal']
    exact max_le (TauCeti.lscApproxAux_le_natCast c n z) (Nat.cast_nonneg n)
  choose πs hπs_meas hπs_opt using h_approx_ex
  have hC_ne : ∀ ω, (planClusterSet πs ω).Nonempty :=
    planClusterSet_nonempty fun n ω ↦ (hπs_opt n ω).toIsCoupling
  have hC_closed : ∀ ω, IsClosed (planClusterSet πs ω) :=
    planClusterSet_isClosed πs
  have hC_effros : IsEffrosMeasurable (planClusterSet πs) :=
    planClusterSet_isEffrosMeasurable hπs_meas fun n ω ↦ (hπs_opt n ω).toIsCoupling
  exact ⟨MeasureTheory.measurableSelection hC_ne hC_closed hC_effros,
    MeasureTheory.measurable_measurableSelection hC_ne hC_closed hC_effros,
    fun ω ↦ mem_planClusterSet_isOptimalCoupling hcs_lsc hcs_mono hcs_sup hπs_opt ω
      (MeasureTheory.measurableSelection_mem hC_ne hC_closed hC_effros ω)⟩

/-- Measurable selection of optimal transport plans parameterized by a pair of measurable families
$\mu : \Omega \to \mathcal{P}(X)$ and $\nu : \Omega \to \mathcal{P}(Y)$ on Polish Borel
spaces. -/
theorem exists_measurable_isOptimalCoupling_pair
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {μ : Ω → ProbabilityMeasure X} (hμ : Measurable μ)
    {ν : Ω → ProbabilityMeasure Y} (hν : Measurable ν) :
    ∃ π : Ω → ProbabilityMeasure (X × Y),
      Measurable π ∧
        ∀ ω, TauCeti.IsOptimalCoupling c (π ω).toMeasure (μ ω).toMeasure (ν ω).toMeasure :=
  exists_measurable_isOptimalCoupling hc (hμ.prodMk hν)

/-- Noncomputable measurable selector of optimal transport plans for a lower semicontinuous cost
$c : X \times Y \to [0, \infty]$ and measurable marginal family
$f : \Omega \to \mathcal{P}(X) \times \mathcal{P}(Y)$ on Polish Borel spaces. -/
noncomputable def measurableOptimalCoupling
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y} (hf : Measurable f) :
    Ω → ProbabilityMeasure (X × Y) :=
  (exists_measurable_isOptimalCoupling hc hf).choose

/-- The extracted plan family `MeasureTheory.measurableOptimalCoupling` is Borel measurable. -/
theorem measurableOptimalCoupling_measurable
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y} (hf : Measurable f) :
    Measurable (measurableOptimalCoupling hc hf) :=
  (exists_measurable_isOptimalCoupling hc hf).choose_spec.1

/-- For every $\omega \in \Omega$, `MeasureTheory.measurableOptimalCoupling` selects an optimal
transport plan between $(f(\omega))_1$ and $(f(\omega))_2$. -/
theorem measurableOptimalCoupling_isOptimalCoupling
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y} (hf : Measurable f) (ω : Ω) :
    TauCeti.IsOptimalCoupling c (measurableOptimalCoupling hc hf ω).toMeasure
      (f ω).1.toMeasure (f ω).2.toMeasure :=
  (exists_measurable_isOptimalCoupling hc hf).choose_spec.2 ω

end MainSelection

section KernelsAndRealCosts

variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Given two Markov kernels $\kappa_1 : \Omega \rightsquigarrow X$ and
$\kappa_2 : \Omega \rightsquigarrow Y$ into Polish Borel spaces and a lower semicontinuous cost
$c : X \times Y \to [0, \infty]$, `MeasureTheory.optimalCouplingKernel` constructs a Markov kernel
$\kappa : \Omega \rightsquigarrow X \times Y$ whose fiber $\kappa(\omega)$ is an optimal transport
plan between $\kappa_1(\omega)$ and $\kappa_2(\omega)$ for every $\omega \in \Omega$. -/
@[expose]
noncomputable def optimalCouplingKernel
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : ProbabilityTheory.Kernel Ω X) (κ₂ : ProbabilityTheory.Kernel Ω Y)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] :
    ProbabilityTheory.Kernel Ω (X × Y) :=
  ⟨fun ω ↦
    (measurableOptimalCoupling hc
      (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure) ω :
        Measure (X × Y)),
    measurable_subtypeVal.comp
      (measurableOptimalCoupling_measurable hc
        (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure))⟩

/-- Pointwise evaluation of `MeasureTheory.optimalCouplingKernel`. -/
@[simp]
theorem optimalCouplingKernel_apply
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : ProbabilityTheory.Kernel Ω X) (κ₂ : ProbabilityTheory.Kernel Ω Y)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] (ω : Ω) :
    optimalCouplingKernel hc κ₁ κ₂ ω =
      (measurableOptimalCoupling hc
        (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure) ω :
          Measure (X × Y)) :=
  rfl

/-- `MeasureTheory.optimalCouplingKernel` is a Markov kernel. -/
instance isMarkovKernel_optimalCouplingKernel
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : ProbabilityTheory.Kernel Ω X) (κ₂ : ProbabilityTheory.Kernel Ω Y)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] :
    ProbabilityTheory.IsMarkovKernel (optimalCouplingKernel hc κ₁ κ₂) :=
  ⟨fun ω ↦
    (measurableOptimalCoupling hc
      (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure) ω).property⟩

/-- For every $\omega \in \Omega$, the fiber of `MeasureTheory.optimalCouplingKernel` at $\omega$
is an optimal transport plan between $\kappa_1(\omega)$ and $\kappa_2(\omega)$. -/
theorem optimalCouplingKernel_isOptimalCoupling
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (κ₁ : ProbabilityTheory.Kernel Ω X) (κ₂ : ProbabilityTheory.Kernel Ω Y)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] (ω : Ω) :
    TauCeti.IsOptimalCoupling c (optimalCouplingKernel hc κ₁ κ₂ ω) (κ₁ ω) (κ₂ ω) := by
  simpa only [optimalCouplingKernel_apply, ProbabilityTheory.Kernel.probabilityMeasure_toMeasure]
    using measurableOptimalCoupling_isOptimalCoupling hc
      (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure) ω

/-- Specialization of measurable optimal plan selection to a real-valued continuous nonnegative
cost $c : X \times Y \to \mathbb{R}_{\ge 0}$ on Polish Borel spaces, delivering both extended
optimal coupling and Bochner-integral minimality against every integrable competing coupling. -/
theorem exists_measurable_isOptimalCoupling_of_continuous_nonneg
    {c : X × Y → ℝ} (hc : Continuous c) (hnonneg : ∀ z, 0 ≤ c z)
    {f : Ω → ProbabilityMeasure X × ProbabilityMeasure Y} (hf : Measurable f) :
    ∃ π : Ω → ProbabilityMeasure (X × Y),
      Measurable π ∧
        (∀ ω, TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z))
          (π ω).toMeasure (f ω).1.toMeasure (f ω).2.toMeasure) ∧
        ∀ (ω : Ω) (σ : Measure (X × Y)),
          TauCeti.IsCoupling σ (f ω).1.toMeasure (f ω).2.toMeasure →
          Integrable c σ →
          Integrable c (π ω).toMeasure ∧
            ∫ z, c z ∂(π ω).toMeasure ≤ ∫ z, c z ∂σ := by
  have hc_lsc : LowerSemicontinuous (fun z ↦ ENNReal.ofReal (c z)) :=
    (ENNReal.continuous_ofReal.comp hc).lowerSemicontinuous
  obtain ⟨π, hπ_meas, hπ_opt⟩ := exists_measurable_isOptimalCoupling hc_lsc hf
  refine ⟨π, hπ_meas, hπ_opt, fun ω σ hσ hσ_int ↦ ?_⟩
  have hle_lint : ∫⁻ z, ENNReal.ofReal (c z) ∂(π ω).toMeasure ≤
      ∫⁻ z, ENNReal.ofReal (c z) ∂σ :=
    (hπ_opt ω).lintegral_le hσ
  have hσ_eq : ENNReal.ofReal (∫ z, c z ∂σ) = ∫⁻ z, ENNReal.ofReal (c z) ∂σ :=
    ofReal_integral_eq_lintegral_ofReal hσ_int (Eventually.of_forall hnonneg)
  have hfin : ∫⁻ z, ENNReal.ofReal (c z) ∂(π ω).toMeasure < ⊤ := by
    rw [← hσ_eq] at hle_lint
    exact hle_lint.trans_lt ENNReal.ofReal_lt_top
  have hπ_int : Integrable c (π ω).toMeasure := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun z ↦ ?_).trans_lt hfin
    rw [Real.eNorm_eq_ofReal (hnonneg z)]
  have hπ_eq : ENNReal.ofReal (∫ z, c z ∂(π ω).toMeasure) =
      ∫⁻ z, ENNReal.ofReal (c z) ∂(π ω).toMeasure :=
    ofReal_integral_eq_lintegral_ofReal hπ_int (Eventually.of_forall hnonneg)
  refine ⟨hπ_int, ?_⟩
  rw [← hπ_eq, ← hσ_eq, ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg hnonneg)] at hle_lint
  exact hle_lint

/-- Measurable optimal coupling Markov kernel for a real-valued continuous nonnegative cost
$c : X \times Y \to \mathbb{R}_{\ge 0}$ on Polish Borel spaces. -/
@[expose]
noncomputable def optimalCouplingKernelOfContinuousNonneg
    {c : X × Y → ℝ} (hc : Continuous c) (hnonneg : ∀ z, 0 ≤ c z)
    (κ₁ : ProbabilityTheory.Kernel Ω X) (κ₂ : ProbabilityTheory.Kernel Ω Y)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] :
    ProbabilityTheory.Kernel Ω (X × Y) :=
  ⟨fun ω ↦
    ((exists_measurable_isOptimalCoupling_of_continuous_nonneg hc hnonneg
      (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure)).choose ω :
        Measure (X × Y)),
    measurable_subtypeVal.comp
      (exists_measurable_isOptimalCoupling_of_continuous_nonneg hc hnonneg
        (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure)).choose_spec.1⟩

/-- Pointwise evaluation of `MeasureTheory.optimalCouplingKernelOfContinuousNonneg`. -/
@[simp]
theorem optimalCouplingKernelOfContinuousNonneg_apply
    {c : X × Y → ℝ} (hc : Continuous c) (hnonneg : ∀ z, 0 ≤ c z)
    (κ₁ : ProbabilityTheory.Kernel Ω X) (κ₂ : ProbabilityTheory.Kernel Ω Y)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] (ω : Ω) :
    optimalCouplingKernelOfContinuousNonneg hc hnonneg κ₁ κ₂ ω =
      ((exists_measurable_isOptimalCoupling_of_continuous_nonneg hc hnonneg
        (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure)).choose ω :
          Measure (X × Y)) :=
  rfl

/-- `MeasureTheory.optimalCouplingKernelOfContinuousNonneg` is a Markov kernel. -/
instance isMarkovKernel_optimalCouplingKernelOfContinuousNonneg
    {c : X × Y → ℝ} (hc : Continuous c) (hnonneg : ∀ z, 0 ≤ c z)
    (κ₁ : ProbabilityTheory.Kernel Ω X) (κ₂ : ProbabilityTheory.Kernel Ω Y)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] :
    ProbabilityTheory.IsMarkovKernel
      (optimalCouplingKernelOfContinuousNonneg hc hnonneg κ₁ κ₂) :=
  ⟨fun ω ↦
    ((exists_measurable_isOptimalCoupling_of_continuous_nonneg hc hnonneg
      (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure)).choose
          ω).property⟩

/-- For every $\omega \in \Omega$, `MeasureTheory.optimalCouplingKernelOfContinuousNonneg`
produces an optimal transport plan between $\kappa_1(\omega)$ and $\kappa_2(\omega)$ for both the
extended cost `ENNReal.ofReal ∘ c` and the real Bochner integral of $c$. -/
theorem optimalCouplingKernelOfContinuousNonneg_isOptimalCoupling
    {c : X × Y → ℝ} (hc : Continuous c) (hnonneg : ∀ z, 0 ≤ c z)
    (κ₁ : ProbabilityTheory.Kernel Ω X) (κ₂ : ProbabilityTheory.Kernel Ω Y)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] (ω : Ω) :
    TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z))
      (optimalCouplingKernelOfContinuousNonneg hc hnonneg κ₁ κ₂ ω) (κ₁ ω) (κ₂ ω) ∧
      ∀ σ : Measure (X × Y), TauCeti.IsCoupling σ (κ₁ ω) (κ₂ ω) →
        Integrable c σ →
        Integrable c (optimalCouplingKernelOfContinuousNonneg hc hnonneg κ₁ κ₂ ω) ∧
          ∫ z, c z ∂(optimalCouplingKernelOfContinuousNonneg hc hnonneg κ₁ κ₂ ω) ≤
            ∫ z, c z ∂σ := by
  have hspec := (exists_measurable_isOptimalCoupling_of_continuous_nonneg hc hnonneg
    (κ₁.measurable_probabilityMeasure.prodMk κ₂.measurable_probabilityMeasure)).choose_spec.2
  refine ⟨?_, ?_⟩
  · simpa only [optimalCouplingKernelOfContinuousNonneg_apply,
      ProbabilityTheory.Kernel.probabilityMeasure_toMeasure] using hspec.1 ω
  · intro σ hσ hσ_int
    simpa only [optimalCouplingKernelOfContinuousNonneg_apply,
      ProbabilityTheory.Kernel.probabilityMeasure_toMeasure] using
      hspec.2 ω σ (by simpa using hσ) hσ_int

end KernelsAndRealCosts

section ExamplesAndSharpness

/-- **Dirac–Dirac kernel selection**: for measurable maps $g : \Omega \to X$ and
$h : \Omega \to Y$ into Polish Borel spaces and any lower semicontinuous cost
$c : X \times Y \to [0, \infty]$, the optimal coupling Markov kernel between the deterministic
kernels $\delta_{g(\omega)}$ and $\delta_{h(\omega)}$ is the deterministic product kernel
$\delta_{(g(\omega), h(\omega))}$. -/
theorem optimalCouplingKernel_deterministic_eq
    {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {g : Ω → X} (hg : Measurable g) {h : Ω → Y} (hh : Measurable h) :
    optimalCouplingKernel hc
        (ProbabilityTheory.Kernel.deterministic g hg)
        (ProbabilityTheory.Kernel.deterministic h hh) =
      ProbabilityTheory.Kernel.deterministic (fun ω ↦ (g ω, h ω)) (hg.prodMk hh) := by
  ext ω s hs
  have hopt := optimalCouplingKernel_isOptimalCoupling hc
    (ProbabilityTheory.Kernel.deterministic g hg)
    (ProbabilityTheory.Kernel.deterministic h hh) ω
  rw [ProbabilityTheory.Kernel.deterministic_apply,
    ProbabilityTheory.Kernel.deterministic_apply] at hopt
  rw [hopt.toIsCoupling.eq_dirac, ProbabilityTheory.Kernel.deterministic_apply]

/-- For deterministic Dirac kernels $\delta_{g(\omega)}$ and $\delta_{h(\omega)}$, the optimal
transport cost of `MeasureTheory.optimalCouplingKernel` at $\omega$ equals
$c(g(\omega), h(\omega))$. -/
theorem lintegral_optimalCouplingKernel_deterministic
    {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {g : Ω → X} (hg : Measurable g) {h : Ω → Y} (hh : Measurable h) (ω : Ω) :
    ∫⁻ z, c z ∂(optimalCouplingKernel hc
      (ProbabilityTheory.Kernel.deterministic g hg)
      (ProbabilityTheory.Kernel.deterministic h hh) ω) = c (g ω, h ω) := by
  rw [optimalCouplingKernel_deterministic_eq hc hg hh,
    ProbabilityTheory.Kernel.deterministic_apply, lintegral_dirac' _ hc.measurable]

/-- **Deterministic graph-map selection**: if $T : X \to Y$ is a continuous map between Polish
Borel spaces, $\mu : \Omega \to \mathcal{P}(X)$ is measurable, and $c : X \times Y \to [0, \infty]$
vanishes $\mu(\omega)$-almost everywhere along the graph of $T$ for every $\omega \in \Omega$, then
the pushforward family $\omega \mapsto (\mathrm{id}, T)_\# \mu(\omega)$ is a measurable optimal
transport plan selection between $\mu(\omega)$ and $T_\# \mu(\omega)$. -/
theorem exists_measurable_isOptimalCoupling_graphPlan_of_ae_eq_zero
    {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {T : X → Y} (hT : Continuous T)
    {μ : Ω → ProbabilityMeasure X} (hμ : Measurable μ)
    (hzero : ∀ ω, ∀ᵐ x ∂(μ ω).toMeasure, c (x, T x) = 0) :
    ∃ π : Ω → ProbabilityMeasure (X × Y),
      Measurable π ∧
        (∀ ω, (π ω).toMeasure = TauCeti.graphPlan T (μ ω).toMeasure) ∧
        ∀ ω, TauCeti.IsOptimalCoupling c
          (π ω).toMeasure (μ ω).toMeasure ((μ ω).map T).toMeasure := by
  let π : Ω → ProbabilityMeasure (X × Y) := fun ω ↦ (μ ω).map (fun x ↦ (x, T x))
  have hcont_mk : Continuous fun x : X ↦ (x, T x) := continuous_id.prodMk hT
  refine ⟨π, ?_, fun ω ↦ TauCeti.toMeasure_map_prodMk_self T (μ ω), fun ω ↦ ?_⟩
  · exact (ProbabilityMeasure.continuous_map_of_measurable hcont_mk
      hcont_mk.measurable).measurable.comp hμ
  · have hπ_eq : (π ω).toMeasure = TauCeti.graphPlan T (μ ω).toMeasure :=
      TauCeti.toMeasure_map_prodMk_self T (μ ω)
    rw [hπ_eq]
    have hlaw : ProbabilityTheory.HasLaw T ((μ ω).map T).toMeasure (μ ω).toMeasure :=
      ⟨hT.measurable.aemeasurable, (ProbabilityMeasure.toMeasure_map (μ ω)).symm⟩
    refine ⟨TauCeti.isCoupling_graphPlan hlaw, ?_⟩
    have hlint : ∫⁻ z, c z ∂TauCeti.graphPlan T (μ ω).toMeasure = 0 := by
      rw [TauCeti.lintegral_graphPlan hT.measurable.aemeasurable hc.measurable.aemeasurable]
      exact lintegral_eq_zero_iff' (hc.measurable.comp hcont_mk.measurable).aemeasurable |>.mpr
        (hzero ω)
    exact le_antisymm (hlint.le.trans bot_le)
      (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_graphPlan hlaw) c)

/-- **Diagonal optimal plan selection**: for any measurable family
$\mu : \Omega \to \mathcal{P}(X)$ on a Polish Borel space $X$ and any lower semicontinuous cost
$c : X \times X \to [0, \infty]$ vanishing on the diagonal, $\omega \mapsto (\mathrm{id},
\mathrm{id})_\# \mu(\omega)$ is a measurable optimal coupling of $(\mu(\omega), \mu(\omega))$. -/
theorem exists_measurable_isOptimalCoupling_diagonal
    {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {c : X × X → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (hdiag : ∀ x : X, c (x, x) = 0)
    {μ : Ω → ProbabilityMeasure X} (hμ : Measurable μ) :
    ∃ π : Ω → ProbabilityMeasure (X × X),
      Measurable π ∧
        (∀ ω, (π ω).toMeasure = TauCeti.graphPlan id (μ ω).toMeasure) ∧
        ∀ ω, TauCeti.IsOptimalCoupling c (π ω).toMeasure (μ ω).toMeasure (μ ω).toMeasure := by
  obtain ⟨π, hπ_meas, hπ_graph, hπ_opt⟩ :=
    exists_measurable_isOptimalCoupling_graphPlan_of_ae_eq_zero hc continuous_id hμ
      (fun _ ↦ Eventually.of_forall hdiag)
  refine ⟨π, hπ_meas, hπ_graph, fun ω ↦ ?_⟩
  simpa using hπ_opt ω

/-- **Sharpness witness**: lower semicontinuity of the cost cannot be omitted from the stability
and continuity results for optimal transport. On $\mathbb{R} \times \mathbb{R}$, the bounded
upper semicontinuous indicator cost $c(x, y) = \mathbf{1}_{\{x = y\}}$ satisfies
$\mathcal{T}_c(\delta_0, \delta_0) = 1$, whereas $\mathcal{T}_c(\delta_{1/(n+1)}, \delta_0) = 0$
for every $n \in \mathbb{N}$ despite $(\delta_{1/(n+1)}, \delta_0) \to (\delta_0, \delta_0)$
weakly. -/
theorem not_lowerSemicontinuous_transportCost_indicator_diagonal :
    ¬ LowerSemicontinuous fun q : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      TauCeti.transportCost (fun z : ℝ × ℝ ↦ if z.1 = z.2 then (1 : ℝ≥0∞) else 0)
        q.1.toMeasure q.2.toMeasure := by
  classical
  let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ if z.1 = z.2 then 1 else 0
  have hc_meas : Measurable c :=
    Measurable.ite (isClosed_diagonal.measurableSet) measurable_const measurable_const
  intro hlsc
  have h_dirac0 : TauCeti.transportCost c
      (diracProba (0 : ℝ)).toMeasure (diracProba (0 : ℝ)).toMeasure = 1 := by
    have h0 : (diracProba (0 : ℝ)).toMeasure = Measure.dirac (0 : ℝ) := rfl
    rw [h0, TauCeti.transportCost_dirac_dirac hc_meas]
    simp [c]
  have h_seq_zero : ∀ n : ℕ, TauCeti.transportCost c
      (diracProba (1 / ((n : ℝ) + 1))).toMeasure (diracProba (0 : ℝ)).toMeasure = 0 := by
    intro n
    have h1 : (diracProba (1 / ((n : ℝ) + 1))).toMeasure = Measure.dirac (1 / ((n : ℝ) + 1)) := rfl
    have h0 : (diracProba (0 : ℝ)).toMeasure = Measure.dirac (0 : ℝ) := rfl
    rw [h1, h0, TauCeti.transportCost_dirac_dirac hc_meas]
    simp only [c, ite_eq_right_iff, one_ne_zero, imp_false]
    positivity
  have h_tendsto_pt : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_tendsto_dirac : Tendsto (fun n : ℕ ↦ (diracProba (1 / ((n : ℝ) + 1)), diracProba (0 : ℝ)))
      atTop (𝓝 (diracProba (0 : ℝ), diracProba (0 : ℝ))) :=
    (continuous_diracProba.tendsto 0 |>.comp h_tendsto_pt).prodMk_nhds tendsto_const_nhds
  have h_ev_gt := hlsc (diracProba (0 : ℝ), diracProba (0 : ℝ)) (1 / 2) (by
    dsimp only
    change (1 / 2 : ℝ≥0∞) < TauCeti.transportCost c
      (diracProba (0 : ℝ)).toMeasure (diracProba (0 : ℝ)).toMeasure
    rw [h_dirac0]
    norm_num)
  obtain ⟨n, hn⟩ := (h_tendsto_dirac.eventually h_ev_gt).exists
  change (1 / 2 : ℝ≥0∞) < TauCeti.transportCost c
    (diracProba (1 / ((n : ℝ) + 1))).toMeasure (diracProba (0 : ℝ)).toMeasure at hn
  rw [h_seq_zero n] at hn
  norm_num at hn

end ExamplesAndSharpness

end MeasureTheory
