module

public import PaperLib.MeasureTheory.OptimalTransport.Zolotarev.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Equilibrium Three-Plans, Martingale Equivalence, and Primal Attainment

This module develops the primal three-marginal equilibrium optimal transport problem for the
second-order Zolotarev distance on finite-dimensional real inner product spaces $E$: the quadratic
three-point cost `MeasureTheory.threePointCost`, the feasible class of equilibrium three-plans
`MeasureTheory.IsEquilibriumThreePlan`, density extension of the equilibrium identities to
measurable vector fields of linear growth, equivalence with pairs of one-step martingale couplings
sharing a common third marginal, convex-order and mean consequences, the variance decomposition,
weak duality with `MeasureTheory.zolotarev2EDist` and `MeasureTheory.zolotarev2Dist`, explicit
feasible construction for equal-mean measures, Prokhorov + lower-semicontinuity attainment of a
minimal-cost equilibrium three-plan, and nontrivial positive and negative witnesses.

## Main declarations

* `MeasureTheory.threePointCost`, `MeasureTheory.threePointCost_def`,
  `MeasureTheory.threePointCost_nonneg`: quadratic three-point transport cost
  $\frac{1}{2}\iiint (\|z - x\|^2 + \|z - y\|^2)\,\mathrm{d}\pi(x,y,z)$.
* `MeasureTheory.IsEquilibriumThreePlan`, `MeasureTheory.isEquilibriumThreePlan_def`,
  `MeasureTheory.isEquilibriumThreePlan_iff`: equilibrium three-plans $\Sigma(\mu, \nu)$ and
  projection/marginal accessors.
* `MeasureTheory.IsEquilibriumThreePlan.integral_inner_sub_eq_zero_of_linearGrowth`,
  `MeasureTheory.IsEquilibriumThreePlan.integral_inner_sub_snd_eq_zero_of_linearGrowth`:
  density extension of the equilibrium identities from $C_c^\infty(E; E)$ to measurable vector
  fields of linear growth.
* `MeasureTheory.isEquilibriumThreePlan_iff_isMartingaleCouplingMeasure`: martingale-coupling
  characterization $\pi \in \Sigma(\mu, \nu) \iff \pi_{1,3} \in \Gamma_{\mathrm{M}}(\mu, \rho) \land
  \pi_{2,3} \in \Gamma_{\mathrm{M}}(\nu, \rho)$.
* `MeasureTheory.IsEquilibriumThreePlan.convexOrder_left`,
  `MeasureTheory.IsEquilibriumThreePlan.convexOrder_right`,
  `MeasureTheory.IsEquilibriumThreePlan.measureMean_eq`,
  `MeasureTheory.threePointCost_eq_variance_sub`: convex-order dominance, mean equality, and the
  variance decomposition $J(\pi) = V(\rho) - \frac{1}{2}(V(\mu) + V(\nu))$.
* `MeasureTheory.zolotarev2EDist_le_ofReal_threePointCost`,
  `MeasureTheory.zolotarev2Dist_le_threePointCost`: weak duality $Z_2(\mu, \nu) \le J(\pi)$.
* `MeasureTheory.exists_isEquilibriumThreePlan_of_measureMean_eq`,
  `MeasureTheory.exists_isEquilibriumThreePlan_isMin`: explicit feasible three-plan for equal-mean
  second-moment measures and Prokhorov + lower-semicontinuity attainment of a minimal-cost plan.
* `MeasureTheory.isEquilibriumThreePlan_dirac`, `MeasureTheory.exists_ne_isEquilibriumThreePlan`,
  `MeasureTheory.not_isEquilibriumThreePlan_dirac_ne`: nontriviality and sharpness witnesses.

## References

* Bihan Chatterjee, Siva Theja Maguluri, Debankur Mukherjee, *Higher-Order Approximations of
  Sojourn Times in M/G/1 Queues via Stein's Method*, arXiv:2601.12197 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology
open scoped RealInnerProductSpace Convolution

namespace MeasureTheory

/-! ### Quadratic three-point cost and equilibrium three-plans -/

section CostBasic

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The quadratic three-point transport cost
$\frac{1}{2}\iiint_{E^3} (\|z - x\|^2 + \|z - y\|^2)\,\mathrm{d}\pi(x, y, z)$. -/
noncomputable def threePointCost (π : Measure (E × E × E)) : ℝ :=
  ∫ p : E × E × E, (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2 ∂π

/-- Definitional unfolding of `MeasureTheory.threePointCost`. -/
lemma threePointCost_def (π : Measure (E × E × E)) :
    threePointCost π =
      ∫ p : E × E × E, (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2 ∂π := by rfl

/-- Nonnegativity of `MeasureTheory.threePointCost`. -/
theorem threePointCost_nonneg (π : Measure (E × E × E)) : 0 ≤ threePointCost π :=
  integral_nonneg fun _ ↦ by positivity

end CostBasic

section EquilibriumBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A Borel probability measure $\pi$ on $E \times E \times E$ with finite second moments is an
**equilibrium three-plan** between $\mu$ and $\nu$ if its first two marginals are $\mu$ and $\nu$
and $\iiint \langle z - x, \Phi(x) \rangle\,\mathrm{d}\pi = 0 =
\iiint \langle z - y, \Psi(y) \rangle\,\mathrm{d}\pi$ for all $\Phi, \Psi \in C_c^\infty(E; E)$. -/
def IsEquilibriumThreePlan (π : Measure (E × E × E)) (μ ν : Measure E) : Prop :=
  IsProbabilityMeasure π ∧ MemLp (id : E × E × E → E × E × E) 2 π ∧
    π.map Prod.fst = μ ∧ π.map (fun p : E × E × E ↦ p.2.1) = ν ∧
    (∀ Φ : E → E, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π = 0) ∧
    (∀ Ψ : E → E, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      ∫ p : E × E × E, ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ ∂π = 0)

/-- Definitional unfolding of `MeasureTheory.IsEquilibriumThreePlan`. -/
lemma isEquilibriumThreePlan_def (π : Measure (E × E × E)) (μ ν : Measure E) :
    IsEquilibriumThreePlan π μ ν =
      (IsProbabilityMeasure π ∧ MemLp (id : E × E × E → E × E × E) 2 π ∧
        π.map Prod.fst = μ ∧ π.map (fun p : E × E × E ↦ p.2.1) = ν ∧
        (∀ Φ : E → E, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
          ∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π = 0) ∧
        (∀ Ψ : E → E, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
          ∫ p : E × E × E, ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ ∂π = 0)) := by rfl

/-- Logical characterization of `MeasureTheory.IsEquilibriumThreePlan`. -/
@[simp, grind =] lemma isEquilibriumThreePlan_iff {π : Measure (E × E × E)} {μ ν : Measure E} :
    IsEquilibriumThreePlan π μ ν ↔
      IsProbabilityMeasure π ∧ MemLp (id : E × E × E → E × E × E) 2 π ∧
        π.map Prod.fst = μ ∧ π.map (fun p : E × E × E ↦ p.2.1) = ν ∧
        (∀ Φ : E → E, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
          ∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π = 0) ∧
        (∀ Ψ : E → E, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
          ∫ p : E × E × E, ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ ∂π = 0) := by rfl

/-- An equilibrium three-plan is a probability measure. -/
lemma IsEquilibriumThreePlan.isProbabilityMeasure {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : IsProbabilityMeasure π := h.1

/-- An equilibrium three-plan belongs to $L^2$. -/
lemma IsEquilibriumThreePlan.memLp_id {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : MemLp (id : E × E × E → E × E × E) 2 π := h.2.1

/-- The first marginal of an equilibrium three-plan equals `μ`. -/
lemma IsEquilibriumThreePlan.map_fst {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : π.map Prod.fst = μ := h.2.2.1

/-- The second marginal of an equilibrium three-plan equals `ν`. -/
lemma IsEquilibriumThreePlan.map_snd_fst {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : π.map (fun p : E × E × E ↦ p.2.1) = ν := h.2.2.2.1

/-- The left marginal `μ` of an equilibrium three-plan is a probability measure. -/
lemma IsEquilibriumThreePlan.isProbabilityMeasure_left {π : Measure (E × E × E)}
    {μ ν : Measure E} (h : IsEquilibriumThreePlan π μ ν) : IsProbabilityMeasure μ := by
  have := h.isProbabilityMeasure
  rw [← h.map_fst]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-- The right marginal `ν` of an equilibrium three-plan is a probability measure. -/
lemma IsEquilibriumThreePlan.isProbabilityMeasure_right {π : Measure (E × E × E)}
    {μ ν : Measure E} (h : IsEquilibriumThreePlan π μ ν) : IsProbabilityMeasure ν := by
  have := h.isProbabilityMeasure
  rw [← h.map_snd_fst]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.comp measurable_snd).aemeasurable).mpr inferInstance

/-- The third marginal `π.map (fun p ↦ p.2.2)` of an equilibrium three-plan is a probability
measure. -/
lemma IsEquilibriumThreePlan.isProbabilityMeasure_third {π : Measure (E × E × E)}
    {μ ν : Measure E} (h : IsEquilibriumThreePlan π μ ν) :
    IsProbabilityMeasure (π.map fun p : E × E × E ↦ p.2.2) := by
  have := h.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_snd.comp measurable_snd).aemeasurable).mpr inferInstance

/-- The first coordinate projection is in $L^2$ under an equilibrium three-plan. -/
lemma IsEquilibriumThreePlan.memLp_fst {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : MemLp (Prod.fst : E × E × E → E) 2 π :=
  (ContinuousLinearMap.fst ℝ E (E × E)).comp_memLp' h.memLp_id

/-- The second coordinate projection is in $L^2$ under an equilibrium three-plan. -/
lemma IsEquilibriumThreePlan.memLp_snd_fst {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : MemLp (fun p : E × E × E ↦ p.2.1) 2 π :=
  ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).comp_memLp'
    h.memLp_id

/-- The third coordinate projection is in $L^2$ under an equilibrium three-plan. -/
lemma IsEquilibriumThreePlan.memLp_snd_snd {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : MemLp (fun p : E × E × E ↦ p.2.2) 2 π :=
  ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).comp_memLp'
    h.memLp_id

private def swap12 (E : Type*) : E × E × E → E × E × E := fun p ↦ (p.2.1, p.1, p.2.2)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
private lemma continuous_swap12 : Continuous (swap12 E) := by unfold swap12; fun_prop

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma measurable_swap12 : Measurable (swap12 E) := by unfold swap12; fun_prop

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
private lemma norm_swap12 (p : E × E × E) : ‖swap12 E p‖ = ‖p‖ := by
  simp only [swap12, Prod.norm_def]
  rw [← max_assoc, max_comm ‖p.2.1‖ ‖p.1‖, max_assoc]

private lemma IsEquilibriumThreePlan.swap12 [BorelSpace E] [SecondCountableTopology E]
    {π : Measure (E × E × E)} {μ ν : Measure E} (h : IsEquilibriumThreePlan π μ ν) :
    IsEquilibriumThreePlan (π.map (MeasureTheory.swap12 E)) ν μ := by
  have := h.isProbabilityMeasure
  have hm : Measurable (MeasureTheory.swap12 E) := measurable_swap12
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine (memLp_map_measure_iff continuous_id.aestronglyMeasurable hm.aemeasurable).mpr ?_
    refine h.memLp_id.norm.mono' continuous_swap12.aestronglyMeasurable (ae_of_all π fun p ↦ ?_)
    simp only [Function.comp_apply, id_eq, norm_swap12, le_rfl]
  · rw [Measure.map_map measurable_fst hm]
    simpa [Function.comp_def, MeasureTheory.swap12] using h.map_snd_fst
  · rw [Measure.map_map (g := fun p : E × E × E ↦ p.2.1)
      (measurable_fst.comp measurable_snd) hm]
    simpa [Function.comp_def, MeasureTheory.swap12] using h.map_fst
  · intro Φ hΦ_cd hΦ_cs
    have hcont : Continuous fun p : E × E × E ↦ ⟪p.2.2 - p.1, Φ p.1⟫ :=
      (continuous_snd.comp continuous_snd |>.sub continuous_fst).inner
        (hΦ_cd.continuous.comp continuous_fst)
    rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
    simpa [MeasureTheory.swap12] using h.2.2.2.2.2 Φ hΦ_cd hΦ_cs
  · intro Ψ hΨ_cd hΨ_cs
    have hcont : Continuous fun p : E × E × E ↦ ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ :=
      (continuous_snd.comp continuous_snd |>.sub (continuous_fst.comp continuous_snd)).inner
        (hΨ_cd.continuous.comp (continuous_fst.comp continuous_snd))
    rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
    simpa [MeasureTheory.swap12] using h.2.2.2.2.1 Ψ hΨ_cd hΨ_cs

end EquilibriumBasic

section EquilibriumAccessorsBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The left marginal `μ` of an equilibrium three-plan has finite second moment (`MemLp id 2 μ`).
-/
lemma IsEquilibriumThreePlan.memLp_left {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : MemLp (id : E → E) 2 μ := by
  rw [← h.map_fst]
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable
    measurable_fst.aemeasurable).mpr h.memLp_fst

/-- The right marginal `ν` of an equilibrium three-plan has finite second moment (`MemLp id 2 ν`).
-/
lemma IsEquilibriumThreePlan.memLp_right {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : MemLp (id : E → E) 2 ν := by
  rw [← h.map_snd_fst]
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable
    (measurable_fst.comp measurable_snd).aemeasurable).mpr h.memLp_snd_fst

/-- The third marginal `π.map (fun p ↦ p.2.2)` of an equilibrium three-plan has finite second
moment (`MemLp id 2`). -/
lemma IsEquilibriumThreePlan.memLp_third {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) :
    MemLp (id : E → E) 2 (π.map fun p : E × E × E ↦ p.2.2) :=
  (memLp_map_measure_iff continuous_id.aestronglyMeasurable
    (measurable_snd.comp measurable_snd).aemeasurable).mpr h.memLp_snd_snd

end EquilibriumAccessorsBorel

/-! ### Linear-growth density extension and martingale-coupling equivalence -/

section LinearGrowthAndMartingale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integrable_inner_bounded {α : Type*} [MeasurableSpace α] {η : Measure α}
    {f g : α → E} (hf : Integrable f η) (hg_aesm : AEStronglyMeasurable g η) {M : ℝ}
    (hg_bd : ∀ a : α, ‖g a‖ ≤ M) : Integrable (fun a : α ↦ ⟪f a, g a⟫) η := by
  refine (hf.norm.const_mul (max M 0)).mono' (hf.aestronglyMeasurable.inner hg_aesm)
    (ae_of_all η fun a ↦ ?_)
  rw [Real.norm_eq_abs, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((hg_bd a).trans (le_max_left M 0)) (norm_nonneg _))

private lemma integrable_norm_sub_mul_of_linearGrowth {π : Measure (E × E × E)}
    {μ ν : Measure E} (hπ : IsEquilibriumThreePlan π μ ν)
    {Φ : E → E} (hΦ_meas : Measurable Φ)
    (hΦ_bd : ∃ C : ℝ, ∀ x : E, ‖Φ x‖ ≤ C * (1 + ‖x‖)) :
    Integrable (fun p : E × E × E ↦ ‖p.2.2 - p.1‖ * ‖Φ p.1‖) π := by
  obtain ⟨C, hC⟩ := hΦ_bd
  have := hπ.isProbabilityMeasure
  have h1_sq : Integrable (fun p : E × E × E ↦ (1 + ‖p.1‖) ^ 2) π := by
    refine (integrable_const (2 : ℝ) |>.add
      ((hπ.memLp_fst.integrable_norm_pow two_ne_zero).const_mul 2)).mono'
      ((continuous_const.add continuous_fst.norm).pow 2).aestronglyMeasurable
      (ae_of_all π fun p ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (1 + ‖p.1‖))]
    nlinarith [sq_nonneg (1 - ‖p.1‖)]
  have hdiff_sq := (hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero
  refine ((hdiff_sq.add h1_sq).const_mul (max C 0)).mono'
    ((continuous_snd.comp continuous_snd |>.sub continuous_fst).norm.aestronglyMeasurable.mul
      (hΦ_meas.comp measurable_fst).norm.aestronglyMeasurable)
    (ae_of_all π fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖p.2.2 - p.1‖ * ‖Φ p.1‖
      ≤ ‖p.2.2 - p.1‖ * (max C 0 * (1 + ‖p.1‖)) := mul_le_mul_of_nonneg_left
        ((hC p.1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
        (norm_nonneg _)
    _ ≤ max C 0 * (‖p.2.2 - p.1‖ ^ 2 + (1 + ‖p.1‖) ^ 2) := by
        rw [show ‖p.2.2 - p.1‖ * (max C 0 * (1 + ‖p.1‖)) =
          max C 0 * (‖p.2.2 - p.1‖ * (1 + ‖p.1‖)) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right C 0)
        nlinarith [sq_nonneg (‖p.2.2 - p.1‖ - (1 + ‖p.1‖))]

private lemma integrable_inner_sub_of_linearGrowth {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) {Φ : E → E} (hΦ_meas : Measurable Φ)
    (hΦ_bd : ∃ C : ℝ, ∀ x : E, ‖Φ x‖ ≤ C * (1 + ‖x‖)) :
    Integrable (fun p : E × E × E ↦ ⟪p.2.2 - p.1, Φ p.1⟫) π := by
  have haesm : AEStronglyMeasurable (fun p : E × E × E ↦ ⟪p.2.2 - p.1, Φ p.1⟫) π :=
    ((continuous_snd.comp continuous_snd |>.sub continuous_fst).measurable.aestronglyMeasurable
      |>.inner (hΦ_meas.comp measurable_fst).aestronglyMeasurable)
  refine (integrable_norm_sub_mul_of_linearGrowth hπ hΦ_meas hΦ_bd).mono' haesm
    (ae_of_all π fun p ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma linearGrowth_of_bounded {g : E → E} {M : ℝ} (hM : ∀ x : E, ‖g x‖ ≤ M) :
    ∃ C : ℝ, ∀ x : E, ‖g x‖ ≤ C * (1 + ‖x‖) :=
  ⟨max M 0, fun x ↦ (hM x).trans ((le_max_left M 0).trans
    (le_mul_of_one_le_right (le_max_right M 0) (by linarith [norm_nonneg x])))⟩

private lemma integral_inner_sub_eq_zero_of_compactSupport {π : Measure (E × E × E)}
    {μ ν : Measure E} (hπ : IsEquilibriumThreePlan π μ ν) {g : E → E}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    ∫ p : E × E × E, ⟪p.2.2 - p.1, g p.1⟫ ∂π = 0 := by
  have := hπ.isProbabilityMeasure
  have hdiff_int := (hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable one_le_two |>.norm
  obtain ⟨M, hM⟩ := hg_cs.exists_bound_of_continuous hg_cont
  have hg_int := integrable_inner_sub_of_linearGrowth hπ hg_cont.measurable
    (linearGrowth_of_bounded hM)
  have h_le : ∀ ε : ℝ, 0 < ε → |∫ p : E × E × E, ⟪p.2.2 - p.1, g p.1⟫ ∂π| ≤
      ε * ∫ p : E × E × E, ‖p.2.2 - p.1‖ ∂π := fun ε hε ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (hg_cs.uniformContinuous_of_continuous hg_cont) ε hε
    let φ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
    let g_sm : E → E :=
      φ.normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] g
    have hg_sm_cd : ContDiff ℝ ∞ g_sm :=
      φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
        hg_cont.locallyIntegrable
    have hg_sm_cs : HasCompactSupport g_sm :=
      HasCompactSupport.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ)
        φ.hasCompactSupport_normed hg_cs
    have hsm_zero := hπ.2.2.2.2.1 g_sm hg_sm_cd hg_sm_cs
    obtain ⟨M', hM'⟩ := hg_sm_cs.exists_bound_of_continuous hg_sm_cd.continuous
    have hg_sm_int := integrable_inner_sub_of_linearGrowth hπ hg_sm_cd.continuous.measurable
      (linearGrowth_of_bounded hM')
    have hdist : ∀ x : E, ‖g_sm x - g x‖ ≤ ε := fun x ↦ by
      rw [← dist_eq_norm]
      exact φ.dist_normed_convolution_le hg_cont.aestronglyMeasurable fun y hy ↦ by
        rw [Metric.mem_ball, dist_comm] at hy; rw [dist_comm]; exact (hδ hy).le
    have hsub : (fun p : E × E × E ↦ ⟪p.2.2 - p.1, g p.1 - g_sm p.1⟫) =
        fun p ↦ ⟪p.2.2 - p.1, g p.1⟫ - ⟪p.2.2 - p.1, g_sm p.1⟫ := by
      ext p; rw [inner_sub_right]
    calc |∫ p : E × E × E, ⟪p.2.2 - p.1, g p.1⟫ ∂π|
        = |∫ p : E × E × E, ⟪p.2.2 - p.1, g p.1 - g_sm p.1⟫ ∂π| := by
          rw [hsub, integral_sub hg_int hg_sm_int, hsm_zero, sub_zero]
      _ ≤ ∫ p : E × E × E, ‖⟪p.2.2 - p.1, g p.1 - g_sm p.1⟫‖ ∂π :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ p : E × E × E, ε * ‖p.2.2 - p.1‖ ∂π := by
          refine integral_mono ((hg_int.sub hg_sm_int).congr
            (ae_of_all π fun p ↦ (inner_sub_right _ _ _).symm)).norm
            (hdiff_int.const_mul ε) fun p ↦ ?_
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [mul_comm, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (hdist p.1) (norm_nonneg _)
      _ = ε * ∫ p : E × E × E, ‖p.2.2 - p.1‖ ∂π := integral_const_mul _ _
  by_contra hne
  have hpos : 0 < |∫ p : E × E × E, ⟪p.2.2 - p.1, g p.1⟫ ∂π| := abs_pos.mpr hne
  let I : ℝ := ∫ p : E × E × E, ‖p.2.2 - p.1‖ ∂π
  let K : ℝ := I + 1
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  have hle' :=
    h_le (|∫ p : E × E × E, ⟪p.2.2 - p.1, g p.1⟫ ∂π| / (2 * K)) (by positivity)
  have hmul : (|∫ p : E × E × E, ⟪p.2.2 - p.1, g p.1⟫ ∂π| / (2 * K)) * I ≤
      |∫ p : E × E × E, ⟪p.2.2 - p.1, g p.1⟫ ∂π| / 2 :=
    (mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one I)) (by positivity)).trans_eq
      (by rw [div_mul_eq_mul_div, mul_comm _ K, mul_comm 2 K, mul_div_mul_left _ _ hK_pos.ne'])
  linarith

/-- **Linear-growth test extension** (first marginal): if `π` is an equilibrium three-plan between
`μ` and `ν`, then $\iiint_{E^3} \langle z - x, \Phi(x) \rangle\,\mathrm{d}\pi(x,y,z) = 0$ holds
for every Borel measurable vector field $\Phi : E \to E$ of linear growth. -/
theorem IsEquilibriumThreePlan.integral_inner_sub_eq_zero_of_linearGrowth
    {π : Measure (E × E × E)} {μ ν : Measure E} (hπ : IsEquilibriumThreePlan π μ ν)
    {Φ : E → E} (hΦ_meas : Measurable Φ)
    (hΦ_bd : ∃ C : ℝ, ∀ x : E, ‖Φ x‖ ≤ C * (1 + ‖x‖)) :
    ∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π = 0 := by
  have := hπ.isProbabilityMeasure
  have hdiff_int := (hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable one_le_two |>.norm
  let w : E × E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ‖p.2.2 - p.1‖
  let η : Measure E := (π.withDensity w).map Prod.fst
  have hw_meas : Measurable w :=
    ((continuous_snd.comp continuous_snd |>.sub continuous_fst).norm).measurable.ennreal_ofReal
  have : IsFiniteMeasure (π.withDensity w) :=
    isFiniteMeasure_withDensity_ofReal hdiff_int.hasFiniteIntegral
  have : IsFiniteMeasure η := Measure.isFiniteMeasure_map _ Prod.fst
  have hΦ_int_pi := integrable_norm_sub_mul_of_linearGrowth hπ hΦ_meas hΦ_bd
  have hΦ_int_η : Integrable Φ η := by
    refine (integrable_map_measure hΦ_meas.aestronglyMeasurable measurable_fst.aemeasurable).mpr ?_
    refine (integrable_withDensity_iff_integrable_smul' hw_meas
      (ae_of_all π fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
    have hsmul_eq : (fun p : E × E × E ↦ (w p).toReal • (Φ ∘ Prod.fst) p) =
        fun p ↦ ‖p.2.2 - p.1‖ • Φ p.1 := by
      ext p; simp only [w, ENNReal.toReal_ofReal (norm_nonneg _), Function.comp_apply]
    rw [hsmul_eq]
    refine hΦ_int_pi.mono' (hdiff_int.aestronglyMeasurable.smul
      (hΦ_meas.comp measurable_fst).aestronglyMeasurable) (ae_of_all π fun p ↦ ?_)
    simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg _), le_rfl]
  have h_le : ∀ ε : ℝ, 0 < ε →
      |∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π| ≤ ε := fun ε hε ↦ by
    obtain ⟨g, hg_cs, hg_int_sub, hg_cont, hg_int_η⟩ :=
      hΦ_int_η.exists_hasCompactSupport_integral_sub_le hε
    have hg_zero := integral_inner_sub_eq_zero_of_compactSupport hπ hg_cont hg_cs
    have hΦ_pi := integrable_inner_sub_of_linearGrowth hπ hΦ_meas hΦ_bd
    obtain ⟨M, hM⟩ := hg_cs.exists_bound_of_continuous hg_cont
    have hg_pi := integrable_inner_sub_of_linearGrowth hπ hg_cont.measurable
      (linearGrowth_of_bounded hM)
    have hsub_pi :
        Integrable (fun p : E × E × E ↦ ‖p.2.2 - p.1‖ * ‖Φ p.1 - g p.1‖) π := by
      have h2 := (integrable_map_measure
        (hΦ_meas.sub hg_cont.measurable).norm.aestronglyMeasurable
        measurable_fst.aemeasurable).mp (hΦ_int_η.sub hg_int_η).norm
      rw [integrable_withDensity_iff hw_meas (ae_of_all π fun _ ↦ ENNReal.ofReal_lt_top)] at h2
      exact h2.congr (ae_of_all π fun p ↦ by
        simp only [w, ENNReal.toReal_ofReal (norm_nonneg _), Function.comp_apply, Pi.sub_apply,
          mul_comm])
    have hsub_eq : ∫ p : E × E × E, ‖p.2.2 - p.1‖ * ‖Φ p.1 - g p.1‖ ∂π =
        ∫ x : E, ‖Φ x - g x‖ ∂η := by
      symm
      calc ∫ x : E, ‖Φ x - g x‖ ∂η
          = ∫ p : E × E × E, ‖Φ p.1 - g p.1‖ ∂(π.withDensity w) :=
            integral_map measurable_fst.aemeasurable
              (hΦ_meas.sub hg_cont.measurable).norm.aestronglyMeasurable
        _ = ∫ p : E × E × E, (w p).toReal • ‖Φ p.1 - g p.1‖ ∂π :=
            integral_withDensity_eq_integral_toReal_smul
              (g := fun p : E × E × E ↦ ‖Φ p.1 - g p.1‖) hw_meas
              (ae_of_all π fun _ ↦ ENNReal.ofReal_lt_top)
        _ = ∫ p : E × E × E, ‖p.2.2 - p.1‖ * ‖Φ p.1 - g p.1‖ ∂π :=
            integral_congr_ae (ae_of_all π fun p ↦ by
              simp only [w, ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul])
    have hsub : (fun p : E × E × E ↦ ⟪p.2.2 - p.1, Φ p.1 - g p.1⟫) =
        fun p ↦ ⟪p.2.2 - p.1, Φ p.1⟫ - ⟪p.2.2 - p.1, g p.1⟫ := by
      ext p; rw [inner_sub_right]
    calc |∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π|
        = |∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1 - g p.1⟫ ∂π| := by
          rw [hsub, integral_sub hΦ_pi hg_pi, hg_zero, sub_zero]
      _ ≤ ∫ p : E × E × E, ‖⟪p.2.2 - p.1, Φ p.1 - g p.1⟫‖ ∂π :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ p : E × E × E, ‖p.2.2 - p.1‖ * ‖Φ p.1 - g p.1‖ ∂π :=
          integral_mono ((hΦ_pi.sub hg_pi).congr
            (ae_of_all π fun p ↦ (inner_sub_right _ _ _).symm)).norm hsub_pi
            fun p ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ = ∫ x : E, ‖Φ x - g x‖ ∂η := hsub_eq
      _ ≤ ε := hg_int_sub
  by_contra hne
  have hpos : 0 < |∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π| := abs_pos.mpr hne
  linarith [h_le (|∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π| / 2) (half_pos hpos)]

/-- **Linear-growth test extension** (second marginal): if `π` is an equilibrium three-plan between
`μ` and `ν`, then $\iiint_{E^3} \langle z - y, \Psi(y) \rangle\,\mathrm{d}\pi(x,y,z) = 0$ holds
for every Borel measurable vector field $\Psi : E \to E$ of linear growth. -/
theorem IsEquilibriumThreePlan.integral_inner_sub_snd_eq_zero_of_linearGrowth
    {π : Measure (E × E × E)} {μ ν : Measure E} (hπ : IsEquilibriumThreePlan π μ ν)
    {Ψ : E → E} (hΨ_meas : Measurable Ψ)
    (hΨ_bd : ∃ C : ℝ, ∀ y : E, ‖Ψ y‖ ≤ C * (1 + ‖y‖)) :
    ∫ p : E × E × E, ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ ∂π = 0 := by
  have hswap := hπ.swap12.integral_inner_sub_eq_zero_of_linearGrowth hΨ_meas hΨ_bd
  have haesm : AEStronglyMeasurable (fun p : E × E × E ↦ ⟪p.2.2 - p.1, Ψ p.1⟫)
      (π.map (MeasureTheory.swap12 E)) :=
    ((continuous_snd.comp continuous_snd |>.sub continuous_fst).measurable.aestronglyMeasurable
      |>.inner (hΨ_meas.comp measurable_fst).aestronglyMeasurable)
  rw [integral_map measurable_swap12.aemeasurable haesm] at hswap
  simpa [MeasureTheory.swap12] using hswap

omit [BorelSpace E] in
private lemma integral_inner_sub_const_eq_zero {η : Measure E} [IsProbabilityMeasure η] {m : E}
    (hη : Integrable (fun y : E ↦ y) η) (hm : ∫ y : E, y ∂η = m) (v : E) :
    ∫ y : E, ⟪y - m, v⟫ ∂η = 0 := by
  have hcomm := (innerSL ℝ v).integral_comp_comm (hη.sub (integrable_const m))
  change ∫ y : E, innerSL ℝ v (y - m) ∂η = innerSL ℝ v (∫ y : E, (y - m) ∂η) at hcomm
  simp only [innerSL_apply_apply] at hcomm
  rw [show (fun y : E ↦ ⟪y - m, v⟫) = fun y ↦ ⟪v, y - m⟫ from by
      ext y; exact real_inner_comm _ _,
    hcomm, integral_sub hη (integrable_const m), hm, integral_const, probReal_univ, one_smul,
    sub_self, inner_zero_right]

private lemma isMartingaleCouplingMeasure_proj13 {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) :
    ProbabilityTheory.IsMartingaleCouplingMeasure (π.map fun p : E × E × E ↦ (p.1, p.2.2))
      μ (π.map fun p : E × E × E ↦ p.2.2) := by
  have := hπ.isProbabilityMeasure
  let proj13 : E × E × E → E × E := fun p ↦ (p.1, p.2.2)
  have hproj13_meas : Measurable proj13 :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hcoup : TauCeti.IsCoupling (π.map proj13) μ (π.map fun p : E × E × E ↦ p.2.2) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hproj13_meas]; exact hπ.map_fst,
      by rw [Measure.snd, Measure.map_map measurable_snd hproj13_meas]; rfl⟩
  have := hπ.isProbabilityMeasure_left
  refine ProbabilityTheory.isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
    ⟨hcoup, inferInstance, hπ.memLp_left.integrable one_le_two,
      hπ.memLp_third.integrable one_le_two, fun s hs ↦ ?_⟩
  have hdiff_int := (hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable one_le_two
  let w : E := ∫ p in Prod.fst ⁻¹' s, (p.2.2 - p.1) ∂π
  have hw_zero : w = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have hcomm :=
      (innerSL ℝ w).integral_comp_comm (hdiff_int.integrableOn (s := Prod.fst ⁻¹' s))
    change ∫ p in Prod.fst ⁻¹' s, ⟪w, p.2.2 - p.1⟫ ∂π = ⟪w, w⟫ at hcomm
    have hcomm' : ⟪w, w⟫ = ∫ p in Prod.fst ⁻¹' s, ⟪p.2.2 - p.1, w⟫ ∂π := by
      simpa only [real_inner_comm (x := w)] using hcomm.symm
    rw [hcomm', ← integral_indicator (measurable_fst hs)]
    have heq_ind :
        Set.indicator (Prod.fst ⁻¹' s) (fun p : E × E × E ↦ ⟪p.2.2 - p.1, w⟫) =
        fun p ↦ ⟪p.2.2 - p.1, s.indicator (fun _ ↦ w) p.1⟫ := by
      ext p; by_cases hp : p.1 ∈ s <;> simp [hp]
    rw [heq_ind]
    exact hπ.integral_inner_sub_eq_zero_of_linearGrowth (measurable_const.indicator hs)
      ⟨‖w‖, fun x ↦ by
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx]
          exact le_mul_of_one_le_right (norm_nonneg w) (by linarith [norm_nonneg x])
        · simp only [Set.indicator_of_notMem hx, norm_zero]; positivity⟩
  have hpre : proj13 ⁻¹' (s ×ˢ Set.univ) = Prod.fst ⁻¹' s := by ext p; simp [proj13]
  rw [setIntegral_map (hs.prod MeasurableSet.univ) continuous_snd.aestronglyMeasurable
      hproj13_meas.aemeasurable, hpre, ← hπ.map_fst,
    setIntegral_map hs (f := fun x : E ↦ x) continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable]
  exact sub_eq_zero.mp <| by
    rw [← integral_sub (hπ.memLp_snd_snd.integrable one_le_two).integrableOn
      (hπ.memLp_fst.integrable one_le_two).integrableOn]
    exact hw_zero

private lemma eq_zero_of_isMartingaleCouplingMeasure_proj13 {π : Measure (E × E × E)}
    {μ : Measure E} [IsProbabilityMeasure π]
    (h13 : ProbabilityTheory.IsMartingaleCouplingMeasure
      (π.map fun p : E × E × E ↦ (p.1, p.2.2)) μ (π.map fun p : E × E × E ↦ p.2.2))
    {Φ : E → E} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    ∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π = 0 := by
  let proj13 : E × E × E → E × E := fun p ↦ (p.1, p.2.2)
  have hproj13_meas : Measurable proj13 :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hcont : Continuous fun q : E × E ↦ ⟪q.2 - q.1, Φ q.1⟫ :=
    (continuous_snd.sub continuous_fst).inner (hΦ_cd.continuous.comp continuous_fst)
  change ∫ p : E × E × E, (fun q : E × E ↦ ⟪q.2 - q.1, Φ q.1⟫) (proj13 p) ∂π = 0
  rw [← integral_map hproj13_meas.aemeasurable hcont.aestronglyMeasurable]
  let π13 := π.map proj13
  have := h13.isFiniteMeasure
  have : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure π13 :=
      (Measure.isProbabilityMeasure_map_iff hproj13_meas.aemeasurable).mpr inferInstance
    rw [← h13.fst_eq, Measure.fst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  obtain ⟨M, hM⟩ := hΦ_cs.exists_bound_of_continuous hΦ_cd.continuous
  have hint : Integrable (fun q : E × E ↦ ⟪q.2 - q.1, Φ q.1⟫) π13 :=
    integrable_inner_bounded (h13.integrable_snd.sub h13.integrable_fst)
      (hΦ_cd.continuous.comp continuous_fst).aestronglyMeasurable fun q ↦ hM q.1
  change Integrable (fun q : E × E ↦ ⟪q.2 - q.1, Φ q.1⟫) (π.map proj13) at hint
  change ∫ q : E × E, ⟪q.2 - q.1, Φ q.1⟫ ∂(π.map proj13) = 0
  rw [← h13.isCoupling.compProd_condKernel] at hint ⊢
  rw [Measure.integral_compProd hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h13.ae_integral_condKernel_eq,
    (h13.isCoupling.compProd_condKernel ▸ h13.integrable_snd).ae_of_compProd]
    with x hx_mean hx_int
  exact integral_inner_sub_const_eq_zero hx_int hx_mean (Φ x)

/-- **Martingale-coupling characterization**: a second-moment probability measure `π` on
$E \times E \times E$ belongs to $\Sigma(\mu, \nu)$ if and only if its $(1,3)$- and $(2,3)$-pair
marginals are one-step martingale couplings of $\mu$ and $\nu$ to the third marginal $\rho$. -/
theorem isEquilibriumThreePlan_iff_isMartingaleCouplingMeasure
    {π : Measure (E × E × E)} {μ ν : Measure E} [IsProbabilityMeasure π]
    (hπ : MemLp (id : E × E × E → E × E × E) 2 π) :
    IsEquilibriumThreePlan π μ ν ↔
      ProbabilityTheory.IsMartingaleCouplingMeasure
          (π.map fun p : E × E × E ↦ (p.1, p.2.2))
          μ (π.map fun p : E × E × E ↦ p.2.2) ∧
        ProbabilityTheory.IsMartingaleCouplingMeasure
          (π.map fun p : E × E × E ↦ (p.2.1, p.2.2))
          ν (π.map fun p : E × E × E ↦ p.2.2) := by
  constructor
  · intro heq
    refine ⟨isMartingaleCouplingMeasure_proj13 heq, ?_⟩
    have h23 := isMartingaleCouplingMeasure_proj13 heq.swap12
    have hmap1 : (π.map (MeasureTheory.swap12 E)).map (fun p : E × E × E ↦ (p.1, p.2.2)) =
        π.map (fun p : E × E × E ↦ (p.2.1, p.2.2)) := by
      rw [Measure.map_map (g := fun p : E × E × E ↦ (p.1, p.2.2))
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) measurable_swap12]; rfl
    have hmap2 : (π.map (MeasureTheory.swap12 E)).map (fun p : E × E × E ↦ p.2.2) =
        π.map (fun p : E × E × E ↦ p.2.2) := by
      rw [Measure.map_map (g := fun p : E × E × E ↦ p.2.2)
        (measurable_snd.comp measurable_snd) measurable_swap12]; rfl
    rwa [hmap1, hmap2] at h23
  · rintro ⟨h13, h23⟩
    have hfst : π.map Prod.fst = μ := by
      have h := h13.fst_eq
      rwa [Measure.fst, Measure.map_map (f := fun p : E × E × E ↦ (p.1, p.2.2))
        measurable_fst (measurable_fst.prodMk (measurable_snd.comp measurable_snd))] at h
    have hsnd : π.map (fun p : E × E × E ↦ p.2.1) = ν := by
      have h := h23.fst_eq
      rwa [Measure.fst, Measure.map_map (f := fun p : E × E × E ↦ (p.2.1, p.2.2))
        measurable_fst ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_snd))] at h
    refine ⟨inferInstance, hπ, hfst, hsnd,
      fun Φ hΦ_cd hΦ_cs ↦ eq_zero_of_isMartingaleCouplingMeasure_proj13 h13 hΦ_cd hΦ_cs,
      fun Ψ hΨ_cd hΨ_cs ↦ ?_⟩
    have hswap_prob : IsProbabilityMeasure (π.map (MeasureTheory.swap12 E)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap12.aemeasurable).mpr inferInstance
    have h13' : ProbabilityTheory.IsMartingaleCouplingMeasure
        ((π.map (MeasureTheory.swap12 E)).map fun p : E × E × E ↦ (p.1, p.2.2))
        ν ((π.map (MeasureTheory.swap12 E)).map fun p : E × E × E ↦ p.2.2) := by
      rw [Measure.map_map (g := fun p : E × E × E ↦ (p.1, p.2.2))
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) measurable_swap12,
        Measure.map_map (g := fun p : E × E × E ↦ p.2.2)
          (measurable_snd.comp measurable_snd) measurable_swap12]
      exact h23
    have h0 := eq_zero_of_isMartingaleCouplingMeasure_proj13 h13' hΨ_cd hΨ_cs
    have hcont : Continuous fun p : E × E × E ↦ ⟪p.2.2 - p.1, Ψ p.1⟫ :=
      (continuous_snd.comp continuous_snd |>.sub continuous_fst).inner
        (hΨ_cd.continuous.comp continuous_fst)
    rw [integral_map measurable_swap12.aemeasurable hcont.aestronglyMeasurable] at h0
    simpa [MeasureTheory.swap12] using h0

/-- Under an equilibrium three-plan `π` between `μ` and `ν`, `μ` precedes the third marginal in
convex stochastic order. -/
theorem IsEquilibriumThreePlan.convexOrder_left {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) :
    ProbabilityTheory.ConvexOrder μ (π.map fun p : E × E × E ↦ p.2.2) := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure_left
  exact ((isEquilibriumThreePlan_iff_isMartingaleCouplingMeasure h.memLp_id).mp h).1.convexOrder

/-- Under an equilibrium three-plan `π` between `μ` and `ν`, `ν` precedes the third marginal in
convex stochastic order. -/
theorem IsEquilibriumThreePlan.convexOrder_right {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) :
    ProbabilityTheory.ConvexOrder ν (π.map fun p : E × E × E ↦ p.2.2) := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure_right
  exact ((isEquilibriumThreePlan_iff_isMartingaleCouplingMeasure h.memLp_id).mp h).2.convexOrder

/-- An equilibrium three-plan between `μ` and `ν` certifies equality of means
`measureMean μ = measureMean ν`. -/
theorem IsEquilibriumThreePlan.measureMean_eq {π : Measure (E × E × E)} {μ ν : Measure E}
    (h : IsEquilibriumThreePlan π μ ν) : measureMean μ = measureMean ν := by
  rw [measureMean_def, measureMean_def, h.convexOrder_left.integral_id_eq,
    ← h.convexOrder_right.integral_id_eq]

end LinearGrowthAndMartingale

/-! ### Variance decomposition, weak duality, feasibility, and plan attainment -/

section RadialRetract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def radialRetract (r : ℝ) (z : E) : E := (r / max r ‖z‖) • z

private lemma continuous_radialRetract {r : ℝ} (hr : 0 < r) :
    Continuous (radialRetract r : E → E) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun z ↦
    (hr.trans_le (le_max_left r ‖z‖)).ne').smul continuous_id

private lemma norm_radialRetract_le {r : ℝ} (hr : 0 < r) (z : E) :
    ‖radialRetract r z‖ ≤ r := by
  rw [radialRetract, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le (hr.le.trans (le_max_left r ‖z‖)))]
  rcases le_total ‖z‖ r with hz | hz
  · rw [max_eq_left hz, div_self hr.ne', one_mul]; exact hz
  · rw [max_eq_right hz, div_mul_cancel₀ r (hr.trans_le hz).ne']

private lemma norm_sub_radialRetract_le {r : ℝ} (hr : 0 < r) (z : E) :
    ‖z - radialRetract r z‖ ≤ if r < ‖z‖ then ‖z‖ else 0 := by
  rw [radialRetract]
  rcases lt_or_ge r ‖z‖ with hz | hz
  · simp only [hz, ↓reduceIte, max_eq_right hz.le]
    rw [show z - (r / ‖z‖) • z = ((‖z‖ - r) / ‖z‖) • z by
        rw [sub_div, div_self (hr.trans hz).ne', sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hz.le) (norm_nonneg z)),
      div_mul_cancel₀ _ (hr.trans hz).ne']
    linarith
  · simp only [not_lt.mpr hz, ↓reduceIte, max_eq_left hz, div_self hr.ne', one_smul, sub_self,
      norm_zero, le_rfl]

end RadialRetract

section VarianceAndDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_threePointCost {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) :
    Integrable (fun p : E × E × E ↦ (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2) π :=
  (((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero).add
    ((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero)).div_const 2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma lintegral_ofReal_threePointCost {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) :
    ∫⁻ p : E × E × E,
      ENNReal.ofReal ((‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2) ∂π =
        ENNReal.ofReal (threePointCost π) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_threePointCost hπ)
    (ae_of_all _ fun _ ↦ by positivity)).symm

/-- **Variance decomposition**: for any equilibrium three-plan `π` between `μ` and `ν`,
$J(\pi) = V(\rho) - \frac{1}{2}(V(\mu) + V(\nu))$ where $\rho = (\mathrm{pr}_3)_\# \pi$. -/
theorem threePointCost_eq_variance_sub {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) :
    threePointCost π =
      measureVariance (π.map fun p : E × E × E ↦ p.2.2) -
        (measureVariance μ + measureVariance ν) / 2 := by
  have := hπ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure_left
  have := hπ.isProbabilityMeasure_right
  have := hπ.isProbabilityMeasure_third
  have hlin_id : ∃ C : ℝ, ∀ x : E, ‖(id : E → E) x‖ ≤ C * (1 + ‖x‖) :=
    ⟨1, fun x ↦ by simp only [id_eq, one_mul]; linarith⟩
  have h1 := hπ.integral_inner_sub_eq_zero_of_linearGrowth measurable_id hlin_id
  have h2 := hπ.integral_inner_sub_snd_eq_zero_of_linearGrowth measurable_id hlin_id
  have hfst_sq := hπ.memLp_fst.integrable_norm_pow two_ne_zero
  have hsnd_sq := hπ.memLp_snd_fst.integrable_norm_pow two_ne_zero
  have htrd_sq := hπ.memLp_snd_snd.integrable_norm_pow two_ne_zero
  have hint_z_x : Integrable (fun p : E × E × E ↦ ⟪p.2.2, p.1⟫) π :=
    ((integrable_inner_sub_of_linearGrowth hπ measurable_id hlin_id).add hfst_sq).congr
      (ae_of_all π fun p ↦ by
        simp only [Pi.add_apply, id_eq, inner_sub_left, real_inner_self_eq_norm_sq, sub_add_cancel])
  have hint_z_y : Integrable (fun p : E × E × E ↦ ⟪p.2.2, p.2.1⟫) π := by
    have h := integrable_inner_sub_of_linearGrowth hπ.swap12 measurable_id hlin_id
    have haesm : AEStronglyMeasurable (fun p : E × E × E ↦ ⟪p.2.2 - p.1, p.1⟫)
        (π.map (MeasureTheory.swap12 E)) :=
      ((continuous_snd.comp continuous_snd |>.sub continuous_fst).inner
        continuous_fst).aestronglyMeasurable
    exact (((integrable_map_measure haesm measurable_swap12.aemeasurable).mp h).add hsnd_sq).congr
      (ae_of_all π fun p ↦ by
        simp only [Pi.add_apply, Function.comp_apply, MeasureTheory.swap12, inner_sub_left,
          real_inner_self_eq_norm_sq, sub_add_cancel])
  have hzx :
      ∫ p : E × E × E, ⟪p.2.2, p.1⟫ ∂π = ∫ p : E × E × E, ‖p.1‖ ^ 2 ∂π :=
    sub_eq_zero.mp <| by
      rw [← integral_sub hint_z_x hfst_sq]
      simpa only [id_eq, inner_sub_left, real_inner_self_eq_norm_sq] using h1
  have hzy :
      ∫ p : E × E × E, ⟪p.2.2, p.2.1⟫ ∂π = ∫ p : E × E × E, ‖p.2.1‖ ^ 2 ∂π :=
    sub_eq_zero.mp <| by
      rw [← integral_sub hint_z_y hsnd_sq]
      simpa only [id_eq, inner_sub_left, real_inner_self_eq_norm_sq] using h2
  have hexpand : (fun p : E × E × E ↦ (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2) =
      fun p ↦ ((‖p.2.2‖ ^ 2 - ⟪p.2.2, p.1⟫) - ⟪p.2.2, p.2.1⟫) + ‖p.1‖ ^ 2 / 2 +
        ‖p.2.1‖ ^ 2 / 2 := by
    ext p; rw [norm_sub_sq_real, norm_sub_sq_real]; ring
  rw [threePointCost_def, hexpand,
    integral_add (f := fun p : E × E × E ↦
        ((‖p.2.2‖ ^ 2 - ⟪p.2.2, p.1⟫) - ⟪p.2.2, p.2.1⟫) + ‖p.1‖ ^ 2 / 2)
      (g := fun p : E × E × E ↦ ‖p.2.1‖ ^ 2 / 2)
      (((htrd_sq.sub hint_z_x).sub hint_z_y).add (hfst_sq.div_const 2)) (hsnd_sq.div_const 2),
    integral_add
      (f := fun p : E × E × E ↦ (‖p.2.2‖ ^ 2 - ⟪p.2.2, p.1⟫) - ⟪p.2.2, p.2.1⟫)
      (g := fun p : E × E × E ↦ ‖p.1‖ ^ 2 / 2)
      ((htrd_sq.sub hint_z_x).sub hint_z_y) (hfst_sq.div_const 2),
    integral_sub (f := fun p : E × E × E ↦ ‖p.2.2‖ ^ 2 - ⟪p.2.2, p.1⟫)
      (g := fun p : E × E × E ↦ ⟪p.2.2, p.2.1⟫) (htrd_sq.sub hint_z_x) hint_z_y,
    integral_sub (f := fun p : E × E × E ↦ ‖p.2.2‖ ^ 2)
      (g := fun p : E × E × E ↦ ⟪p.2.2, p.1⟫) htrd_sq hint_z_x,
    integral_div, integral_div, hzx, hzy]
  have hmap_x : ∫ p : E × E × E, ‖p.1‖ ^ 2 ∂π = ∫ x : E, ‖x‖ ^ 2 ∂μ := by
    rw [← hπ.map_fst]
    exact (integral_map (f := fun x : E ↦ ‖x‖ ^ 2) measurable_fst.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable).symm
  have hmap_y : ∫ p : E × E × E, ‖p.2.1‖ ^ 2 ∂π = ∫ y : E, ‖y‖ ^ 2 ∂ν := by
    rw [← hπ.map_snd_fst]
    exact (integral_map (φ := fun p : E × E × E ↦ p.2.1) (f := fun y : E ↦ ‖y‖ ^ 2)
      (measurable_fst.comp measurable_snd).aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable).symm
  have hmap_z : ∫ p : E × E × E, ‖p.2.2‖ ^ 2 ∂π =
      ∫ z : E, ‖z‖ ^ 2 ∂(π.map fun p : E × E × E ↦ p.2.2) :=
    (integral_map (φ := fun p : E × E × E ↦ p.2.2) (f := fun z : E ↦ ‖z‖ ^ 2)
      (measurable_snd.comp measurable_snd).aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable).symm
  have hvar_μ := measureVariance_eq_integral_norm_sq_sub μ hπ.memLp_left
  have hvar_ν := measureVariance_eq_integral_norm_sq_sub ν hπ.memLp_right
  have hvar_ρ := measureVariance_eq_integral_norm_sq_sub _ hπ.memLp_third
  have hm_μρ : measureMean μ = measureMean (π.map fun p : E × E × E ↦ p.2.2) := by
    rw [measureMean_def, measureMean_def]; exact hπ.convexOrder_left.integral_id_eq
  have hm_νρ : measureMean ν = measureMean (π.map fun p : E × E × E ↦ p.2.2) := by
    rw [measureMean_def, measureMean_def]; exact hπ.convexOrder_right.integral_id_eq
  rw [hm_μρ] at hvar_μ
  rw [hm_νρ] at hvar_ν
  rw [hmap_x, hmap_y, hmap_z]
  linarith

/-- **Weak duality** (extended): for every equilibrium three-plan `π` between `μ` and `ν`,
`zolotarev2EDist μ ν ≤ ENNReal.ofReal (threePointCost π)`. -/
theorem zolotarev2EDist_le_ofReal_threePointCost {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) :
    zolotarev2EDist μ ν ≤ ENNReal.ofReal (threePointCost π) := by
  have := hπ.isProbabilityMeasure
  have := hπ.isProbabilityMeasure_left
  have := hπ.isProbabilityMeasure_right
  rw [zolotarev2EDist_def]
  refine iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
  have hu_cd := (hasOneLipGrad_iff.mp hu).1
  have hu_lip := (hasOneLipGrad_iff.mp hu).2
  have hgrad_bd : ∃ C : ℝ, ∀ x : E, ‖gradient u x‖ ≤ C * (1 + ‖x‖) :=
    ⟨max ‖gradient u 0‖ 1, fun x ↦ by
      have h1 : ‖gradient u x - gradient u 0‖ ≤ ‖x‖ := by
        simpa only [sub_zero, NNReal.coe_one, one_mul, dist_eq_norm] using hu_lip.dist_le_mul x 0
      have h2 : ‖gradient u x‖ ≤ ‖gradient u 0‖ + ‖x‖ :=
        (norm_le_norm_sub_add (gradient u x) (gradient u 0)).trans (by linarith)
      nlinarith [le_max_left ‖gradient u 0‖ 1, le_max_right ‖gradient u 0‖ 1,
        norm_nonneg x]⟩
  have h1 := hπ.integral_inner_sub_eq_zero_of_linearGrowth hu_lip.continuous.measurable hgrad_bd
  have h2 := hπ.integral_inner_sub_snd_eq_zero_of_linearGrowth
    hu_lip.continuous.measurable hgrad_bd
  have hu_cont := hu_cd.continuous
  have hu_fst : Integrable (fun p : E × E × E ↦ u p.1) π :=
    (integrable_map_measure hu_cont.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hπ.map_fst ▸ hu.integrable hπ.memLp_left)
  have hu_snd : Integrable (fun p : E × E × E ↦ u p.2.1) π :=
    (integrable_map_measure hu_cont.aestronglyMeasurable
      (measurable_fst.comp measurable_snd).aemeasurable).mp
      (hπ.map_snd_fst ▸ hu.integrable hπ.memLp_right)
  have h_inn1 : Integrable (fun p : E × E × E ↦ ⟪gradient u p.1, p.2.2 - p.1⟫) π :=
    (integrable_inner_sub_of_linearGrowth hπ hu_lip.continuous.measurable hgrad_bd).congr
      (ae_of_all π fun p ↦ real_inner_comm _ _)
  have h_inn2 : Integrable (fun p : E × E × E ↦ ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) π := by
    have h := integrable_inner_sub_of_linearGrowth hπ.swap12 hu_lip.continuous.measurable hgrad_bd
    have haesm : AEStronglyMeasurable (fun p : E × E × E ↦ ⟪p.2.2 - p.1, gradient u p.1⟫)
        (π.map (MeasureTheory.swap12 E)) :=
      ((continuous_snd.comp continuous_snd |>.sub continuous_fst).inner
        (hu_lip.continuous.comp continuous_fst)).aestronglyMeasurable
    exact ((integrable_map_measure haesm measurable_swap12.aemeasurable).mp h).congr
      (ae_of_all π fun p ↦ real_inner_comm _ _)
  have hmu : ∫ x : E, u x ∂μ = ∫ p : E × E × E, u p.1 ∂π := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hu_cont.aestronglyMeasurable]
  have hnu : ∫ y : E, u y ∂ν = ∫ p : E × E × E, u p.2.1 ∂π := by
    rw [← hπ.map_snd_fst]
    exact integral_map (φ := fun p : E × E × E ↦ p.2.1) (f := u)
      (measurable_fst.comp measurable_snd).aemeasurable hu_cont.aestronglyMeasurable
  have h1' : ∫ p : E × E × E, ⟪gradient u p.1, p.2.2 - p.1⟫ ∂π = 0 := by
    simpa only [real_inner_comm] using h1
  have h2' : ∫ p : E × E × E, ⟪gradient u p.2.1, p.2.2 - p.2.1⟫ ∂π = 0 := by
    simpa only [real_inner_comm] using h2
  have h_eq : (∫ y : E, u y ∂ν) - (∫ x : E, u x ∂μ) =
      ∫ p : E × E × E,
        ((u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
          (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫)) ∂π := by
    rw [integral_sub (f := fun p : E × E × E ↦ u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫)
        (g := fun p : E × E × E ↦ u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫)
        (hu_snd.add h_inn2) (hu_fst.add h_inn1),
      integral_add (f := fun p : E × E × E ↦ u p.2.1)
        (g := fun p : E × E × E ↦ ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) hu_snd h_inn2,
      integral_add (f := fun p : E × E × E ↦ u p.1)
        (g := fun p : E × E × E ↦ ⟪gradient u p.1, p.2.2 - p.1⟫) hu_fst h_inn1,
      h1', h2', add_zero, add_zero, hmu, hnu]
  rw [h_eq, threePointCost_def]
  exact integral_mono ((hu_snd.add h_inn2).sub (hu_fst.add h_inn1)) (integrable_threePointCost hπ)
    fun p ↦ (hasOneLipGrad_iff_threePoint (hu_cd.differentiable one_ne_zero)).mp
      hu p.1 p.2.1 p.2.2

/-- **Weak duality** (real-valued): for every equilibrium three-plan `π` between `μ` and `ν`,
`zolotarev2Dist μ ν ≤ threePointCost π`. -/
theorem zolotarev2Dist_le_threePointCost {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) :
    zolotarev2Dist μ ν ≤ threePointCost π := by
  rw [zolotarev2Dist_def, ← ENNReal.toReal_ofReal (threePointCost_nonneg π)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (zolotarev2EDist_le_ofReal_threePointCost hπ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_triple_le_sum (x y z : E) : ‖(x, y, z)‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  simp only [Prod.norm_def]
  rcases le_total ‖x‖ (max ‖y‖ ‖z‖) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total ‖y‖ ‖z‖ with h2 | h2
    · rw [max_eq_right h2]; linarith [norm_nonneg x, norm_nonneg y]
    · rw [max_eq_left h2]; linarith [norm_nonneg x, norm_nonneg z]
  · rw [max_eq_left h1]; linarith [norm_nonneg y, norm_nonneg z]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_triple_sq_le_sum_sq (p : E × E × E) :
    ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
  rw [Prod.norm_def, Prod.norm_def]
  rcases le_total ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total ‖p.2.1‖ ‖p.2.2‖ with h2 | h2
    · rw [max_eq_right h2]; linarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2.1‖]
    · rw [max_eq_left h2]; linarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2.2‖]
  · rw [max_eq_left h1]; linarith [sq_nonneg ‖p.2.1‖, sq_nonneg ‖p.2.2‖]

/-- **Explicit feasible equilibrium three-plan**: when $\mu, \nu \in \mathcal{P}_2(E)$ have equal
means $E(\mu) = E(\nu) =: m$, pushing forward $\mu \otimes \nu$ along
$(x, y) \mapsto (x, y, x + y - m)$ yields an equilibrium three-plan $\pi_0 \in \Sigma(\mu, \nu)$ of
cost $\frac{1}{2}(V(\mu) + V(\nu))$. -/
theorem exists_isEquilibriumThreePlan_of_measureMean_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ π : Measure (E × E × E), IsEquilibriumThreePlan π μ ν ∧
      threePointCost π = (measureVariance μ + measureVariance ν) / 2 := by
  let m : E := measureMean μ
  let T : E × E → E × E × E := fun q ↦ (q.1, q.2, q.1 + q.2 - m)
  have hT_cont : Continuous T := by unfold T; fun_prop
  have hT_meas : Measurable T := hT_cont.measurable
  let π₀ : Measure (E × E × E) := (μ.prod ν).map T
  have : IsProbabilityMeasure π₀ :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have hfst_lp : MemLp (Prod.fst : E × E → E) 2 (μ.prod ν) := by
    refine (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp ?_
    change MemLp id 2 (μ.prod ν).fst; rw [Measure.fst_prod]; exact hμ
  have hsnd_lp : MemLp (Prod.snd : E × E → E) 2 (μ.prod ν) := by
    refine (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp ?_
    change MemLp id 2 (μ.prod ν).snd; rw [Measure.snd_prod]; exact hν
  have hπ₀_lp : MemLp (id : E × E × E → E × E × E) 2 π₀ := by
    refine (memLp_map_measure_iff continuous_id.aestronglyMeasurable hT_meas.aemeasurable).mpr ?_
    rw [Function.id_comp]
    refine ((hfst_lp.norm.add hsnd_lp.norm).add
      ((hfst_lp.add hsnd_lp).sub (memLp_const m)).norm).mono' hT_cont.aestronglyMeasurable
      (ae_of_all (μ.prod ν) fun q ↦ ?_)
    have hnn : 0 ≤ ‖q.1‖ + ‖q.2‖ + ‖q.1 + q.2 - m‖ := by positivity
    simpa only [Pi.add_apply, Pi.sub_apply, Real.norm_of_nonneg hnn] using
      norm_triple_le_sum q.1 q.2 (q.1 + q.2 - m)
  have hπ₀_fst : π₀.map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hT_meas]; exact Measure.fst_prod
  have hπ₀_snd : π₀.map (fun p : E × E × E ↦ p.2.1) = ν := by
    rw [Measure.map_map (g := fun p : E × E × E ↦ p.2.1)
      (measurable_fst.comp measurable_snd) hT_meas]
    exact Measure.snd_prod
  have hμ_int : Integrable (id : E → E) μ := hμ.integrable one_le_two
  have hν_int : Integrable (id : E → E) ν := hν.integrable one_le_two
  have h_eq1 : ∀ Φ : E → E, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π₀ = 0 := fun Φ hΦ_cd hΦ_cs ↦ by
    have hcont : Continuous fun p : E × E × E ↦ ⟪p.2.2 - p.1, Φ p.1⟫ :=
      (continuous_snd.comp continuous_snd |>.sub continuous_fst).inner
        (hΦ_cd.continuous.comp continuous_fst)
    rw [integral_map hT_meas.aemeasurable hcont.aestronglyMeasurable]
    have hsimp : (fun q : E × E ↦ ⟪(T q).2.2 - (T q).1, Φ (T q).1⟫) =
        fun q ↦ ⟪q.2 - m, Φ q.1⟫ := by ext q; simp only [T]; congr 1; abel
    obtain ⟨M, hM⟩ := hΦ_cs.exists_bound_of_continuous hΦ_cd.continuous
    have hint_prod : Integrable (fun q : E × E ↦ ⟪q.2 - m, Φ q.1⟫) (μ.prod ν) :=
      integrable_inner_bounded ((hsnd_lp.sub (memLp_const m)).integrable one_le_two)
        (hΦ_cd.continuous.comp continuous_fst).aestronglyMeasurable fun q ↦ hM q.1
    rw [hsimp, integral_prod _ hint_prod]
    exact integral_eq_zero_of_ae (ae_of_all μ fun x ↦
      integral_inner_sub_const_eq_zero hν_int (measureMean_def ν ▸ hmean.symm) (Φ x))
  have h_eq2 : ∀ Ψ : E → E, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      ∫ p : E × E × E, ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ ∂π₀ = 0 := fun Ψ hΨ_cd hΨ_cs ↦ by
    have hcont : Continuous fun p : E × E × E ↦ ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ :=
      (continuous_snd.comp continuous_snd |>.sub (continuous_fst.comp continuous_snd)).inner
        (hΨ_cd.continuous.comp (continuous_fst.comp continuous_snd))
    rw [integral_map hT_meas.aemeasurable hcont.aestronglyMeasurable]
    have hsimp : (fun q : E × E ↦ ⟪(T q).2.2 - (T q).2.1, Ψ (T q).2.1⟫) =
        fun q ↦ ⟪q.1 - m, Ψ q.2⟫ := by ext q; simp only [T]; congr 1; abel
    obtain ⟨M, hM⟩ := hΨ_cs.exists_bound_of_continuous hΨ_cd.continuous
    have hint_prod : Integrable (fun q : E × E ↦ ⟪q.1 - m, Ψ q.2⟫) (μ.prod ν) :=
      integrable_inner_bounded ((hfst_lp.sub (memLp_const m)).integrable one_le_two)
        (hΨ_cd.continuous.comp continuous_snd).aestronglyMeasurable fun q ↦ hM q.2
    rw [hsimp, integral_prod_symm _ hint_prod]
    exact integral_eq_zero_of_ae (ae_of_all ν fun y ↦
      integral_inner_sub_const_eq_zero hμ_int (measureMean_def μ).symm (Ψ y))
  refine ⟨π₀, ⟨inferInstance, hπ₀_lp, hπ₀_fst, hπ₀_snd, h_eq1, h_eq2⟩, ?_⟩
  have hcost_cont : Continuous fun p : E × E × E ↦
      (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2 := by fun_prop
  have hsimp_cost : (fun q : E × E ↦
      (‖(T q).2.2 - (T q).1‖ ^ 2 + ‖(T q).2.2 - (T q).2.1‖ ^ 2) / 2) =
      fun q ↦ (‖q.2 - m‖ ^ 2 + ‖q.1 - m‖ ^ 2) / 2 := by
    ext q; simp only [T]
    rw [show q.1 + q.2 - m - q.1 = q.2 - m by abel, show q.1 + q.2 - m - q.2 = q.1 - m by abel]
  have h1_int : Integrable (fun q : E × E ↦ ‖q.1 - m‖ ^ 2) (μ.prod ν) :=
    (hfst_lp.sub (memLp_const m)).integrable_norm_pow two_ne_zero
  have h2_int : Integrable (fun q : E × E ↦ ‖q.2 - m‖ ^ 2) (μ.prod ν) :=
    (hsnd_lp.sub (memLp_const m)).integrable_norm_pow two_ne_zero
  rw [threePointCost_def, integral_map hT_meas.aemeasurable hcost_cont.aestronglyMeasurable,
    hsimp_cost, integral_div, integral_add h2_int h1_int,
    integral_prod_symm _ h1_int, integral_prod _ h2_int]
  simp only [integral_const, probReal_univ, one_smul, measureVariance_def, m, hmean]
  ring

private lemma continuousOn_integral_inner_sub_proj
    {S' : Set (ProbabilityMeasure (E × E × E))} {Mz : ℝ}
    (proj : E × E × E → E) (hproj_cont : Continuous proj)
    (hS'_bd : ∀ π ∈ S', MemLp proj 2 π.toMeasure ∧
      MemLp (fun p : E × E × E ↦ p.2.2) 2 π.toMeasure ∧
      ∫ p : E × E × E, ‖p.2.2‖ ^ 2 ∂π.toMeasure ≤ Mz)
    {Φ : E → E} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    ContinuousOn (fun π : ProbabilityMeasure (E × E × E) ↦
      ∫ p : E × E × E, ⟪p.2.2 - proj p, Φ (proj p)⟫ ∂π.toMeasure) S' := by
  obtain ⟨MΦ, hMΦ⟩ := hΦ_cs.exists_bound_of_continuous hΦ_cd.continuous
  let MΦ' : ℝ := max MΦ 0
  have hMΦ'_nn : 0 ≤ MΦ' := le_max_right _ _
  obtain ⟨RΦ, hRΦ⟩ := hΦ_cs.isBounded.subset_closedBall (0 : E)
  let RΦ' : ℝ := max RΦ 0
  let G : ℕ → (E × E × E) →ᵇ ℝ := fun n ↦
    let r : ℝ := (n : ℝ) + 1
    have hr : 0 < r := by positivity
    { toFun := fun p ↦ ⟪radialRetract r p.2.2 - proj p, Φ (proj p)⟫
      continuous_toFun := ((continuous_radialRetract hr).comp
        (continuous_snd.comp continuous_snd) |>.sub hproj_cont).inner
        (hΦ_cd.continuous.comp hproj_cont)
      map_bounded' := by
        have hbd : ∀ p : E × E × E,
            |⟪radialRetract r p.2.2 - proj p, Φ (proj p)⟫| ≤ (r + RΦ') * MΦ' :=
          fun p ↦ by
            by_cases h0 : Φ (proj p) = 0
            · simp only [h0, inner_zero_right, abs_zero]
              exact mul_nonneg (by positivity) hMΦ'_nn
            · have hp1 := hRΦ (subset_tsupport Φ (Function.mem_support.mpr h0))
              rw [Metric.mem_closedBall, dist_zero_right] at hp1
              refine (abs_real_inner_le_norm _ _).trans (mul_le_mul
                ((norm_sub_le _ _).trans (add_le_add (norm_radialRetract_le hr p.2.2)
                  (hp1.trans (le_max_left _ _))))
                ((hMΦ (proj p)).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
        exact ⟨2 * ((r + RΦ') * MΦ'), fun p q ↦
          Real.dist_eq _ _ ▸ (abs_sub _ _).trans (by linarith [hbd p, hbd q])⟩ }
  intro π₀ hπ₀S'
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * MΦ' * (Mz + 1) / ε)
  let r : ℝ := (n : ℝ) + 1
  have hr : 0 < r := by positivity
  have herr : ∀ π ∈ S',
      |∫ p : E × E × E, ⟪p.2.2 - proj p, Φ (proj p)⟫ ∂π.toMeasure -
        ∫ p : E × E × E, G n p ∂π.toMeasure| ≤ ε / 3 := fun π hπS' ↦ by
    have := π.prop
    obtain ⟨hπ_proj, hπ_snd_snd, hz_le⟩ := hS'_bd π hπS'
    have hMz_nn : 0 ≤ Mz := (integral_nonneg fun _ ↦ sq_nonneg _).trans hz_le
    have h_int1 :
        Integrable (fun p : E × E × E ↦ ⟪p.2.2 - proj p, Φ (proj p)⟫) π.toMeasure :=
      integrable_inner_bounded ((hπ_snd_snd.sub hπ_proj).integrable one_le_two)
        (hΦ_cd.continuous.comp hproj_cont).aestronglyMeasurable fun p ↦ hMΦ (proj p)
    have h_int2 := (G n).integrable π.toMeasure
    have hz_sq_int := hπ_snd_snd.integrable_norm_pow two_ne_zero
    rw [← integral_sub h_int1 h_int2, ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hpt : ∀ p : E × E × E, ‖⟪p.2.2 - proj p, Φ (proj p)⟫ - G n p‖ ≤
        (MΦ' / r) * ‖p.2.2‖ ^ 2 := fun p ↦ by
      have hdiff : ⟪p.2.2 - proj p, Φ (proj p)⟫ - G n p =
          ⟪p.2.2 - radialRetract r p.2.2, Φ (proj p)⟫ := by
        change ⟪p.2.2 - proj p, Φ (proj p)⟫ -
          ⟪radialRetract r p.2.2 - proj p, Φ (proj p)⟫ = _
        rw [← inner_sub_left, sub_sub_sub_cancel_right]
      rw [Real.norm_eq_abs, hdiff]
      calc |⟪p.2.2 - radialRetract r p.2.2, Φ (proj p)⟫|
          ≤ ‖p.2.2 - radialRetract r p.2.2‖ * ‖Φ (proj p)‖ := abs_real_inner_le_norm _ _
        _ ≤ (if r < ‖p.2.2‖ then ‖p.2.2‖ else 0) * MΦ' := mul_le_mul
            (norm_sub_radialRetract_le hr p.2.2) ((hMΦ (proj p)).trans (le_max_left _ _))
            (norm_nonneg _) (by split_ifs <;> positivity)
        _ ≤ (MΦ' / r) * ‖p.2.2‖ ^ 2 := by
            split_ifs with hgt
            · have : ‖p.2.2‖ ≤ ‖p.2.2‖ ^ 2 / r := by
                rw [le_div_iff₀ hr]; nlinarith [norm_nonneg p.2.2]
              calc ‖p.2.2‖ * MΦ' ≤ (‖p.2.2‖ ^ 2 / r) * MΦ' :=
                    mul_le_mul_of_nonneg_right this hMΦ'_nn
                _ = (MΦ' / r) * ‖p.2.2‖ ^ 2 := by ring
            · simp only [zero_mul]; positivity
    refine (integral_mono (h_int1.sub h_int2).norm (hz_sq_int.const_mul (MΦ' / r)) hpt).trans ?_
    rw [integral_const_mul]
    calc (MΦ' / r) * ∫ p : E × E × E, ‖p.2.2‖ ^ 2 ∂π.toMeasure
        ≤ (MΦ' / r) * Mz := mul_le_mul_of_nonneg_left hz_le (by positivity)
      _ ≤ ε / 3 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hr]
          have hlt := (div_lt_iff₀ hε).mp (hn.trans (lt_add_one (n : ℝ)))
          nlinarith [hMΦ'_nn, hMz_nn, hε]
  have hG_tend : Tendsto (fun π : ProbabilityMeasure (E × E × E) ↦
      ∫ p : E × E × E, G n p ∂π.toMeasure) (𝓝[S'] π₀)
      (𝓝 (∫ p : E × E × E, G n p ∂π₀.toMeasure)) :=
    (ProbabilityMeasure.continuous_integral (G n)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp hG_tend (ε / 3) (by positivity), self_mem_nhdsWithin]
    with π hπ_near hπS'
  rw [Real.dist_eq] at hπ_near ⊢
  have htri : |∫ p, ⟪p.2.2 - proj p, Φ (proj p)⟫ ∂π.toMeasure -
      ∫ p, ⟪p.2.2 - proj p, Φ (proj p)⟫ ∂π₀.toMeasure| ≤
      |∫ p, ⟪p.2.2 - proj p, Φ (proj p)⟫ ∂π.toMeasure - ∫ p, G n p ∂π.toMeasure| +
      |∫ p, G n p ∂π.toMeasure - ∫ p, G n p ∂π₀.toMeasure| +
      |∫ p, G n p ∂π₀.toMeasure -
        ∫ p, ⟪p.2.2 - proj p, Φ (proj p)⟫ ∂π₀.toMeasure| := by
    calc _ = |(∫ p, ⟪p.2.2 - proj p, Φ (proj p)⟫ ∂π.toMeasure -
                  ∫ p, G n p ∂π.toMeasure) +
                (∫ p, G n p ∂π.toMeasure - ∫ p, G n p ∂π₀.toMeasure) +
                (∫ p, G n p ∂π₀.toMeasure -
                  ∫ p, ⟪p.2.2 - proj p, Φ (proj p)⟫ ∂π₀.toMeasure)| := by
            ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (∫ p, G n p ∂π₀.toMeasure)] at htri
  linarith [herr π hπS', herr π₀ hπ₀S']

private lemma isClosed_marginal_preimage {f : E × E × E → E} (hf : Continuous f)
    (η : Measure E) [IsProbabilityMeasure η] :
    IsClosed {π : ProbabilityMeasure (E × E × E) | π.toMeasure.map f = η} := by
  let ηP : ProbabilityMeasure E := ⟨η, inferInstance⟩
  have heq : {π : ProbabilityMeasure (E × E × E) | π.toMeasure.map f = η} =
      (fun π : ProbabilityMeasure (E × E × E) ↦ π.map f) ⁻¹' {ηP} := by
    ext π
    exact ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective h,
      fun h ↦ congrArg ProbabilityMeasure.toMeasure h⟩
  rw [heq]
  exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_map hf)

private lemma isTightMeasureSet_of_secondMoment_bound {S' : Set (ProbabilityMeasure (E × E × E))}
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hS'_bd : ∀ π ∈ S', MemLp (id : E × E × E → E × E × E) 2 π.toMeasure ∧
      ∫ p : E × E × E, ‖p‖ ^ 2 ∂π.toMeasure ≤ M) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' S') := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let R : ℝ := Real.sqrt (M / ε.toReal) + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨Metric.closedBall (0 : E × E × E) R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨π, hπS, rfl⟩
  have hmarkov := mul_meas_ge_le_lintegral (μ := π.toMeasure)
    ((continuous_norm.pow 2).measurable.ennreal_ofReal) (ENNReal.ofReal (R ^ 2))
  have hsub_set : (Metric.closedBall (0 : E × E × E) R)ᶜ ⊆
      {p : E × E × E | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖p‖ ^ 2)} := fun p hp ↦ by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hp
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR_pos.le hp.le 2)
  have hsq : Integrable (fun p : E × E × E ↦ ‖p‖ ^ 2) π.toMeasure :=
    (hS'_bd π hπS).1.integrable_norm_pow two_ne_zero
  have hle_M : ∫⁻ p : E × E × E, ENNReal.ofReal (‖p‖ ^ 2) ∂π.toMeasure ≤
      ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hS'_bd π hπS).2
  have hmul : ENNReal.ofReal (R ^ 2) *
      π.toMeasure (Metric.closedBall (0 : E × E × E) R)ᶜ ≤ ENNReal.ofReal M :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub_set) (by positivity)).trans (hmarkov.trans hle_M)
  have hdiv : π.toMeasure (Metric.closedBall (0 : E × E × E) R)ᶜ ≤
      ENNReal.ofReal M / ENNReal.ofReal (R ^ 2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR_pos)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
  refine hdiv.trans ?_
  rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR_pos), ← ENNReal.ofReal_toReal hε_top,
    ENNReal.ofReal_le_ofReal_iff hε_pos.le, div_le_iff₀ (sq_pos_of_pos hR_pos)]
  have hsqR : M / ε.toReal ≤ R ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg hM_nn hε_pos.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  calc M = ε.toReal * (M / ε.toReal) := by field_simp [hε_pos.ne']
    _ ≤ ε.toReal * R ^ 2 := mul_le_mul_of_nonneg_left hsqR hε_pos.le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma lintegral_ofReal_norm_sq_map_eq {α : Type*} [MeasurableSpace α]
    (π : Measure α) {f : α → E} {η : Measure E} (hf : Measurable f)
    (hmap : π.map f = η) (hη_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) η) :
    ∫⁻ a : α, ENNReal.ofReal (‖f a‖ ^ 2) ∂π =
      ENNReal.ofReal (∫ x : E, ‖x‖ ^ 2 ∂η) := by
  rw [ofReal_integral_eq_lintegral_ofReal hη_sq (ae_of_all η fun _ ↦ sq_nonneg _), ← hmap]
  exact (lintegral_map (f := fun x : E ↦ ENNReal.ofReal (‖x‖ ^ 2))
    ((continuous_norm.pow 2).measurable.ennreal_ofReal) hf).symm

private lemma memLp_and_norm_sq_le_of_cost_le
    {π : ProbabilityMeasure (E × E × E)} {μ ν : Measure E}
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    {C₀ : ℝ} (hC₀_nn : 0 ≤ C₀)
    (hπ_fst : π.toMeasure.map Prod.fst = μ)
    (hπ_snd : π.toMeasure.map (fun p : E × E × E ↦ p.2.1) = ν)
    (hπ_cost : ∫⁻ p : E × E × E,
      ENNReal.ofReal ((‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2) ∂π.toMeasure ≤
        ENNReal.ofReal C₀) :
    MemLp (id : E × E × E → E × E × E) 2 π.toMeasure ∧
      ∫ p : E × E × E, ‖p.2.2‖ ^ 2 ∂π.toMeasure ≤
        4 * C₀ + 2 * ∫ x : E, ‖x‖ ^ 2 ∂μ ∧
      ∫ p : E × E × E, ‖p‖ ^ 2 ∂π.toMeasure ≤
        (∫ x : E, ‖x‖ ^ 2 ∂μ) + (∫ y : E, ‖y‖ ^ 2 ∂ν) +
          (4 * C₀ + 2 * ∫ x : E, ‖x‖ ^ 2 ∂μ) := by
  have := π.prop
  let Mμ : ℝ := ∫ x : E, ‖x‖ ^ 2 ∂μ
  let Mν : ℝ := ∫ y : E, ‖y‖ ^ 2 ∂ν
  let Mz : ℝ := 4 * C₀ + 2 * Mμ
  let M : ℝ := Mμ + Mν + Mz
  have hMμ_nn : 0 ≤ Mμ := integral_nonneg fun _ ↦ sq_nonneg _
  have hMν_nn : 0 ≤ Mν := integral_nonneg fun _ ↦ sq_nonneg _
  have hMz_nn : 0 ≤ Mz := by positivity
  have hM_nn : 0 ≤ M := by positivity
  have hl1 :
      ∫⁻ p : E × E × E, ENNReal.ofReal (‖p.1‖ ^ 2) ∂π.toMeasure = ENNReal.ofReal Mμ :=
    lintegral_ofReal_norm_sq_map_eq π.toMeasure measurable_fst hπ_fst
      (hμ.integrable_norm_pow two_ne_zero)
  have hl2 : ∫⁻ p : E × E × E, ENNReal.ofReal (‖p.2.1‖ ^ 2) ∂π.toMeasure =
      ENNReal.ofReal Mν :=
    lintegral_ofReal_norm_sq_map_eq π.toMeasure (measurable_fst.comp measurable_snd) hπ_snd
      (hν.integrable_norm_pow two_ne_zero)
  let c_enn : E × E × E → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal ((‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2)
  have hc_enn_cont : Continuous c_enn := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hl3 : ∫⁻ p : E × E × E, ENNReal.ofReal (‖p.2.2‖ ^ 2) ∂π.toMeasure ≤
      ENNReal.ofReal Mz := by
    have hpt : ∀ p : E × E × E, ENNReal.ofReal (‖p.2.2‖ ^ 2) ≤
        4 * c_enn p + 2 * ENNReal.ofReal (‖p.1‖ ^ 2) := fun p ↦ by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : ‖p.2.2‖ ≤ ‖p.2.2 - p.1‖ + ‖p.1‖ := norm_le_norm_sub_add _ _
      have hsq : ‖p.2.2‖ ^ 2 ≤ 2 * ‖p.2.2 - p.1‖ ^ 2 + 2 * ‖p.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖p.2.2 - p.1‖ - ‖p.1‖), norm_nonneg p.2.2,
          norm_nonneg (p.2.2 - p.1), norm_nonneg p.1]
      nlinarith [sq_nonneg ‖p.2.2 - p.2.1‖]
    calc ∫⁻ p : E × E × E, ENNReal.ofReal (‖p.2.2‖ ^ 2) ∂π.toMeasure
        ≤ ∫⁻ p : E × E × E,
            (4 * c_enn p + 2 * ENNReal.ofReal (‖p.1‖ ^ 2)) ∂π.toMeasure := lintegral_mono hpt
      _ = 4 * (∫⁻ p, c_enn p ∂π.toMeasure) +
            2 * (∫⁻ p, ENNReal.ofReal (‖p.1‖ ^ 2) ∂π.toMeasure) := by
          rw [lintegral_add_left (hc_enn_cont.measurable.const_mul 4),
            lintegral_const_mul _ hc_enn_cont.measurable]
          congr 1
          exact lintegral_const_mul (μ := π.toMeasure) 2
            ((continuous_norm.pow 2 |>.comp continuous_fst).measurable.ennreal_ofReal)
      _ ≤ 4 * ENNReal.ofReal C₀ + 2 * ENNReal.ofReal Mμ := by gcongr; exact hl1.le
      _ = ENNReal.ofReal Mz := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hl_id : ∫⁻ p : E × E × E, ENNReal.ofReal (‖p‖ ^ 2) ∂π.toMeasure ≤
      ENNReal.ofReal M := by
    have hpt : ∀ p : E × E × E, ENNReal.ofReal (‖p‖ ^ 2) ≤
        (ENNReal.ofReal (‖p.1‖ ^ 2) + ENNReal.ofReal (‖p.2.1‖ ^ 2)) +
          ENNReal.ofReal (‖p.2.2‖ ^ 2) := fun p ↦ by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_triple_sq_le_sum_sq p)
    have hm2 : Measurable fun p : E × E × E ↦ ENNReal.ofReal (‖p.2.1‖ ^ 2) :=
      ((continuous_norm.pow 2).comp (continuous_fst.comp continuous_snd)).measurable.ennreal_ofReal
    have hm3 : Measurable fun p : E × E × E ↦ ENNReal.ofReal (‖p.2.2‖ ^ 2) :=
      ((continuous_norm.pow 2).comp (continuous_snd.comp continuous_snd)).measurable.ennreal_ofReal
    calc ∫⁻ p : E × E × E, ENNReal.ofReal (‖p‖ ^ 2) ∂π.toMeasure
        ≤ ∫⁻ p : E × E × E,
            ((ENNReal.ofReal (‖p.1‖ ^ 2) + ENNReal.ofReal (‖p.2.1‖ ^ 2)) +
              ENNReal.ofReal (‖p.2.2‖ ^ 2)) ∂π.toMeasure := lintegral_mono hpt
      _ = (∫⁻ p, ENNReal.ofReal (‖p.1‖ ^ 2) ∂π.toMeasure) +
            (∫⁻ p, ENNReal.ofReal (‖p.2.1‖ ^ 2) ∂π.toMeasure) +
            (∫⁻ p, ENNReal.ofReal (‖p.2.2‖ ^ 2) ∂π.toMeasure) := by
          rw [lintegral_add_right _ hm3, lintegral_add_right _ hm2]
      _ ≤ ENNReal.ofReal Mμ + ENNReal.ofReal Mν + ENNReal.ofReal Mz := by
          rw [hl1, hl2]; exact add_le_add_right hl3 _
      _ = ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_add hMμ_nn hMν_nn, ← ENNReal.ofReal_add (by positivity) hMz_nn]
  have hsq_int : Integrable (fun p : E × E × E ↦ ‖p‖ ^ 2) π.toMeasure := by
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun p : E × E × E ↦ ‖‖p‖ ^ 2‖ₑ) =
        fun p ↦ ENNReal.ofReal (‖p‖ ^ 2) by
      ext p; simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg ‖p‖)]]
    exact hl_id.trans_lt ENNReal.ofReal_lt_top
  have hid_lp := (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hsq_int
  have hz_sq_int : Integrable (fun p : E × E × E ↦ ‖p.2.2‖ ^ 2) π.toMeasure :=
    (((ContinuousLinearMap.snd ℝ E E).comp
      (ContinuousLinearMap.snd ℝ E (E × E))).comp_memLp' hid_lp).integrable_norm_pow
      two_ne_zero
  exact ⟨hid_lp,
    (ENNReal.ofReal_le_ofReal_iff hMz_nn).mp <| by
      rwa [ofReal_integral_eq_lintegral_ofReal hz_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)],
    (ENNReal.ofReal_le_ofReal_iff hM_nn).mp <| by
      rwa [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]⟩

/-- **Attainment of minimal-cost equilibrium three-plan**: whenever $\mu, \nu \in \mathcal{P}_2(E)$
have equal means, there exists $\bar{\pi} \in \Sigma(\mu, \nu)$ attaining
$\inf_{\pi \in \Sigma(\mu, \nu)} J(\pi)$. -/
theorem exists_isEquilibriumThreePlan_isMin {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ π₀ : Measure (E × E × E), IsEquilibriumThreePlan π₀ μ ν ∧
      ∀ π : Measure (E × E × E), IsEquilibriumThreePlan π μ ν →
        threePointCost π₀ ≤ threePointCost π := by
  obtain ⟨π_init, hπ_init, _⟩ := exists_isEquilibriumThreePlan_of_measureMean_eq hμ hν hmean
  let C₀ : ℝ := threePointCost π_init
  have hC₀_nn : 0 ≤ C₀ := threePointCost_nonneg π_init
  let c : E × E × E → ℝ := fun p ↦ (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2
  let c_enn : E × E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c p)
  have hc_enn_cont : Continuous c_enn := ENNReal.continuous_ofReal.comp (by fun_prop)
  let S' : Set (ProbabilityMeasure (E × E × E)) :=
    {π : ProbabilityMeasure (E × E × E) |
      π.toMeasure.map Prod.fst = μ ∧ π.toMeasure.map (fun p : E × E × E ↦ p.2.1) = ν ∧
        ∫⁻ p : E × E × E, c_enn p ∂π.toMeasure ≤ ENNReal.ofReal C₀}
  have hS'_closed : IsClosed S' := by
    have hS'_eq : S' =
        {π : ProbabilityMeasure (E × E × E) | π.toMeasure.map Prod.fst = μ} ∩
        {π : ProbabilityMeasure (E × E × E) |
          π.toMeasure.map (fun p : E × E × E ↦ p.2.1) = ν} ∩
        {π : ProbabilityMeasure (E × E × E) |
          ∫⁻ p : E × E × E, c_enn p ∂π.toMeasure ≤ ENNReal.ofReal C₀} := by
      ext π; simp [S', and_assoc]
    rw [hS'_eq]
    exact ((isClosed_marginal_preimage continuous_fst μ).inter
      (isClosed_marginal_preimage (continuous_fst.comp continuous_snd) ν)).inter
      (TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure
        hc_enn_cont.lowerSemicontinuous (ENNReal.ofReal C₀))
  let Mz : ℝ := 4 * C₀ + 2 * ∫ x : E, ‖x‖ ^ 2 ∂μ
  let M : ℝ := (∫ x : E, ‖x‖ ^ 2 ∂μ) + (∫ y : E, ‖y‖ ^ 2 ∂ν) + Mz
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ ∫ x : E, ‖x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ y : E, ‖y‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  have hS'_memLp : ∀ π ∈ S', MemLp (id : E × E × E → E × E × E) 2 π.toMeasure ∧
      ∫ p : E × E × E, ‖p.2.2‖ ^ 2 ∂π.toMeasure ≤ Mz ∧
      ∫ p : E × E × E, ‖p‖ ^ 2 ∂π.toMeasure ≤ M :=
    fun _ ⟨hfst, hsnd, hcost⟩ ↦
      memLp_and_norm_sq_le_of_cost_le hμ hν hC₀_nn hfst hsnd hcost
  have hS'_tight : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' S') :=
    isTightMeasureSet_of_secondMoment_bound hM_nn
      fun π hπS ↦ ⟨(hS'_memLp π hπS).1, (hS'_memLp π hπS).2.2⟩
  have hS'_compact : IsCompact S' := by
    simpa only [hS'_closed.closure_eq] using isCompact_closure_of_isTightMeasureSet hS'_tight
  have hcont_eq1 : ∀ Φ : E → E, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ContinuousOn (fun π : ProbabilityMeasure (E × E × E) ↦
        ∫ p : E × E × E, ⟪p.2.2 - p.1, Φ p.1⟫ ∂π.toMeasure) S' :=
    fun Φ hΦ_cd hΦ_cs ↦
    continuousOn_integral_inner_sub_proj Prod.fst continuous_fst (fun π hπS' ↦
      ⟨(ContinuousLinearMap.fst ℝ E (E × E)).comp_memLp' (hS'_memLp π hπS').1,
        ((ContinuousLinearMap.snd ℝ E E).comp
          (ContinuousLinearMap.snd ℝ E (E × E))).comp_memLp' (hS'_memLp π hπS').1,
        (hS'_memLp π hπS').2.1⟩) hΦ_cd hΦ_cs
  have hcont_eq2 : ∀ Ψ : E → E, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      ContinuousOn (fun π : ProbabilityMeasure (E × E × E) ↦
        ∫ p : E × E × E, ⟪p.2.2 - p.2.1, Ψ p.2.1⟫ ∂π.toMeasure) S' :=
    fun Ψ hΨ_cd hΨ_cs ↦
    continuousOn_integral_inner_sub_proj (fun p : E × E × E ↦ p.2.1)
      (continuous_fst.comp continuous_snd) (fun π hπS' ↦
      ⟨((ContinuousLinearMap.fst ℝ E E).comp
          (ContinuousLinearMap.snd ℝ E (E × E))).comp_memLp' (hS'_memLp π hπS').1,
        ((ContinuousLinearMap.snd ℝ E E).comp
          (ContinuousLinearMap.snd ℝ E (E × E))).comp_memLp' (hS'_memLp π hπS').1,
        (hS'_memLp π hπS').2.1⟩) hΨ_cd hΨ_cs
  let S : Set (ProbabilityMeasure (E × E × E)) :=
    S' ∩
      (⋂ Φ : {f : E → E // ContDiff ℝ ∞ f ∧ HasCompactSupport f},
        S' ∩ {π : ProbabilityMeasure (E × E × E) |
          ∫ p : E × E × E, ⟪p.2.2 - p.1, Φ.val p.1⟫ ∂π.toMeasure = 0}) ∩
      (⋂ Ψ : {f : E → E // ContDiff ℝ ∞ f ∧ HasCompactSupport f},
        S' ∩ {π : ProbabilityMeasure (E × E × E) |
          ∫ p : E × E × E, ⟪p.2.2 - p.2.1, Ψ.val p.2.1⟫ ∂π.toMeasure = 0})
  have hS_closed : IsClosed S := by
    refine (hS'_closed.inter (isClosed_iInter ?_)).inter (isClosed_iInter ?_)
    · intro Φ
      exact (hcont_eq1 Φ.val Φ.property.1 Φ.property.2).preimage_isClosed_of_isClosed hS'_closed
        isClosed_singleton
    · intro Ψ
      exact (hcont_eq2 Ψ.val Ψ.property.1 Ψ.property.2).preimage_isClosed_of_isClosed hS'_closed
        isClosed_singleton
  have hS_sub : S ⊆ S' := fun _ hπ ↦ hπ.1.1
  have hS_compact : IsCompact S := hS'_compact.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    let π_initP : ProbabilityMeasure (E × E × E) := ⟨π_init, hπ_init.isProbabilityMeasure⟩
    have hinit_S' : π_initP ∈ S' :=
      ⟨hπ_init.map_fst, hπ_init.map_snd_fst, (lintegral_ofReal_threePointCost hπ_init).le⟩
    refine ⟨π_initP, ⟨hinit_S', ?_⟩, ?_⟩
    · rw [mem_iInter]; intro Φ; exact ⟨hinit_S', hπ_init.2.2.2.2.1 Φ.val Φ.property.1 Φ.property.2⟩
    · rw [mem_iInter]; intro Ψ; exact ⟨hinit_S', hπ_init.2.2.2.2.2 Ψ.val Ψ.property.1 Ψ.property.2⟩
  obtain ⟨π₀, hπ₀S, hπ₀_min⟩ :=
    TauCeti.exists_isMinOn_lintegral hS_ne hS_compact hc_enn_cont.lowerSemicontinuous
  have hπ₀_S' : π₀ ∈ S' := hS_sub hπ₀S
  have hπ₀_eq : IsEquilibriumThreePlan π₀.toMeasure μ ν :=
    ⟨π₀.prop, (hS'_memLp π₀ hπ₀_S').1, hπ₀_S'.1, hπ₀_S'.2.1,
      fun Φ hΦ_cd hΦ_cs ↦ ((mem_iInter.mp hπ₀S.1.2) ⟨Φ, hΦ_cd, hΦ_cs⟩).2,
      fun Ψ hΨ_cd hΨ_cs ↦ ((mem_iInter.mp hπ₀S.2) ⟨Ψ, hΨ_cd, hΨ_cs⟩).2⟩
  have hπ₀_cost_eq := (lintegral_ofReal_threePointCost hπ₀_eq).symm
  refine ⟨π₀.toMeasure, hπ₀_eq, fun π hπ ↦ ?_⟩
  rcases le_or_gt (threePointCost π) C₀ with hle | hgt
  · let πP : ProbabilityMeasure (E × E × E) := ⟨π, hπ.isProbabilityMeasure⟩
    have hcost_eq := lintegral_ofReal_threePointCost hπ
    have hπ_S' : πP ∈ S' :=
      ⟨hπ.map_fst, hπ.map_snd_fst, hcost_eq ▸ ENNReal.ofReal_le_ofReal hle⟩
    have hπ_S : πP ∈ S := by
      refine ⟨⟨hπ_S', ?_⟩, ?_⟩
      · rw [mem_iInter]; intro Φ; exact ⟨hπ_S', hπ.2.2.2.2.1 Φ.val Φ.property.1 Φ.property.2⟩
      · rw [mem_iInter]; intro Ψ; exact ⟨hπ_S', hπ.2.2.2.2.2 Ψ.val Ψ.property.1 Ψ.property.2⟩
    have hmin_enn : ∫⁻ p : E × E × E, c_enn p ∂π₀.toMeasure ≤
        ∫⁻ p : E × E × E, c_enn p ∂π := hπ₀_min hπ_S
    change ∫⁻ p : E × E × E,
        ENNReal.ofReal ((‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2)
          ∂π₀.toMeasure ≤
      ∫⁻ p : E × E × E,
        ENNReal.ofReal ((‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2) ∂π at hmin_enn
    rw [← hπ₀_cost_eq, hcost_eq] at hmin_enn
    exact (ENNReal.ofReal_le_ofReal_iff (threePointCost_nonneg π)).mp hmin_enn
  · exact ((ENNReal.ofReal_le_ofReal_iff hC₀_nn).mp
      (hπ₀_cost_eq.symm ▸ hπ₀_S'.2.2)).trans hgt.le

end VarianceAndDuality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any $a \in E$, the Dirac mass $\delta_{(a, a, a)}$ is an equilibrium three-plan between
$\delta_a$ and $\delta_a$. -/
theorem isEquilibriumThreePlan_dirac (a : E) :
    IsEquilibriumThreePlan (Measure.dirac (a, a, a)) (Measure.dirac a) (Measure.dirac a) := by
  refine ⟨inferInstance, ?_, ?_, ?_, fun Φ _ _ ↦ ?_, fun Ψ _ _ ↦ ?_⟩
  · exact MemLp.of_bound continuous_id.aestronglyMeasurable ‖(a, a, a)‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))
  · exact Measure.map_dirac (a, a, a)
  · exact Measure.map_dirac (a, a, a)
  · rw [integral_dirac]; simp
  · rw [integral_dirac]; simp

/-- Strict non-vacuity witness: on any nontrivial finite-dimensional real inner product space,
there exist distinct probability measures $\mu \neq \nu$ admitting an equilibrium three-plan. -/
theorem exists_ne_isEquilibriumThreePlan [Nontrivial E] :
    ∃ (π : Measure (E × E × E)) (μ ν : Measure E),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsEquilibriumThreePlan π μ ν := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let μ : Measure E := Measure.dirac 0
  let ν : Measure E :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac v + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hmem_dirac : ∀ a : E, MemLp (id : E → E) 2 (Measure.dirac a) := fun a ↦
    MemLp.of_bound measurable_id.aestronglyMeasurable ‖a‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))
  have hν_lp : MemLp (id : E → E) 2 ν :=
    ((hmem_dirac v).smul_measure (by simp)).add_measure ((hmem_dirac (-v)).smul_measure (by simp))
  have hν_mean : measureMean ν = 0 := by
    rw [measureMean_def,
      integral_add_measure ((integrable_dirac (f := fun x : E ↦ x) (by simp)).smul_measure
        (by simp))
        ((integrable_dirac (f := fun x : E ↦ x) (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv, smul_neg]
  obtain ⟨π, hπ, _⟩ := exists_isEquilibriumThreePlan_of_measureMean_eq (hmem_dirac 0) hν_lp
    (by rw [measureMean_dirac, hν_mean])
  have hne : μ ≠ ν := fun heq ↦ by
    have hval := congrArg (fun η : Measure E ↦ η ({0} : Set E)) heq
    simp only [μ, ν, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : E)), smul_eq_mul] at hval
    rw [Set.indicator_of_mem (Set.mem_singleton (0 : E)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hv),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦ hv (neg_eq_zero.mp h))]
      at hval
    simp at hval
  exact ⟨π, μ, ν, inferInstance, hν_prob, hne, hπ⟩

/-- Sharpness / negative witness: distinct Dirac measures admit no equilibrium three-plan. -/
theorem not_isEquilibriumThreePlan_dirac_ne {x y : E} (hxy : x ≠ y)
    (π : Measure (E × E × E)) :
    ¬ IsEquilibriumThreePlan π (Measure.dirac x) (Measure.dirac y) := fun h ↦ by
  have hmean := h.measureMean_eq
  rw [measureMean_dirac, measureMean_dirac] at hmean
  exact hxy hmean

end Witnesses

end MeasureTheory
