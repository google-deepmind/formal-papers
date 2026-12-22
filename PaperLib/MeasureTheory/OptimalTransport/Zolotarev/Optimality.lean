module

public import PaperLib.MeasureTheory.OptimalTransport.Zolotarev.Duality

/-!
# Pointwise Optimality Criteria and Gradient-Pairing Identity for Zolotarev-2

This module develops the pointwise optimality criteria and gradient-pairing identity for the
second-order Zolotarev distance `MeasureTheory.zolotarev2Dist` on finite-dimensional real inner
product spaces $E$:

1. **Midpoint-gradient target and exact three-point gap identity**
   (`MeasureTheory.midpointGradTarget`, `MeasureTheory.continuous_midpointGradTarget`,
   `MeasureTheory.threePoint_sub_taylor_eq`).
2. **Joint primal-dual optimality criteria**
   (`MeasureTheory.isOptimal_threePlan_and_hasOneLipGrad_iff`,
   `MeasureTheory.isOptimal_threePlan_and_hasOneLipGrad_iff'`): a pair $(\pi, u)$ of an equilibrium
   three-plan $\pi \in \Sigma(\mu, \nu)$ and a $1$-Lipschitz-gradient potential
   $u \in \mathcal{U}(E)$ is jointly optimal iff $\pi$ concentrates on the graph of
   `midpointGradTarget u` and $u$ attains the two-point equality $(\mathrm{pr}_{1,2})_\# \pi$-a.e.
3. **Gradient-pairing identity** (`MeasureTheory.zolotarev2Dist_eq_half_integral_inner_gradient`):
   $Z_2(\mu, \nu) = \frac{1}{2}\bigl(\int_E \langle y, \nabla u(y) \rangle\,\mathrm{d}\nu(y) -
   \int_E \langle x, \nabla u(x) \rangle\,\mathrm{d}\mu(x)\bigr)$
   for any optimal $u \in \mathcal{U}(E)$.
4. **Non-vacuity and sharpness witnesses**
   (`MeasureTheory.exists_ne_isOptimal_threePlan_and_hasOneLipGrad`,
   `MeasureTheory.exists_ne_not_isOptimal_threePlan_and_hasOneLipGrad`).

## References

* Bihan Chatterjee, Siva Theja Maguluri, Debankur Mukherjee, *Higher-Order Approximations of
  Sojourn Times in M/G/1 Queues via Stein's Method*, arXiv:2601.12197 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Optimality criteria and gradient-pairing identity -/

section OptimalityCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Optimal midpoint-gradient target
$z_u(x, y) = \frac{x + y}{2} + \frac{\nabla u(y) - \nabla u(x)}{2}$
characterizing jointly optimal equilibrium three-plans. -/
noncomputable def midpointGradTarget (u : E → ℝ) (x y : E) : E :=
  (2 : ℝ)⁻¹ • (x + y) + (2 : ℝ)⁻¹ • (gradient u y - gradient u x)

/-- Definitional unfolding of `MeasureTheory.midpointGradTarget`. -/
lemma midpointGradTarget_def (u : E → ℝ) :
    midpointGradTarget u = fun x y ↦
      (2 : ℝ)⁻¹ • (x + y) + (2 : ℝ)⁻¹ • (gradient u y - gradient u x) := by rfl

/-- Pointwise evaluation of `MeasureTheory.midpointGradTarget`. -/
@[simp, grind =] lemma midpointGradTarget_apply (u : E → ℝ) (x y : E) :
    midpointGradTarget u x y =
      (2 : ℝ)⁻¹ • (x + y) + (2 : ℝ)⁻¹ • (gradient u y - gradient u x) := by rfl

/-- Continuity of `(x, y) ↦ midpointGradTarget u x y` when `u` satisfies `HasOneLipGrad`. -/
lemma continuous_midpointGradTarget [FiniteDimensional ℝ E] {u : E → ℝ} (hu : HasOneLipGrad u) :
    Continuous (fun q : E × E ↦ midpointGradTarget u q.1 q.2) := by
  have hg : Continuous (gradient u) := (hasOneLipGrad_iff.mp hu).2.continuous
  simp_rw [midpointGradTarget_apply]
  fun_prop

/-- **Exact three-point gap identity**: completing the square in $z$ around
`midpointGradTarget u x y` decomposes the three-point inequality deficit into a squared distance
to `midpointGradTarget u x y` plus the two-point deficit. -/
theorem threePoint_sub_taylor_eq (u : E → ℝ) (x y z : E) :
    ((‖z - x‖ ^ 2 + ‖z - y‖ ^ 2) / 2) -
        ((u y + ⟪gradient u y, z - y⟫) - (u x + ⟪gradient u x, z - x⟫)) =
      ‖z - midpointGradTarget u x y‖ ^ 2 +
        ((⟪gradient u x + gradient u y, y - x⟫ / 2 + ‖x - y‖ ^ 2 / 4 -
          ‖gradient u y - gradient u x‖ ^ 2 / 4) - (u y - u x)) := by
  set gy : E := gradient u y
  set gx : E := gradient u x
  set w : E := midpointGradTarget u x y
  have hw_eq : w = (2 : ℝ)⁻¹ • (x + y) + (2 : ℝ)⁻¹ • (gy - gx) := rfl
  have hzw : ⟪z, w⟫ = (⟪z, x⟫ + ⟪z, y⟫ + ⟪z, gy⟫ - ⟪z, gx⟫) / 2 := by
    rw [hw_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_add_right, inner_sub_right]
    ring
  have hw_sq : ‖w‖ ^ 2 = (‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2 +
      2 * (⟪x, gy⟫ - ⟪x, gx⟫ + ⟪y, gy⟫ - ⟪y, gx⟫) +
      ‖gy‖ ^ 2 - 2 * ⟪gx, gy⟫ + ‖gx‖ ^ 2) / 4 := by
    rw [hw_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, mul_pow, norm_add_sq_real, norm_sub_sq_real,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_comm gx gy]
    ring
  rw [norm_sub_sq_real z x, norm_sub_sq_real z y, norm_sub_sq_real z w,
    norm_sub_sq_real x y, norm_sub_sq_real gy gx,
    inner_sub_right gy z y, inner_sub_right gx z x, inner_add_left gx gy,
    inner_sub_right gx y x, inner_sub_right gy y x]
  linarith [hzw, hw_sq, real_inner_comm z gy, real_inner_comm z gx, real_inner_comm y gy,
    real_inner_comm y gx, real_inner_comm x gy, real_inner_comm x gx, real_inner_comm gx gy]

section OptimalityBorel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_gradient_sq_comp {π : Measure (E × E × E)} [IsFiniteMeasure π]
    {f : E × E × E → E} (hf_cont : Continuous f) (hf_lp : MemLp f 2 π) {u : E → ℝ}
    (hu : HasOneLipGrad u) :
    Integrable (fun p : E × E × E ↦ ‖gradient u (f p)‖ ^ 2) π := by
  have hu_lip := (hasOneLipGrad_iff.mp hu).2
  refine ((integrable_const (2 * ‖gradient u 0‖ ^ 2)).add
    ((hf_lp.integrable_norm_pow two_ne_zero).const_mul 2)).mono'
    ((hu_lip.continuous.comp hf_cont).norm.pow 2).aestronglyMeasurable (ae_of_all π fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖gradient u (f p) - gradient u 0‖ ≤ ‖f p‖ := by
    simpa only [sub_zero] using hu.norm_gradient_sub_le (f p) 0
  have h2 : ‖gradient u (f p)‖ ≤ ‖gradient u 0‖ + ‖f p‖ :=
    (norm_le_norm_sub_add _ _).trans (by linarith)
  have hsq : (‖gradient u 0‖ + ‖f p‖) ^ 2 ≤ 2 * ‖gradient u 0‖ ^ 2 + 2 * ‖f p‖ ^ 2 := by
    nlinarith [sq_nonneg (‖gradient u 0‖ - ‖f p‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans hsq

omit [CompleteSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_inner_mul_bound {π : Measure (E × E × E)} {f g : E × E × E → E}
    (hf_sq : Integrable (fun p ↦ ‖f p‖ ^ 2) π) (hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) π)
    (haesm : AEStronglyMeasurable (fun p ↦ ⟪f p, g p⟫) π) :
    Integrable (fun p ↦ ⟪f p, g p⟫) π := by
  refine (hf_sq.add hg_sq).mono' haesm (ae_of_all π fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have hmul : ‖f p‖ * ‖g p‖ ≤ ‖f p‖ ^ 2 + ‖g p‖ ^ 2 := by
    nlinarith [sq_nonneg (‖f p‖ - ‖g p‖), norm_nonneg (f p), norm_nonneg (g p)]
  exact (abs_real_inner_le_norm _ _).trans hmul

private lemma integrable_gradient_inner_sub_and_eq_zero {π : Measure (E × E × E)}
    {μ ν : Measure E} (hπ : IsEquilibriumThreePlan π μ ν) {u : E → ℝ} (hu : HasOneLipGrad u) :
    Integrable (fun p : E × E × E ↦ ⟪gradient u p.1, p.2.2 - p.1⟫) π ∧
      Integrable (fun p : E × E × E ↦ ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) π ∧
      ∫ p : E × E × E, ⟪gradient u p.1, p.2.2 - p.1⟫ ∂π = 0 ∧
      ∫ p : E × E × E, ⟪gradient u p.2.1, p.2.2 - p.2.1⟫ ∂π = 0 := by
  have := hπ.isProbabilityMeasure
  have hu_lip := (hasOneLipGrad_iff.mp hu).2
  have hgrad_bd : ∃ C : ℝ, ∀ x : E, ‖gradient u x‖ ≤ C * (1 + ‖x‖) :=
    ⟨max ‖gradient u 0‖ 1, fun x ↦ by
      have h1 : ‖gradient u x - gradient u 0‖ ≤ ‖x‖ := by
        simpa only [sub_zero] using hu.norm_gradient_sub_le x 0
      have h2 : ‖gradient u x‖ ≤ ‖gradient u 0‖ + ‖x‖ :=
        (norm_le_norm_sub_add _ _).trans (by linarith)
      nlinarith [le_max_left ‖gradient u 0‖ 1, le_max_right ‖gradient u 0‖ 1, norm_nonneg x]⟩
  have h1 := hπ.integral_inner_sub_eq_zero_of_linearGrowth hu_lip.continuous.measurable hgrad_bd
  have h2 := hπ.integral_inner_sub_snd_eq_zero_of_linearGrowth
    hu_lip.continuous.measurable hgrad_bd
  refine ⟨integrable_inner_mul_bound (integrable_gradient_sq_comp continuous_fst hπ.memLp_fst hu)
      ((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero)
      ((hu_lip.continuous.comp continuous_fst).inner
        ((continuous_snd.comp continuous_snd).sub continuous_fst)).aestronglyMeasurable,
    integrable_inner_mul_bound
      (integrable_gradient_sq_comp (by fun_prop) hπ.memLp_snd_fst hu)
      ((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero)
      ((hu_lip.continuous.comp (continuous_fst.comp continuous_snd)).inner
        ((continuous_snd.comp continuous_snd).sub
          (continuous_fst.comp continuous_snd))).aestronglyMeasurable,
    by simpa only [real_inner_comm] using h1, by simpa only [real_inner_comm] using h2⟩

omit [CompleteSpace E] in
private lemma integrable_u_comp_marginals {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) {u : E → ℝ} (hu : HasOneLipGrad u) :
    Integrable (fun p : E × E × E ↦ u p.1) π ∧
      Integrable (fun p : E × E × E ↦ u p.2.1) π ∧
      ∫ p : E × E × E, u p.1 ∂π = ∫ x : E, u x ∂μ ∧
      ∫ p : E × E × E, u p.2.1 ∂π = ∫ y : E, u y ∂ν := by
  have := hπ.isProbabilityMeasure_left
  have := hπ.isProbabilityMeasure_right
  have hu_cont : Continuous u := (hasOneLipGrad_iff.mp hu).1.continuous
  refine ⟨(integrable_map_measure hu_cont.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hπ.map_fst ▸ hu.integrable hπ.memLp_left),
    (integrable_map_measure hu_cont.aestronglyMeasurable
      (by fun_prop : Measurable fun p : E × E × E ↦ p.2.1).aemeasurable).mp
      (hπ.map_snd_fst ▸ hu.integrable hπ.memLp_right), ?_, ?_⟩
  · rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hu_cont.aestronglyMeasurable]
  · rw [← hπ.map_snd_fst,
      integral_map (by fun_prop : Measurable fun p : E × E × E ↦ p.2.1).aemeasurable
        hu_cont.aestronglyMeasurable]

private lemma memLp_midpointGradTarget {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) {u : E → ℝ} (hu : HasOneLipGrad u) :
    MemLp (fun p : E × E × E ↦ midpointGradTarget u p.1 p.2.1) 2 π := by
  have := hπ.isProbabilityMeasure
  have hsq1 := hπ.memLp_fst.integrable_norm_pow two_ne_zero
  have hsq2 := hπ.memLp_snd_fst.integrable_norm_pow two_ne_zero
  have hg1 := integrable_gradient_sq_comp continuous_fst hπ.memLp_fst hu
  have hg2 := integrable_gradient_sq_comp (by fun_prop : Continuous fun p : E × E × E ↦ p.2.1)
    hπ.memLp_snd_fst hu
  have hcont : Continuous (fun p : E × E × E ↦ midpointGradTarget u p.1 p.2.1) :=
    (continuous_midpointGradTarget hu).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  refine (((hsq1.add hsq2).add (hg2.add hg1)).const_mul 4).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all π fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm : ‖midpointGradTarget u p.1 p.2.1‖ ≤
      (‖p.1‖ + ‖p.2.1‖ + ‖gradient u p.2.1‖ + ‖gradient u p.1‖) / 2 := by
    rw [midpointGradTarget_apply]
    have h1 : ‖(2 : ℝ)⁻¹ • (p.1 + p.2.1)‖ ≤ (‖p.1‖ + ‖p.2.1‖) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [norm_add_le p.1 p.2.1]
    have h2 : ‖(2 : ℝ)⁻¹ • (gradient u p.2.1 - gradient u p.1)‖ ≤
        (‖gradient u p.2.1‖ + ‖gradient u p.1‖) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [norm_sub_le (gradient u p.2.1) (gradient u p.1)]
    linarith [norm_add_le ((2 : ℝ)⁻¹ • (p.1 + p.2.1))
      ((2 : ℝ)⁻¹ • (gradient u p.2.1 - gradient u p.1))]
  have hsq_sum : ((‖p.1‖ + ‖p.2.1‖ + ‖gradient u p.2.1‖ + ‖gradient u p.1‖) / 2) ^ 2 ≤
      4 * (‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 + (‖gradient u p.2.1‖ ^ 2 + ‖gradient u p.1‖ ^ 2)) := by
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2.1‖), sq_nonneg (‖gradient u p.2.1‖ - ‖gradient u p.1‖),
      sq_nonneg ((‖p.1‖ + ‖p.2.1‖) - (‖gradient u p.2.1‖ + ‖gradient u p.1‖))]
  dsimp only [Pi.add_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq_sum

private lemma ae_eq_midpointGradTarget_iff {π : Measure (E × E × E)} [IsProbabilityMeasure π]
    {u : E → ℝ} (hu : HasOneLipGrad u) :
    (∀ᵐ p ∂π, p.2.2 = midpointGradTarget u p.1 p.2.1) ↔
      π = (π.map fun p : E × E × E ↦ (p.1, p.2.1)).map
        (fun q : E × E ↦ (q.1, q.2, midpointGradTarget u q.1 q.2)) := by
  let S : E × E → E × E × E := fun q ↦ (q.1, q.2, midpointGradTarget u q.1 q.2)
  have hS_cont : Continuous S :=
    continuous_fst.prodMk (continuous_snd.prodMk (continuous_midpointGradTarget hu))
  have hproj12_meas : Measurable (fun p : E × E × E ↦ (p.1, p.2.1)) := by fun_prop
  constructor
  · intro hae
    have hae_eq : (id : E × E × E → E × E × E) =ᵐ[π] fun p ↦ S (p.1, p.2.1) :=
      hae.mono fun p hp ↦ by ext <;> simp [S, hp]
    rw [Measure.map_map hS_cont.measurable hproj12_meas]
    exact (Measure.map_id (μ := π)).symm.trans (Measure.map_congr hae_eq)
  · intro hpi
    let A : Set (E × E × E) := {p : E × E × E | p.2.2 = midpointGradTarget u p.1 p.2.1}
    have hA_closed : IsClosed A :=
      isClosed_eq (continuous_snd.comp continuous_snd)
        ((continuous_midpointGradTarget hu).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hπ_A : π A = 1 := by
      conv_lhs => rw [hpi]
      rw [Measure.map_apply hS_cont.measurable hA_closed.measurableSet,
        show S ⁻¹' A = Set.univ by ext q; simp [A, S],
        Measure.map_apply hproj12_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have hπ_compl : π Aᶜ = 0 := by
      rw [measure_compl hA_closed.measurableSet (measure_ne_top π _), hπ_A, measure_univ, tsub_self]
    exact ae_iff.mpr hπ_compl

private noncomputable def twoPointGap (u : E → ℝ) (q : E × E) : ℝ :=
  (⟪gradient u q.1 + gradient u q.2, q.2 - q.1⟫ / 2 + ‖q.1 - q.2‖ ^ 2 / 4 -
    ‖gradient u q.2 - gradient u q.1‖ ^ 2 / 4) - (u q.2 - u q.1)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma twoPointGap_nonneg {u : E → ℝ} (hu : HasOneLipGrad u) (q : E × E) :
    0 ≤ twoPointGap u q := by
  have hu_diff : Differentiable ℝ u := (hasOneLipGrad_iff.mp hu).1.differentiable one_ne_zero
  have hid := threePoint_sub_taylor_eq u q.1 q.2 (midpointGradTarget u q.1 q.2)
  have h3 : 0 ≤ ((‖midpointGradTarget u q.1 q.2 - q.1‖ ^ 2 +
      ‖midpointGradTarget u q.1 q.2 - q.2‖ ^ 2) / 2) -
      ((u q.2 + ⟪gradient u q.2, midpointGradTarget u q.1 q.2 - q.2⟫) -
        (u q.1 + ⟪gradient u q.1, midpointGradTarget u q.1 q.2 - q.1⟫)) :=
    sub_nonneg.mpr ((hasOneLipGrad_iff_threePoint hu_diff).mp hu q.1 q.2
      (midpointGradTarget u q.1 q.2))
  have h0 : ‖midpointGradTarget u q.1 q.2 - midpointGradTarget u q.1 q.2‖ ^ 2 = 0 := by simp
  dsimp only [twoPointGap]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_twoPointGap {u : E → ℝ} (hu : HasOneLipGrad u) :
    Continuous (twoPointGap u) := by
  have hg : Continuous (gradient u) := (hasOneLipGrad_iff.mp hu).2.continuous
  have hu_cont : Continuous u := (hasOneLipGrad_iff.mp hu).1.continuous
  unfold twoPointGap; fun_prop

/-- **Pointwise optimality criteria** for a pair $(\pi, u)$ of an equilibrium three-plan
$\pi \in \Sigma(\mu, \nu)$ and a $1$-Lipschitz-gradient potential $u \in \mathcal{U}(E)$:
both solve the primal and dual Zolotarev-2 problems iff $\pi$ concentrates on the graph of
`midpointGradTarget u` and $u$ attains the two-point equality $(\mathrm{pr}_{1,2})_\# \pi$-a.e. -/
theorem isOptimal_threePlan_and_hasOneLipGrad_iff {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) {u : E → ℝ} (hu : HasOneLipGrad u) :
    (threePointCost π = zolotarev2Dist μ ν ∧
        (∫ x : E, u x ∂ν) - (∫ x : E, u x ∂μ) = zolotarev2Dist μ ν) ↔
      (π = (π.map fun p : E × E × E ↦ (p.1, p.2.1)).map
          (fun q : E × E ↦ (q.1, q.2, midpointGradTarget u q.1 q.2))) ∧
        (∀ᵐ q ∂(π.map fun p : E × E × E ↦ (p.1, p.2.1)),
          u q.2 - u q.1 = ⟪gradient u q.1 + gradient u q.2, q.2 - q.1⟫ / 2 +
            ‖q.1 - q.2‖ ^ 2 / 4 - ‖gradient u q.2 - gradient u q.1‖ ^ 2 / 4) := by
  have := hπ.isProbabilityMeasure
  obtain ⟨hinn1_int, hinn2_int, hinn1_zero, hinn2_zero⟩ :=
    integrable_gradient_inner_sub_and_eq_zero hπ hu
  obtain ⟨hu1_int, hu2_int, hu1_eq, hu2_eq⟩ := integrable_u_comp_marginals hπ hu
  have hcost_int : Integrable (fun p : E × E × E ↦
      (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2) π :=
    (((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero).add
      ((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero)).div_const 2
  have h_u2 : Integrable (fun p : E × E × E ↦
      u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) π := hu2_int.add hinn2_int
  have h_u1 : Integrable (fun p : E × E × E ↦
      u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫) π := hu1_int.add hinn1_int
  have htaylor_int : Integrable (fun p : E × E × E ↦
      (u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
        (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫)) π := h_u2.sub h_u1
  have hgap1_int : Integrable (fun p : E × E × E ↦
      ‖p.2.2 - midpointGradTarget u p.1 p.2.1‖ ^ 2) π :=
    (hπ.memLp_snd_snd.sub (memLp_midpointGradTarget hπ hu)).integrable_norm_pow two_ne_zero
  have hgap2_int : Integrable (fun p : E × E × E ↦ twoPointGap u (p.1, p.2.1)) π := by
    have heq : (fun p : E × E × E ↦ twoPointGap u (p.1, p.2.1)) =
        fun p ↦ ((‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2 -
          ((u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
            (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫))) -
          ‖p.2.2 - midpointGradTarget u p.1 p.2.1‖ ^ 2 := by
      ext p; dsimp only [twoPointGap]; linarith [threePoint_sub_taylor_eq u p.1 p.2.1 p.2.2]
    rw [heq]; exact (hcost_int.sub htaylor_int).sub hgap1_int
  have hgap1_nn : ∀ p : E × E × E, 0 ≤ ‖p.2.2 - midpointGradTarget u p.1 p.2.1‖ ^ 2 :=
    fun _ ↦ sq_nonneg _
  have hgap2_nn : ∀ p : E × E × E, 0 ≤ twoPointGap u (p.1, p.2.1) :=
    fun p ↦ twoPointGap_nonneg hu (p.1, p.2.1)
  have hdiff_eq : threePointCost π - ((∫ x : E, u x ∂ν) - (∫ x : E, u x ∂μ)) =
      (∫ p : E × E × E, ‖p.2.2 - midpointGradTarget u p.1 p.2.1‖ ^ 2 ∂π) +
        ∫ p : E × E × E, twoPointGap u (p.1, p.2.1) ∂π := by
    have htaylor_eq : ∫ p : E × E × E,
        ((u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
          (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫)) ∂π =
        (∫ x : E, u x ∂ν) - (∫ x : E, u x ∂μ) := by
      rw [integral_sub h_u2 h_u1, integral_add hu2_int hinn2_int,
        integral_add hu1_int hinn1_int, hinn1_zero, hinn2_zero, add_zero, add_zero, hu1_eq, hu2_eq]
    rw [threePointCost_def, ← htaylor_eq, ← integral_sub hcost_int htaylor_int,
      ← integral_add hgap1_int hgap2_int]
    exact integral_congr_ae (ae_of_all π fun p ↦ threePoint_sub_taylor_eq u p.1 p.2.1 p.2.2)
  have hgap1_ae_iff : (∀ᵐ p ∂π, ‖p.2.2 - midpointGradTarget u p.1 p.2.1‖ ^ 2 = 0) ↔
      (∀ᵐ p ∂π, p.2.2 = midpointGradTarget u p.1 p.2.1) :=
    ⟨fun h ↦ h.mono fun _ hp ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp)),
      fun h ↦ h.mono fun p hp ↦ by simp only [hp, sub_self, norm_zero, sq_eq_zero_iff]⟩
  have hproj12_meas : Measurable (fun p : E × E × E ↦ (p.1, p.2.1)) := by fun_prop
  have hae_two_iff : (∀ᵐ p ∂π, twoPointGap u (p.1, p.2.1) = 0) ↔
      ∀ᵐ q ∂(π.map fun p : E × E × E ↦ (p.1, p.2.1)),
        u q.2 - u q.1 = ⟪gradient u q.1 + gradient u q.2, q.2 - q.1⟫ / 2 +
          ‖q.1 - q.2‖ ^ 2 / 4 - ‖gradient u q.2 - gradient u q.1‖ ^ 2 / 4 := by
    have hiff := ae_map_iff (μ := π) (p := fun q : E × E ↦ twoPointGap u q = 0)
      hproj12_meas.aemeasurable
      (measurableSet_eq_fun (continuous_twoPointGap hu).measurable measurable_const)
    simpa only [twoPointGap, sub_eq_zero, eq_comm (a := u _ - u _)] using hiff.symm
  rw [← (ae_eq_midpointGradTarget_iff hu), ← hgap1_ae_iff, ← hae_two_iff]
  constructor
  · rintro ⟨hc, hd⟩
    have hi1 : 0 ≤ ∫ p : E × E × E, ‖p.2.2 - midpointGradTarget u p.1 p.2.1‖ ^ 2 ∂π :=
      integral_nonneg hgap1_nn
    have hi2 : 0 ≤ ∫ p : E × E × E, twoPointGap u (p.1, p.2.1) ∂π := integral_nonneg hgap2_nn
    exact ⟨(integral_eq_zero_iff_of_nonneg hgap1_nn hgap1_int).mp (by linarith),
      (integral_eq_zero_iff_of_nonneg hgap2_nn hgap2_int).mp (by linarith)⟩
  · rintro ⟨hae1, hae2⟩
    have h01 := integral_eq_zero_of_ae hae1
    have h02 := integral_eq_zero_of_ae hae2
    have hcd : threePointCost π = (∫ x : E, u x ∂ν) - (∫ x : E, u x ∂μ) := by linarith
    have hfin : zolotarev2EDist μ ν ≠ ⊤ :=
      ((zolotarev2EDist_le_ofReal_threePointCost hπ).trans_lt ENNReal.ofReal_lt_top).ne
    have hle1 := integral_sub_le_zolotarev2Dist hu hfin
    have hle2 := zolotarev2Dist_le_threePointCost hπ
    exact ⟨by linarith, by linarith⟩

/-- Existential coupling formulation of `MeasureTheory.isOptimal_threePlan_and_hasOneLipGrad_iff`:
joint optimality of $(\pi, u)$ holds iff there exists a coupling $\gamma \in \Gamma(\mu, \nu)$
disintegrating $\pi$ along $z_u(x, y)$ and attaining the two-point equality $\gamma$-a.e. -/
theorem isOptimal_threePlan_and_hasOneLipGrad_iff' {π : Measure (E × E × E)} {μ ν : Measure E}
    (hπ : IsEquilibriumThreePlan π μ ν) {u : E → ℝ} (hu : HasOneLipGrad u) :
    (threePointCost π = zolotarev2Dist μ ν ∧
        (∫ x : E, u x ∂ν) - (∫ x : E, u x ∂μ) = zolotarev2Dist μ ν) ↔
      ∃ γ : Measure (E × E), TauCeti.IsCoupling γ μ ν ∧
        (π = γ.map fun q : E × E ↦ (q.1, q.2, midpointGradTarget u q.1 q.2)) ∧
        (∀ᵐ q ∂γ, u q.2 - u q.1 = ⟪gradient u q.1 + gradient u q.2, q.2 - q.1⟫ / 2 +
          ‖q.1 - q.2‖ ^ 2 / 4 - ‖gradient u q.2 - gradient u q.1‖ ^ 2 / 4) := by
  rw [isOptimal_threePlan_and_hasOneLipGrad_iff hπ hu]
  have hproj12_meas : Measurable (fun p : E × E × E ↦ (p.1, p.2.1)) := by fun_prop
  constructor
  · rintro ⟨hpi, hae⟩
    refine ⟨π.map fun p : E × E × E ↦ (p.1, p.2.1), ?_, hpi, hae⟩
    exact ⟨by rw [Measure.fst, Measure.map_map measurable_fst hproj12_meas]; exact hπ.map_fst,
      by rw [Measure.snd, Measure.map_map measurable_snd hproj12_meas]; exact hπ.map_snd_fst⟩
  · rintro ⟨γ, _, hpi, hae⟩
    have hγ_eq : π.map (fun p : E × E × E ↦ (p.1, p.2.1)) = γ := by
      conv_lhs => rw [hpi]
      rw [Measure.map_map hproj12_meas
        (continuous_fst.prodMk
          (continuous_snd.prodMk (continuous_midpointGradTarget hu))).measurable]
      exact Measure.map_id
    rw [hγ_eq]
    exact ⟨hpi, hae⟩

/-- **Gradient-pairing identity for optimal $C^{1,1}$ potentials**: whenever $\mu, \nu \in
\mathcal{P}_2(E)$ have equal means and $u \in \mathcal{U}(E)$ attains `zolotarev2Dist μ ν`,
$Z_2(\mu, \nu) = \frac{1}{2}\bigl(\int_E \langle y, \nabla u(y) \rangle\,\mathrm{d}\nu(y) -
\int_E \langle x, \nabla u(x) \rangle\,\mathrm{d}\mu(x)\bigr)$. -/
theorem zolotarev2Dist_eq_half_integral_inner_gradient {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : E → E) 2 μ) (hν : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) {u : E → ℝ} (hu : HasOneLipGrad u)
    (hopt : (∫ x : E, u x ∂ν) - (∫ x : E, u x ∂μ) = zolotarev2Dist μ ν) :
    zolotarev2Dist μ ν =
      ((∫ y : E, ⟪y, gradient u y⟫ ∂ν) - (∫ x : E, ⟪x, gradient u x⟫ ∂μ)) / 2 := by
  obtain ⟨π, hπ, hcost⟩ := exists_isEquilibriumThreePlan_zolotarev2Dist_eq hμ hν hmean
  have := hπ.isProbabilityMeasure
  obtain ⟨hpi_eq, _⟩ := (isOptimal_threePlan_and_hasOneLipGrad_iff hπ hu).mp ⟨hcost, hopt⟩
  have hae_z : ∀ᵐ p ∂π, p.2.2 = midpointGradTarget u p.1 p.2.1 :=
    (ae_eq_midpointGradTarget_iff hu).mpr hpi_eq
  have hlin_id : ∃ C : ℝ, ∀ x : E, ‖(id : E → E) x‖ ≤ C * (1 + ‖x‖) :=
    ⟨1, fun x ↦ by simp only [id_eq, one_mul]; linarith⟩
  have hx0 : ∫ p : E × E × E, ⟪p.2.2 - p.1, p.1⟫ ∂π = 0 :=
    hπ.integral_inner_sub_eq_zero_of_linearGrowth measurable_id hlin_id
  have hy0 : ∫ p : E × E × E, ⟪p.2.2 - p.2.1, p.2.1⟫ ∂π = 0 :=
    hπ.integral_inner_sub_snd_eq_zero_of_linearGrowth measurable_id hlin_id
  obtain ⟨hgu_x_int, hgu_y_int, hgu_x0, hgu_y0⟩ := integrable_gradient_inner_sub_and_eq_zero hπ hu
  have hu_lip := (hasOneLipGrad_iff.mp hu).2
  have hx_int : Integrable (fun p : E × E × E ↦ ⟪p.2.2 - p.1, p.1⟫) π :=
    integrable_inner_mul_bound
      ((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero)
      (hπ.memLp_fst.integrable_norm_pow two_ne_zero)
      (((continuous_snd.comp continuous_snd).sub continuous_fst).inner
        continuous_fst).aestronglyMeasurable
  have hy_int : Integrable (fun p : E × E × E ↦ ⟪p.2.2 - p.2.1, p.2.1⟫) π :=
    integrable_inner_mul_bound
      ((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero)
      (hπ.memLp_snd_fst.integrable_norm_pow two_ne_zero)
      (((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)).inner
        (continuous_fst.comp continuous_snd)).aestronglyMeasurable
  have hxy_grad_int : ∀ (η : Measure E), [IsFiniteMeasure η] → MemLp (id : E → E) 2 η →
      Integrable (fun x : E ↦ ⟪x, gradient u x⟫) η := fun η _ hη ↦ by
    refine (((hη.integrable one_le_two).norm.const_mul ‖gradient u 0‖).add
      (hη.integrable_norm_pow two_ne_zero)).mono'
      (continuous_id.inner hu_lip.continuous).aestronglyMeasurable (ae_of_all η fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : ‖gradient u x - gradient u 0‖ ≤ ‖x‖ := by
      simpa only [sub_zero] using hu.norm_gradient_sub_le x 0
    have h2 : ‖gradient u x‖ ≤ ‖gradient u 0‖ + ‖x‖ :=
      (norm_le_norm_sub_add _ _).trans (by linarith)
    calc |⟪x, gradient u x⟫| ≤ ‖x‖ * ‖gradient u x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖gradient u 0‖ + ‖x‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
      _ = ‖gradient u 0‖ * ‖x‖ + ‖x‖ ^ 2 := by ring
  have h21_meas : Measurable (fun p : E × E × E ↦ p.2.1) := by fun_prop
  have hcont_ig : Continuous (fun x : E ↦ ⟪x, gradient u x⟫) :=
    continuous_id.inner hu_lip.continuous
  have hmap_x : ∫ p : E × E × E, ⟪p.1, gradient u p.1⟫ ∂π = ∫ x : E, ⟪x, gradient u x⟫ ∂μ := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hcont_ig.aestronglyMeasurable]
  have hmap_y : ∫ p : E × E × E, ⟪p.2.1, gradient u p.2.1⟫ ∂π =
      ∫ y : E, ⟪y, gradient u y⟫ ∂ν := by
    rw [← hπ.map_snd_fst, integral_map h21_meas.aemeasurable hcont_ig.aestronglyMeasurable]
  have hπ_x : Integrable (fun p : E × E × E ↦ ⟪p.1, gradient u p.1⟫) π :=
    (integrable_map_measure hcont_ig.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hπ.map_fst ▸ hxy_grad_int μ hμ)
  have hπ_y : Integrable (fun p : E × E × E ↦ ⟪p.2.1, gradient u p.2.1⟫) π :=
    (integrable_map_measure hcont_ig.aestronglyMeasurable h21_meas.aemeasurable).mp
      (hπ.map_snd_fst ▸ hxy_grad_int ν hν)
  have hae_cost : (fun p : E × E × E ↦ (‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2) / 2) =ᵐ[π]
      fun p : E × E × E ↦
        ((⟪gradient u p.2.1, p.2.2 - p.2.1⟫ - ⟪gradient u p.1, p.2.2 - p.1⟫) -
          (⟪p.2.2 - p.1, p.1⟫ + ⟪p.2.2 - p.2.1, p.2.1⟫) +
          (⟪p.2.1, gradient u p.2.1⟫ - ⟪p.1, gradient u p.1⟫)) / 2 :=
    hae_z.mono fun p hp ↦ by
      have hsum : (p.2.2 - p.1) + (p.2.2 - p.2.1) = gradient u p.2.1 - gradient u p.1 := by
        rw [hp, midpointGradTarget_apply, smul_add, smul_sub]; module
      have hid : ‖p.2.2 - p.1‖ ^ 2 + ‖p.2.2 - p.2.1‖ ^ 2 =
          ⟪p.2.2 - p.1, p.2.2⟫ + ⟪p.2.2 - p.2.1, p.2.2⟫ -
            ⟪p.2.2 - p.1, p.1⟫ - ⟪p.2.2 - p.2.1, p.2.1⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_right,
          inner_sub_right]; ring
      have hid2 : ⟪p.2.2 - p.1, p.2.2⟫ + ⟪p.2.2 - p.2.1, p.2.2⟫ =
          ⟪gradient u p.2.1 - gradient u p.1, p.2.2⟫ := by rw [← inner_add_left, hsum]
      have hid3 : ⟪gradient u p.2.1 - gradient u p.1, p.2.2⟫ =
          ⟪gradient u p.2.1, p.2.2 - p.2.1⟫ - ⟪gradient u p.1, p.2.2 - p.1⟫ +
            (⟪p.2.1, gradient u p.2.1⟫ - ⟪p.1, gradient u p.1⟫) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm p.2.1 (gradient u p.2.1), real_inner_comm p.1 (gradient u p.1)]; ring
      dsimp only
      linarith [hid, hid2, hid3]
  have hi_12 : Integrable (fun p : E × E × E ↦
      ⟪p.2.2 - p.1, p.1⟫ + ⟪p.2.2 - p.2.1, p.2.1⟫) π := hx_int.add hy_int
  have hi_gu : Integrable (fun p : E × E × E ↦
      ⟪gradient u p.2.1, p.2.2 - p.2.1⟫ - ⟪gradient u p.1, p.2.2 - p.1⟫) π :=
    hgu_y_int.sub hgu_x_int
  have hi_gu12 : Integrable (fun p : E × E × E ↦
      (⟪gradient u p.2.1, p.2.2 - p.2.1⟫ - ⟪gradient u p.1, p.2.2 - p.1⟫) -
        (⟪p.2.2 - p.1, p.1⟫ + ⟪p.2.2 - p.2.1, p.2.1⟫)) π :=
    hi_gu.sub hi_12
  have hi_yx : Integrable (fun p : E × E × E ↦
      ⟪p.2.1, gradient u p.2.1⟫ - ⟪p.1, gradient u p.1⟫) π := hπ_y.sub hπ_x
  rw [← hcost, threePointCost_def, integral_congr_ae hae_cost, integral_div,
    integral_add hi_gu12 hi_yx, integral_sub hi_gu hi_12, integral_sub hgu_y_int hgu_x_int,
    integral_add hx_int hy_int, integral_sub hπ_y hπ_x,
    hx0, hy0, hgu_x0, hgu_y0, hmap_x, hmap_y]
  ring

end OptimalityBorel

end OptimalityCriteria

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive non-vacuity witness for pointwise optimality: on any nontrivial finite-dimensional
real inner product space, there exist distinct probability measures $\mu \neq \nu$, an optimal
equilibrium three-plan $\pi \in \Sigma(\mu, \nu)$, and an optimal potential $u \in \mathcal{U}(E)$
with $0 < Z_2(\mu, \nu)$ satisfying the midpoint-gradient disintegration and two-point
equality. -/
theorem exists_ne_isOptimal_threePlan_and_hasOneLipGrad [Nontrivial E] :
    ∃ (π : Measure (E × E × E)) (μ ν : Measure E) (u : E → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsEquilibriumThreePlan π μ ν ∧ HasOneLipGrad u ∧ 0 < zolotarev2Dist μ ν ∧
        threePointCost π = zolotarev2Dist μ ν ∧
        (∫ x : E, u x ∂ν) - (∫ x : E, u x ∂μ) = zolotarev2Dist μ ν ∧
        (π = (π.map fun p : E × E × E ↦ (p.1, p.2.1)).map
            (fun q : E × E ↦ (q.1, q.2, midpointGradTarget u q.1 q.2))) ∧
          (∀ᵐ q ∂(π.map fun p : E × E × E ↦ (p.1, p.2.1)),
            u q.2 - u q.1 = ⟪gradient u q.1 + gradient u q.2, q.2 - q.1⟫ / 2 +
              ‖q.1 - q.2‖ ^ 2 / 4 - ‖gradient u q.2 - gradient u q.1‖ ^ 2 / 4) := by
  obtain ⟨π, μ, ν, hμ_p, hν_p, hne, hπ, hpos, hcost⟩ :=
    exists_ne_zolotarev2Dist_eq_threePointCost (E := E)
  obtain ⟨u, hu, hopt⟩ :=
    exists_hasOneLipGrad_zolotarev2Dist_eq hπ.memLp_left hπ.memLp_right hπ.measureMean_eq
  obtain ⟨hpi, hae⟩ := (isOptimal_threePlan_and_hasOneLipGrad_iff hπ hu).mp ⟨hcost, hopt⟩
  exact ⟨π, μ, ν, u, hμ_p, hν_p, hne, hπ, hu, hpos, hcost, hopt, hpi, hae⟩

/-- Sharpness witness for pointwise optimality: a suboptimal potential (such as $u \equiv 0$ when
$0 < Z_2(\mu, \nu)$) cannot satisfy the midpoint-gradient and two-point optimality criteria with
an optimal equilibrium three-plan. -/
theorem exists_ne_not_isOptimal_threePlan_and_hasOneLipGrad [Nontrivial E] :
    ∃ (π : Measure (E × E × E)) (μ ν : Measure E) (u : E → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsEquilibriumThreePlan π μ ν ∧ HasOneLipGrad u ∧
        ¬ ((π = (π.map fun p : E × E × E ↦ (p.1, p.2.1)).map
            (fun q : E × E ↦ (q.1, q.2, midpointGradTarget u q.1 q.2))) ∧
          (∀ᵐ q ∂(π.map fun p : E × E × E ↦ (p.1, p.2.1)),
            u q.2 - u q.1 = ⟪gradient u q.1 + gradient u q.2, q.2 - q.1⟫ / 2 +
              ‖q.1 - q.2‖ ^ 2 / 4 - ‖gradient u q.2 - gradient u q.1‖ ^ 2 / 4)) := by
  obtain ⟨π, μ, ν, hμ_p, hν_p, hne, hπ, hpos, _⟩ :=
    exists_ne_zolotarev2Dist_eq_threePointCost (E := E)
  refine ⟨π, μ, ν, fun _ ↦ 0, hμ_p, hν_p, hne, hπ, hasOneLipGrad_const 0, fun hcond ↦ ?_⟩
  have hopt := ((isOptimal_threePlan_and_hasOneLipGrad_iff hπ (hasOneLipGrad_const (E := E) 0)).mpr
    hcond).2
  simp only [integral_zero, sub_zero] at hopt
  exact hpos.ne hopt

end Witnesses

end MeasureTheory
