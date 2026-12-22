module

public import PaperLib.Probability.Diffusion.LogConcaveGibbs
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Probability.Diffusion.GibbsStationarity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Stationary Gibbs Invariance for Overdamped Langevin Diffusions

This module proves the classical stationarity (invariance) theorem for the overdamped Langevin
stochastic differential equation
$$Y_t = Y_0 - \int_0^t \nabla f(Y_s)\,ds + \sqrt{2}\,B_t$$
on $\mathbb{R}^d$ driven by a standard $d$-dimensional Brownian motion $B$ with an $L$-smooth,
$\mu$-strongly convex potential $f : \mathbb{R}^d \to \mathbb{R}$ ($\mu > 0$, $L \ge 0$), together
with its gradient second-moment corollary and base-case and sharpness theorems under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure`: theorem asserting that if $Y_0$ is
  distributed according to `MeasureTheory.gibbsMeasure volume 1 f` and is independent of a
  standard Brownian motion `B`, then the pathwise solution
  `pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t` has law
  `MeasureTheory.gibbsMeasure volume 1 f` for all $t \ge 0$ (proved by reducing $t > 0$ via
  diffusive space-time rescaling $z \mapsto \sqrt{t}\,z$, $s \mapsto t u$ to unit-time Gibbs
  stationarity `invariant_overdampedLangevinKernel_gibbsMeasure`).
- `ProbabilityTheory.integral_norm_gradient_sq_pathwiseFlow_le`: gradient second-moment bound
  $\mathbb{E}\|\nabla f(Y_t)\|^2 \le L d$ for all $t \ge 0$.
- Base-case and sharpness theorems:
  - `ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure_zero`: base case $t = 0$.
  - `ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure_fin_zero`: base case $d = 0$.
  - `ProbabilityTheory.not_isProbabilityMeasure_gibbsMeasure_zero`: sharpness of $\mu > 0$ strong
    convexity ($f = 0$ fails to define a Gibbs probability measure in dimension $d \ge 1$).
  - `ProbabilityTheory.not_hasLaw_pathwiseFlow_zeroNoise_stdGaussian`: sharpness of the Brownian
    driving noise (for $f(x) = \frac{1}{2}\|x\|^2$ in dimension $d \ge 1$ with zero noise, the
    deterministic flow $Y_t = e^{-t} Y_0$ does not preserve `stdGaussian` for $t > 0$).

## References

* Zhiyan Ding, Qin Li, *Constrained Ensemble Langevin Monte Carlo*, arXiv:2102.04279 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib.Optimization.FirstOrder
open scoped ENNReal InnerProductSpace NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Canonical Overdamped Langevin Gibbs Invariance Theorem -/

private lemma gibbsMeasure_eq_measureTheory_gibbsMeasure {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hα : 0 < α)
    (hV : StrongConvexOn Set.univ α V) :
    ProbabilityTheory.gibbsMeasure V =
      MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 V := by
  have hZ_int : Integrable (fun x ↦ Real.exp (-V x)) volume :=
    integrable_exp_neg_of_strongConvexOn hα hV
  have hZ_int' : Integrable (fun x ↦ Real.exp (-(1 * V x))) volume := by simpa using hZ_int
  have hZ_pos :
      0 < MeasureTheory.gibbsPartition (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 V :=
    MeasureTheory.gibbsPartition_pos hZ_int'
  have hpart : ProbabilityTheory.gibbsPartitionFunction V =
      ENNReal.ofReal
        (MeasureTheory.gibbsPartition (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 V) := by
    rw [ProbabilityTheory.gibbsPartitionFunction_def, MeasureTheory.gibbsPartition_def]
    simp_rw [ProbabilityTheory.gibbsBoltzmannWeight_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    simp
  ext s hs
  rw [ProbabilityTheory.gibbsMeasure_def, MeasureTheory.gibbsMeasure_apply' volume 1 V hs,
    smul_apply, withDensity_apply _ hs, smul_eq_mul, hpart, ← ENNReal.ofReal_inv_of_pos hZ_pos,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [ProbabilityTheory.gibbsBoltzmannWeight_apply,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), one_mul, div_eq_inv_mul]

private lemma hasGradientAt_rescaledPotential {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    ∀ z, HasGradientAt (fun x ↦ f (c • x)) (c • gradient f (c • z)) z := by
  intro z
  have h1 : HasFDerivAt f (innerSL ℝ (gradient f (c • z))) (c • z) :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf (c • z)).hasGradientAt
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) T z :=
    T.hasFDerivAt (x := z)
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((h1.comp z h2).congr_fderiv ?_)
  ext v
  simp [T]

private lemma lipschitzWith_rescaledGrad {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hg : LipschitzWith L g) {c : ℝ} (hc : 0 ≤ c) :
    LipschitzWith ⟨c * c * L, by positivity⟩ (fun z ↦ c • g (c • z)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  have h1 : ‖g (c • x) - g (c • y)‖ ≤ (L : ℝ) * ‖c • x - c • y‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul (c • x) (c • y)
  have h2 : ‖c • x - c • y‖ = c * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  calc c * ‖g (c • x) - g (c • y)‖
      ≤ c * ((L : ℝ) * (c * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq (by rw [h2])) hc
    _ = ((⟨c * c * L, by positivity⟩ : ℝ≥0) : ℝ) * ‖x - y‖ := by
        simp; ring

private lemma strongConvex_rescaledPotential {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hf_diff : Differentiable ℝ f) (hf_sc : StrongConvexOn Set.univ μ f) (c : ℝ) :
    ∀ x y, f (c • x) + ⟪c • gradient f (c • x), y - x⟫_ℝ +
      ((c * c * μ) / 2) * ‖y - x‖ ^ 2 ≤ f (c • y) := by
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hf_diff x).hasGradientAt)).mp hf_sc
  intro x y
  have h := htan (c • x) (mem_univ _) (c • y) (mem_univ _)
  have hinner :
      ⟪gradient f (c • x), c • y - c • x⟫_ℝ = ⟪c • gradient f (c • x), y - x⟫_ℝ := by
    rw [← smul_sub, real_inner_smul_right, real_inner_smul_left]
  have hnorm : ‖c • y - c • x‖ ^ 2 = c * c * ‖y - x‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hinner, hnorm] at h
  linarith

private lemma isPreBrownianReal_rescaledCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsStandardBrownianVec B P)
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    IsPreBrownianReal (fun (u : ℝ≥0) ω ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i) P := by
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_ne : t_nn ≠ 0 := NNReal.coe_ne_zero.mp ht.ne'
  have h := (hB.coord_preBrownian i).smul ht_ne
  have heq : (fun (u : ℝ≥0) ω ↦ (√(t_nn : ℝ))⁻¹ * B ((t_nn * u : ℝ≥0) : ℝ) ω i) =
      fun (u : ℝ≥0) ω ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i := by
    ext u ω
    rw [NNReal.coe_mul]
    rfl
  exact heq ▸ h

private lemma iIndepFun_rescaledWiener {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsStandardBrownianVec B P)
    {t : ℝ} (ht : 0 < t)
    (hcont : ∀ i : Fin d, ∀ ω, Continuous (fun u : ℝ≥0 ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i)) :
    iIndepFun (fun (i : Fin d) ω ↦
      unitIntervalRestrict
        (fun (u : ℝ≥0) ω' ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω' i) (hcont i) ω) P := by
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ P).mp hB.coord_indep) fun i ↦ ?_
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro u
  let r_u : ℝ≥0 := ⟨t * (u : ℝ), mul_nonneg ht.le (unitInterval.nonneg u)⟩
  have hcomp : (fun γ : C(unitInterval, ℝ) ↦ γ u) ∘
      (fun ω ↦ unitIntervalRestrict (fun (v : ℝ≥0) ω' ↦ (√t)⁻¹ * B (t * (v : ℝ)) ω' i)
        (hcont i) ω) =
      (fun g : ℝ≥0 → ℝ ↦ (√t)⁻¹ * g r_u) ∘ (fun ω (r : ℝ≥0) ↦ B r ω i) := by
    ext ω
    simp only [Function.comp_apply, unitIntervalRestrict_apply]
    rfl
  rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
  have hg : Measurable (fun g : ℝ≥0 → ℝ ↦ (√t)⁻¹ * g r_u) := by fun_prop
  exact MeasurableSpace.comap_mono hg.comap_le

private lemma indepFun_rescaledInit_rescaledWiener {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)} (hIndep : IndepFun Y₀ (fun ω (s : ℝ) ↦ B s ω) P)
    {t : ℝ}
    (hcont : ∀ i : Fin d, ∀ ω, Continuous (fun u : ℝ≥0 ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i)) :
    IndepFun (fun ω ↦ (√t)⁻¹ • Y₀ ω)
      (fun ω (i : Fin d) ↦
        unitIntervalRestrict (fun (u : ℝ≥0) ω' ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω' i)
          (hcont i) ω) P := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le ((IndepFun_iff_Indep _ _ P).mp hIndep) ?_ ?_
  · have hcomp : (fun ω ↦ (√t)⁻¹ • Y₀ ω) =
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (√t)⁻¹ • y) ∘ Y₀ := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    have hg : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ (√t)⁻¹ • y) := by fun_prop
    exact MeasurableSpace.comap_mono hg.comap_le
  · change MeasurableSpace.comap _
        (⨆ i : Fin d, MeasurableSpace.comap
          (fun f : Fin d → C(unitInterval, ℝ) ↦ f i) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro i
    rw [MeasurableSpace.comap_comp, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup, iSup_le_iff]
    intro u
    have hcomp : (fun γ : C(unitInterval, ℝ) ↦ γ u) ∘
        ((fun f : Fin d → C(unitInterval, ℝ) ↦ f i) ∘
          fun ω (j : Fin d) ↦
            unitIntervalRestrict (fun (v : ℝ≥0) ω' ↦ (√t)⁻¹ * B (t * (v : ℝ)) ω' j)
              (hcont j) ω) =
        (fun p : ℝ → EuclideanSpace ℝ (Fin d) ↦ (√t)⁻¹ * p (t * (u : ℝ)) i) ∘
          (fun ω (s : ℝ) ↦ B s ω) := by
      ext ω
      simp only [Function.comp_apply, unitIntervalRestrict_apply]
      rfl
    rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
    have hg : Measurable (fun p : ℝ → EuclideanSpace ℝ (Fin d) ↦ (√t)⁻¹ * p (t * (u : ℝ)) i) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
        (measurable_pi_apply (t * (u : ℝ)))).const_mul (√t)⁻¹
    exact MeasurableSpace.comap_mono hg.comap_le

private lemma solvesOverdampedLangevin_rescaledPath {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0} (hf_lip : LipschitzWith L (gradient f))
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (hw0 : w 0 = 0) (hw_cont : Continuous w)
    (y₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t)
    (W_path : Fin d → C(unitInterval, ℝ))
    (hW : ∀ i (u : unitInterval), W_path i u = (√t)⁻¹ * w (t * (u : ℝ)) i) :
    let c : ℝ := √t
    let gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ c • gradient f (c • z)
    let Z_path : C(unitInterval, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun u : unitInterval ↦
          c⁻¹ • pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • w s) y₀ (t * (u : ℝ)),
        ((continuous_pathwiseFlow (fun x ↦ -gradient f x)
          (hw_cont.const_smul √2) y₀).comp
          (continuous_subtypeVal.const_mul t)).const_smul c⁻¹⟩
    SolvesOverdampedLangevin (-gradU) (√2) (c⁻¹ • y₀) W_path Z_path := by
  intro c gradU Z_path u
  have hc_pos : 0 < c := Real.sqrt_pos.mpr ht
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : c ^ 2 = t := Real.sq_sqrt ht.le
  let Y : ℝ → EuclideanSpace ℝ (Fin d) :=
    pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • w s) y₀
  have hflow : Y (t * (u : ℝ)) =
      y₀ + (∫ r in (0 : ℝ)..(t * (u : ℝ)), (-gradient f) (Y r)) +
        ((√2 • w) (t * (u : ℝ)) - (√2 • w) 0) :=
    pathwiseFlow_eq_integral hf_lip.neg (hw_cont.const_smul √2) y₀ (t * (u : ℝ))
  change c⁻¹ • Y (t * (u : ℝ)) = _
  rw [hflow, smul_add, smul_add]
  have hnoise : c⁻¹ • ((√2 • w) (t * (u : ℝ)) - (√2 • w) 0) =
      √2 • (euclideanWienerPath d W_path u - euclideanWienerPath d W_path 0) := by
    ext i
    simp [hW i u, hW i 0, hw0, c]
    ring
  have hdrift : c⁻¹ • (∫ r in (0 : ℝ)..(t * (u : ℝ)), (-gradient f) (Y r)) =
      ∫ s in (0 : ℝ)..(u : ℝ), (-gradU) (Z_path (clampUnitInterval s)) := by
    have hcongr : ∫ s in (0 : ℝ)..(u : ℝ), (-gradU) (Z_path (clampUnitInterval s)) =
        ∫ s in (0 : ℝ)..(u : ℝ), c • (-gradient f (Y (t * s))) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (unitInterval.nonneg u)] at hs
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (unitInterval.le_one u)⟩
      have hclamp : clampUnitInterval s = ⟨s, hs_mem⟩ :=
        Subtype.ext (coe_clampUnitInterval_of_mem hs_mem)
      dsimp only [Pi.neg_apply, gradU, Z_path, ContinuousMap.coe_mk]
      rw [hclamp, smul_inv_smul₀ hc_ne (Y (t * s)), smul_neg]
    rw [hcongr, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_mul_left (fun r ↦ -gradient f (Y r)) ht.ne',
      mul_zero, smul_smul]
    congr 1
    rw [← hc_sq, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  rw [hnoise, hdrift]

private lemma map_prod_overdampedLangevinStep_eq_comp {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (π : Measure (EuclideanSpace ℝ (Fin d))) :
    (π.prod (euclideanWienerMeasure d)).map
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → C(unitInterval, ℝ)) ↦
          overdampedLangevinStep b σ p.1 p.2) =
      (overdampedLangevinKernel b σ) ∘ₘ π := by
  have hm := measurable_overdampedLangevinStep hb σ
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr fun x ↦ ?_
  rw [overdampedLangevinKernel_apply hb σ x]
  change (euclideanWienerMeasure d) (Prod.mk x ⁻¹'
      ((fun p ↦ overdampedLangevinStep b σ p.1 p.2) ⁻¹' s)) =
    ((euclideanWienerMeasure d).map
      ((fun p ↦ overdampedLangevinStep b σ p.1 p.2) ∘ Prod.mk x)) s
  have hx : Measurable (Prod.mk x : (Fin d → C(unitInterval, ℝ)) →
      EuclideanSpace ℝ (Fin d) × (Fin d → C(unitInterval, ℝ))) := by fun_prop
  rw [Measure.map_apply (hm.comp hx) hs, Set.preimage_comp]

/-- **Gibbs Invariance of Overdamped Langevin Diffusions**
(G. O. Roberts and R. L. Tweedie, *Bernoulli* **2**(4) (1996), 341–363, Theorem 2.1;
A. Durmus and É. Moulines, *Ann. Appl. Probab.* **27**(3) (2017), 1551–1587, Section 2;
A. S. Dalalyan and A. Karagulyan, *Stochastic Processes and their Applications* **129**(12) (2019),
5278–5311, Section 2):
for any $d \in \mathbb{N}$, $\mu > 0$, $L \ge 0$, and differentiable potential
$f : \mathbb{R}^d \to \mathbb{R}$ that is $\mu$-strongly convex and has $L$-Lipschitz gradient,
if $B$ is a standard $d$-dimensional Brownian motion on $(\Omega, P)$ and $Y_0$ is independent of
the path of $B$ with law `MeasureTheory.gibbsMeasure volume 1 f`, then for every $t \ge 0$ the
pathwise solution to $Y_t = Y_0 - \int_0^t \nabla f(Y_s)\,ds + \sqrt{2}\,B_t$ has law
`MeasureTheory.gibbsMeasure volume 1 f`. -/
theorem hasLaw_pathwiseFlow_gibbsMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hf_diff : Differentiable ℝ f) (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsStandardBrownianVec B P)
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P)
    (hIndep : IndepFun Y₀ (fun ω (s : ℝ) ↦ B s ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw
      (fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t)
      (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hfun :
        (fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) 0) = Y₀ :=
      funext fun ω ↦ pathwiseFlow_zero _ _ _
    rwa [hfun]
  · have : IsProbabilityMeasure P := hB.isProbabilityMeasure
    let c : ℝ := √t
    have hc_pos : 0 < c := Real.sqrt_pos.mpr ht_pos
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hc_sq : c ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hcc : c * c = t := by rw [← sq, hc_sq]
    let U : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (c • z)
    let gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ c • gradient f (c • z)
    have hgradU : ∀ z, HasGradientAt U (gradU z) z :=
      hasGradientAt_rescaledPotential hf_diff c
    have hlipU : LipschitzWith ⟨t * L, by positivity⟩ gradU :=
      (show (⟨c * c * ↑(⟨L, hL⟩ : ℝ≥0), by positivity⟩ : ℝ≥0) = ⟨t * L, by positivity⟩ from
        NNReal.eq (by simp [hcc])) ▸ lipschitzWith_rescaledGrad hf_lip hc_pos.le
    have hconvU : ∀ x y, U x + ⟪gradU x, y - x⟫_ℝ + ((t * μ) / 2) * ‖y - x‖ ^ 2 ≤ U y := by
      simpa [U, gradU, hcc] using strongConvex_rescaledPotential hf_diff hf_sc c
    let B_scaled : Fin d → ℝ≥0 → Ω → ℝ := fun i u ω ↦ c⁻¹ * B (t * (u : ℝ)) ω i
    have hB_scaled : ∀ i : Fin d, IsPreBrownianReal (B_scaled i) P :=
      fun i ↦ isPreBrownianReal_rescaledCoord hB ht_pos i
    have hcont : ∀ i : Fin d, ∀ ω, Continuous (fun u : ℝ≥0 ↦ B_scaled i u ω) := fun i ω ↦
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        ((hB.continuous_path ω).comp (continuous_const.mul NNReal.continuous_coe)))
    let W : Ω → (Fin d → C(unitInterval, ℝ)) :=
      fun ω i ↦ unitIntervalRestrict (B_scaled i) (hcont i) ω
    have hW_coord : ∀ i : Fin d,
        HasLaw (fun ω ↦ W ω i) (stdWienerMeasure : Measure C(unitInterval, ℝ)) P :=
      fun i ↦ hasLaw_unitIntervalRestrict_stdWienerMeasure (hB_scaled i) (hcont i)
    have hW_indep : iIndepFun (fun i ω ↦ W ω i) P :=
      iIndepFun_rescaledWiener hB ht_pos hcont
    have hW_law : HasLaw W (euclideanWienerMeasure d) P :=
      hW_indep.hasLaw_pi hW_coord
    let Z₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ c⁻¹ • Y₀ ω
    have hIndep_Z₀_W : IndepFun Z₀ W P :=
      indepFun_rescaledInit_rescaledWiener hIndep hcont
    let M : Matrix (Fin d) (Fin d) ℝ := c • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hM_pos : M.PosDef := Matrix.PosDef.one.smul hc_pos
    have hM_lin : ∀ z : EuclideanSpace ℝ (Fin d), M.toEuclideanLin z = c • z := fun z ↦ by
      ext i
      simp [M, Matrix.toEuclideanLin]
    have hGibbs_f : MeasureTheory.gibbsMeasure (volume : Measure _) 1 f =
        ProbabilityTheory.gibbsMeasure f :=
      (gibbsMeasure_eq_measureTheory_gibbsMeasure hμ hf_sc).symm
    have hGibbs_map : (ProbabilityTheory.gibbsMeasure U).map (fun z ↦ c • z) =
        ProbabilityTheory.gibbsMeasure f := by
      have hmap := map_toEuclideanLin_gibbsMeasure_comp hM_pos f
      have hU_eq : (fun z ↦ f (M.toEuclideanLin z)) = U := funext fun z ↦ by simp [U, hM_lin]
      have hlin_eq : (M.toEuclideanLin : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
          fun z ↦ c • z := funext hM_lin
      rwa [hU_eq, hlin_eq] at hmap
    have hm_scale : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ c • z) := by fun_prop
    have hZ₀_law : HasLaw Z₀ (ProbabilityTheory.gibbsMeasure U) P := by
      have hm_inv : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ c⁻¹ • y) := by fun_prop
      have hcomp := (hasLaw_map hm_inv.aemeasurable).fun_comp (hGibbs_f ▸ hY₀)
      have hmap_id : (ProbabilityTheory.gibbsMeasure f).map (fun y ↦ c⁻¹ • y) =
          ProbabilityTheory.gibbsMeasure U := by
        rw [← hGibbs_map, Measure.map_map hm_inv hm_scale]
        have hid : ((fun y : EuclideanSpace ℝ (Fin d) ↦ c⁻¹ • y) ∘ fun z ↦ c • z) = id :=
          funext fun z ↦ inv_smul_smul₀ hc_ne z
        rw [hid, Measure.map_id]
      exact hmap_id ▸ hcomp
    have hZW_law : HasLaw (fun ω ↦ (Z₀ ω, W ω))
        ((ProbabilityTheory.gibbsMeasure U).prod (euclideanWienerMeasure d)) P :=
      hIndep_Z₀_W.hasLaw_prod hZ₀_law hW_law
    have hstep_law : HasLaw (fun ω ↦ overdampedLangevinStep (-gradU) (√2) (Z₀ ω) (W ω))
        (ProbabilityTheory.gibbsMeasure U) P := by
      have hm_step := measurable_overdampedLangevinStep hlipU.neg (√2)
      have hcomp := (hasLaw_map hm_step.aemeasurable).fun_comp hZW_law
      have hinv := (invariant_overdampedLangevinKernel_gibbsMeasure hgradU hlipU
        (mul_pos ht_pos hμ) hconvU).def
      have hmap_eq : ((ProbabilityTheory.gibbsMeasure U).prod (euclideanWienerMeasure d)).map
          (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → C(unitInterval, ℝ)) ↦
            overdampedLangevinStep (-gradU) (√2) p.1 p.2) = ProbabilityTheory.gibbsMeasure U :=
        (map_prod_overdampedLangevinStep_eq_comp hlipU.neg (√2)
          (ProbabilityTheory.gibbsMeasure U)).trans hinv
      exact hmap_eq ▸ hcomp
    have hpath_eq : ∀ ω,
        pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t =
          c • overdampedLangevinStep (-gradU) (√2) (Z₀ ω) (W ω) := by
      intro ω
      have hsol := solvesOverdampedLangevin_rescaledPath hf_lip (fun s ↦ B s ω)
        (hB.init_zero ω) (hB.continuous_path ω) (Y₀ ω) ht_pos (W ω)
        (fun i u ↦ unitIntervalRestrict_apply (B_scaled i) (hcont i) ω u)
      have heq := eq_overdampedLangevinPath_of_solvesOverdampedLangevin hlipU.neg hsol
      have heval := DFunLike.congr_fun heq (1 : unitInterval)
      change c⁻¹ • pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) (t * 1) =
        overdampedLangevinPath (-gradU) (√2) (Z₀ ω) (W ω) 1 at heval
      rw [mul_one, ← overdampedLangevinStep_apply] at heval
      rw [← heval, smul_inv_smul₀ hc_ne]
    simp_rw [hpath_eq]
    have hfinal := (hasLaw_map hm_scale.aemeasurable).fun_comp hstep_law
    rwa [hGibbs_map, ← hGibbs_f] at hfinal

/-- **Stationary Gradient Second-Moment Bound along the Overdamped Langevin Flow**:
under the hypotheses of `hasLaw_pathwiseFlow_gibbsMeasure`, the squared Euclidean norm of the
gradient along the stationary overdamped Langevin trajectory satisfies
$\mathbb{E}\|\nabla f(Y_t)\|^2 \le L d$ for every $t \ge 0$. -/
theorem integral_norm_gradient_sq_pathwiseFlow_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hf_diff : Differentiable ℝ f) (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsStandardBrownianVec B P)
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P)
    (hIndep : IndepFun Y₀ (fun ω (s : ℝ) ↦ B s ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖gradient f
      (pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t)‖ ^ 2 ∂P ≤
      L * (d : ℝ) := by
  have hlaw := hasLaw_pathwiseFlow_gibbsMeasure hμ hL hf_diff hf_sc hf_lip hB hY₀ hIndep ht
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradient f x‖ ^ 2) :=
    (hf_lip.continuous.norm).pow 2
  have heq := hlaw.integral_comp hcont.aestronglyMeasurable
  change ∫ ω, ((fun x ↦ ‖gradient f x‖ ^ 2) ∘
    fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t) ω ∂P ≤ _
  rw [heq]
  exact integral_norm_gradient_sq_gibbsMeasure_le_of_nonneg hμ hL hf_diff hf_sc hf_lip

/-! ### Part 2: Base-Case and Sharpness Theorems under Standard Lean Axioms -/

/-- Base case $t = 0$: the pathwise overdamped Langevin flow at $t = 0$ equals $Y_0$, so its law
equals `MeasureTheory.gibbsMeasure volume 1 f` unconditionally under standard Lean axioms. -/
theorem hasLaw_pathwiseFlow_gibbsMeasure_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P) :
    HasLaw
      (fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) 0)
      (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P := by
  have hfun :
      (fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) 0) = Y₀ := by
    funext ω
    exact pathwiseFlow_zero _ _ _
  rw [hfun]
  exact hY₀

/-- Zero-dimensional base case ($d = 0$): on `EuclideanSpace ℝ (Fin 0)`, any probability measure
coincides with the Gibbs measure, so the pathwise flow preserves the Gibbs law for all
$t \in \mathbb{R}$ under standard Lean axioms. -/
theorem hasLaw_pathwiseFlow_gibbsMeasure_fin_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin 0) → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ f)
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin 0)}
    {Y₀ : Ω → EuclideanSpace ℝ (Fin 0)} (t : ℝ) :
    HasLaw
      (fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t)
      (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P := by
  have : IsProbabilityMeasure
      (MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) 1 f) :=
    isProbabilityMeasure_gibbsMeasure_of_strongConvexOn hμ hf_sc
  have hmeas : Measurable
      (fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t) := by
    have hconst : (fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t) =
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0)) := by
      funext ω
      exact Subsingleton.elim _ _
    rw [hconst]
    exact measurable_const
  refine ⟨hmeas.aemeasurable, ?_⟩
  have : IsProbabilityMeasure
      (P.map (fun ω ↦ pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (Y₀ ω) t)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  ext s hs
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
  · have hs_univ : s = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0, h0]
    simp [hs_univ]
  · have hs_empty : s = ∅ := by
      ext x
      simp [Subsingleton.elim x 0, h0]
    simp [hs_empty]

/-- Sharpness of strong convexity ($\mu > 0$): in dimension $d \ge 1$, the zero potential $f = 0$
is differentiable and $0$-smooth (convex with $\mu = 0$), yet
`MeasureTheory.gibbsMeasure volume 1 0` vanishes and is not a probability measure. -/
theorem not_isProbabilityMeasure_gibbsMeasure_zero {d : ℕ} (hd : 0 < d) :
    ¬ IsProbabilityMeasure
      (MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1
        (fun _ ↦ (0 : ℝ))) := by
  have hnot_int : ¬ Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 * (0 : ℝ))))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    simpa [Real.exp_zero] using
      (integrable_const_iff (c := (1 : ℝ))
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).not.mpr (by
          push Not
          exact ⟨one_ne_zero, fun hfin ↦ absurd hfin.measure_univ_lt_top.ne (by simp)⟩)
  have hzero : MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1
      (fun _ ↦ (0 : ℝ)) = 0 :=
    MeasureTheory.gibbsMeasure_of_not_integrable hnot_int
  rw [hzero]
  intro hprob
  have h1 := hprob.measure_univ
  simp at h1

private lemma pathwiseFlow_neg_id_zeroNoise {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 ≤ t) :
    pathwiseFlow (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) (fun _ ↦ 0) x t =
      Real.exp (-t) • x := by
  have hlip : LipschitzWith (1 : ℝ≥0) (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [dist_eq_norm, NNReal.coe_one, one_mul]
      rw [show -a - -b = -(a - b) by abel, norm_neg]
  have hsol :
      SolvesAdditiveIntegralEqOn t (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) (fun _ ↦ 0) x
        (fun s ↦ Real.exp (-s) • x) := by
    rw [solvesAdditiveIntegralEqOn_iff]
    refine ⟨(Real.continuous_exp.comp continuous_neg).smul continuous_const |>.continuousOn, ?_⟩
    intro s _
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun u ↦ Real.exp (-u) • x) (-(Real.exp (-r) • x)) r := by
      intro r _
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-r)) r := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)
      simpa [neg_smul] using h1.smul_const x
    have hint : IntervalIntegrable (fun u ↦ -(Real.exp (-u) • x)) volume 0 s :=
      ((Real.continuous_exp.comp continuous_neg).smul continuous_const).neg.intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [sub_self, add_zero, hftc, neg_zero, Real.exp_zero, one_smul]
    abel
  exact (eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn (T := t) hlip continuous_const
    hsol ⟨ht, le_rfl⟩).symm

/-- Sharpness of the Brownian driving noise: for the harmonic potential $f(x) = \frac{1}{2}\|x\|^2$
in dimension $d \ge 1$ (whose Gibbs measure is `stdGaussian`), replacing the Brownian motion by
zero noise yields the deterministic contraction $Y_t = e^{-t} Y_0$, which does not preserve the
Gibbs law for any $t > 0$. -/
theorem not_hasLaw_pathwiseFlow_zeroNoise_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} (hd : 0 < d)
    {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hY₀ : HasLaw Y₀
      (MeasureTheory.gibbsMeasure (volume : Measure _) 1
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)) P)
    {t : ℝ} (ht : 0 < t) :
    ¬ HasLaw
      (fun ω ↦ pathwiseFlow
        (fun x : EuclideanSpace ℝ (Fin d) ↦ -gradient (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x)
        (fun _ ↦ 0) (Y₀ ω) t)
      (MeasureTheory.gibbsMeasure (volume : Measure _) 1
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)) P := by
  intro hlaw
  have hgibbs : MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    gibbsMeasure_half_norm_sq_eq_stdGaussian_of_inner
  rw [hgibbs] at hY₀ hlaw
  have hgrad_at : ∀ x : EuclideanSpace ℝ (Fin d),
      gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
    intro x
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ x) x := by
      simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x
    have hderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (innerSL ℝ x) x := by
      have h2 := h1.const_mul (1 / 2 : ℝ)
      convert h2 using 1
      ext v
      simp
    have hga : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hderiv
    exact hga.gradient
  have hflow : (fun ω ↦ pathwiseFlow
      (fun x : EuclideanSpace ℝ (Fin d) ↦ -gradient (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x)
      (fun _ ↦ 0) (Y₀ ω) t) = fun ω ↦ Real.exp (-t) • Y₀ ω := by
    funext ω
    have hneg : (fun x : EuclideanSpace ℝ (Fin d) ↦
        -gradient (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x) = fun x ↦ -x := by
      funext x
      rw [hgrad_at x]
    rw [hneg]
    exact pathwiseFlow_neg_id_zeroNoise (Y₀ ω) ht.le
  rw [hflow] at hlaw
  have hcont_norm : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
    continuous_norm.pow 2
  have h1 : ∫ ω, ‖Real.exp (-t) • Y₀ ω‖ ^ 2 ∂P =
      ∫ x, ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [Function.comp_def] using hlaw.integral_comp hcont_norm.aestronglyMeasurable
  have h2 : ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P =
      ∫ x, ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [Function.comp_def] using hY₀.integral_comp hcont_norm.aestronglyMeasurable
  have hstd : ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ) := by
    have h := integral_norm_gradient_sq_stdGaussian (d := d)
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x‖ ^ 2) =
        fun x ↦ ‖x‖ ^ 2 := by
      funext x
      rw [hgrad_at x]
    rwa [hfun] at h
  have hscaled : ∫ ω, ‖Real.exp (-t) • Y₀ ω‖ ^ 2 ∂P =
      Real.exp (-2 * t) * ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P := by
    have heq : (fun ω ↦ ‖Real.exp (-t) • Y₀ ω‖ ^ 2) =
        fun ω ↦ Real.exp (-2 * t) * ‖Y₀ ω‖ ^ 2 := by
      funext ω
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul]
      ring_nf
    rw [heq, integral_const_mul]
  rw [hscaled, h2, hstd] at h1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  nlinarith

end ProbabilityTheory
