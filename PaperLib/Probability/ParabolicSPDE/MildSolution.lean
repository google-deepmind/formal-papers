module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Weakly Singular Parabolic Mild Contractions and Parabolic Anderson Intermittency

Banach–Bielecki fixed-point well-posedness for weakly singular parabolic Volterra/mild operators on
$C([0, T], E)$ and sharp $\kappa^2 / 8$ second-moment intermittency of the one-dimensional
Parabolic Anderson Model (PAM).

## Main declarations

* `ProbabilityTheory.abelLaplaceFactor`, `ProbabilityTheory.integral_rpow_neg_mul_exp_neg_mul_Ioi`,
  `ProbabilityTheory.abelLaplaceFactor_le_rpow_mul_gamma`,
  `ProbabilityTheory.tendsto_abelLaplaceFactor_atTop`,
  `ProbabilityTheory.exists_pos_mul_rpow_mul_gamma_le`.
* `ProbabilityTheory.bieleckiRescale`, `ProbabilityTheory.bieleckiNorm`,
  `ProbabilityTheory.exp_neg_mul_norm_le_bieleckiNorm`, `ProbabilityTheory.bieleckiNorm_le_norm`.
* `ProbabilityTheory.IsSingularParabolicMildMap`, `ProbabilityTheory.mildFixedPoint`,
  `ProbabilityTheory.IsSingularParabolicMildMap.bieleckiNorm_sub_le`,
  `ProbabilityTheory.IsSingularParabolicMildMap.existsUnique_fixedPoint`,
  `ProbabilityTheory.IsSingularParabolicMildMap.bieleckiNorm_sub_le_of_fixedPoint`.
* `ProbabilityTheory.pamMomentVolterra`, `ProbabilityTheory.integral_semicircle_kernel_Ioo`,
  `ProbabilityTheory.two_step_le_of_pamMomentVolterra_subsolution`,
  `ProbabilityTheory.sum_pow_div_factorial_le_of_pamMomentVolterra_subsolution`,
  `ProbabilityTheory.exp_mul_le_of_pamMomentVolterra_subsolution`,
  `ProbabilityTheory.le_exp_mul_of_pamMomentVolterra_supersolution`,
  `ProbabilityTheory.pamMomentVolterra_intermittency_sandwich`,
  `ProbabilityTheory.eq_const_of_pamMomentVolterra_zero`.

## References

* G. Díaz, J. I. Díaz, *Nonlinear evolution equations with a non-Lipschitz perturbation:
  convergence of successive approximations and uniqueness of solutions*, arXiv:2604.28086 (2026)
  (source licensed under CC0 1.0).
-/

public section

open MeasureTheory Filter Set Real Topology
open scoped NNReal

namespace ProbabilityTheory

section AbelLaplace

/-- Finite-horizon Abel–Laplace damping integral
$\Lambda_{\gamma, \beta}(t) = \int_{(0, t]} r^{-\gamma} e^{-\beta r}\,\mathrm{d}r$. -/
noncomputable def abelLaplaceFactor (γ β t : ℝ) : ℝ :=
  ∫ r in Ioc 0 t, r ^ (-γ) * exp (-β * r)

/-- Definitional unfolding of `ProbabilityTheory.abelLaplaceFactor`. -/
lemma abelLaplaceFactor_def (γ β t : ℝ) :
    abelLaplaceFactor γ β t = ∫ r in Ioc 0 t, r ^ (-γ) * exp (-β * r) := by rfl

/-- At horizon $t = 0$, the Abel–Laplace damping factor vanishes. -/
@[simp, grind =] lemma abelLaplaceFactor_zero (γ β : ℝ) :
    abelLaplaceFactor γ β 0 = 0 := by simp [abelLaplaceFactor]

/-- At any nonpositive horizon $t \le 0$, the Abel–Laplace damping factor vanishes. -/
@[grind =] lemma abelLaplaceFactor_of_nonpos {γ β t : ℝ} (ht : t ≤ 0) :
    abelLaplaceFactor γ β t = 0 := by simp [abelLaplaceFactor, Ioc_eq_empty ht.not_gt]

/-- For $\gamma < 1$ and $\beta > 0$, $r \mapsto r^{-\gamma} e^{-\beta r}$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_rpow_neg_mul_exp_neg_mul_Ioi {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β) :
    IntegrableOn (fun r : ℝ ↦ r ^ (-γ) * exp (-β * r)) (Ioi 0) volume := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -γ) (b := β)
    (by linarith) one_pos hβ).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [rpow_one]

/-- Exact Euler–Gamma evaluation on $(0, \infty)$ for $\gamma < 1$ and $\beta > 0$:
$\int_{(0, \infty)} r^{-\gamma} e^{-\beta r}\,\mathrm{d}r = \beta^{\gamma - 1}\Gamma(1 - \gamma)$.
-/
theorem integral_rpow_neg_mul_exp_neg_mul_Ioi {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β) :
    ∫ r in Ioi (0 : ℝ), r ^ (-γ) * exp (-β * r) = β ^ (γ - 1) * Gamma (1 - γ) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -γ) (b := β)
    one_pos (by linarith) hβ
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (-γ) * exp (-β * r) =
      ∫ r in Ioi (0 : ℝ), r ^ (-γ) * exp (-β * r ^ (1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [rpow_one]
  rw [hcongr, h, show -(-γ + 1) / 1 = γ - 1 by ring, show (-γ + 1) / 1 = 1 - γ by ring]; ring

/-- Special case $\gamma = 1 / 2$ of the Laplace–Gamma integral: for $\beta > 0$,
$\int_{(0, \infty)} r^{-1/2} e^{-\beta r}\,\mathrm{d}r = \sqrt{\pi / \beta}$. -/
theorem integral_inv_sqrt_mul_exp_neg_mul_Ioi {β : ℝ} (hβ : 0 < β) :
    ∫ r in Ioi (0 : ℝ), r ^ (-(1 / 2 : ℝ)) * exp (-β * r) = √(π / β) := by
  rw [integral_rpow_neg_mul_exp_neg_mul_Ioi (by norm_num) hβ,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Gamma_one_half_eq,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hβ.le, ← sqrt_eq_rpow,
    sqrt_div pi_pos.le]; ring

/-- Nonnegativity of the finite-horizon Abel–Laplace factor. -/
theorem abelLaplaceFactor_nonneg (γ β t : ℝ) : 0 ≤ abelLaplaceFactor γ β t :=
  setIntegral_nonneg measurableSet_Ioc fun _ hr ↦ mul_nonneg (rpow_nonneg hr.1.le _) (exp_nonneg _)

/-- Uniform Gamma upper cap: for $\gamma < 1$ and $\beta > 0$,
$\Lambda_{\gamma, \beta}(t) \le \beta^{\gamma - 1}\,\Gamma(1 - \gamma)$. -/
theorem abelLaplaceFactor_le_rpow_mul_gamma {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β) (t : ℝ) :
    abelLaplaceFactor γ β t ≤ β ^ (γ - 1) * Gamma (1 - γ) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [abelLaplaceFactor_of_nonpos ht]
    exact mul_nonneg (rpow_nonneg hβ.le _) (Gamma_pos_of_pos (sub_pos.mpr hγ)).le
  · rw [abelLaplaceFactor, ← integral_rpow_neg_mul_exp_neg_mul_Ioi hγ hβ]
    refine setIntegral_mono_set (integrableOn_rpow_neg_mul_exp_neg_mul_Ioi hγ hβ) ?_
      (Eventually.of_forall fun _ hr ↦ hr.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (rpow_nonneg hr.le _) (exp_nonneg _)

/-- Horizon monotonicity of $\Lambda_{\gamma, \beta}(t)$ for $\gamma < 1$ and $\beta > 0$. -/
theorem abelLaplaceFactor_mono {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    abelLaplaceFactor γ β t₁ ≤ abelLaplaceFactor γ β t₂ := by
  rcases le_or_gt t₁ 0 with ht₁ | ht₁
  · rw [abelLaplaceFactor_of_nonpos ht₁]; exact abelLaplaceFactor_nonneg γ β t₂
  · rw [abelLaplaceFactor, abelLaplaceFactor]
    refine setIntegral_mono_set
      ((integrableOn_rpow_neg_mul_exp_neg_mul_Ioi hγ hβ).mono_set Ioc_subset_Ioi_self) ?_
      (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans ht⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (rpow_nonneg hr.1.le _) (exp_nonneg _)

/-- As $t \to +\infty$, $\Lambda_{\gamma, \beta}(t) \to \beta^{\gamma - 1}\,\Gamma(1 - \gamma)$
for $\gamma < 1$ and $\beta > 0$. -/
theorem tendsto_abelLaplaceFactor_atTop {γ β : ℝ} (hγ : γ < 1) (hβ : 0 < β) :
    Tendsto (abelLaplaceFactor γ β) atTop (𝓝 (β ^ (γ - 1) * Gamma (1 - γ))) := by
  rw [← integral_rpow_neg_mul_exp_neg_mul_Ioi hγ hβ]
  refine (intervalIntegral_tendsto_integral_Ioi (a := 0)
    (integrableOn_rpow_neg_mul_exp_neg_mul_Ioi hγ hβ) tendsto_id).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht using intervalIntegral.integral_of_le ht

/-- High-damping contraction smallness: for $\gamma < 1$, any $L \in \mathbb{R}$, and any target
$\rho > 0$, there exists $\beta > 0$ with $L\,\beta^{\gamma - 1}\,\Gamma(1 - \gamma) \le \rho$. -/
theorem exists_pos_mul_rpow_mul_gamma_le {γ : ℝ} (hγ : γ < 1) (L : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β > 0, L * β ^ (γ - 1) * Gamma (1 - γ) ≤ ρ := by
  have hrpow : Tendsto (fun β : ℝ ↦ β ^ (γ - 1)) atTop (𝓝 0) := by
    rw [show γ - 1 = -(1 - γ) by ring]; exact tendsto_rpow_neg_atTop (sub_pos.mpr hγ)
  have htend : Tendsto (fun β : ℝ ↦ L * β ^ (γ - 1) * Gamma (1 - γ)) atTop (𝓝 0) := by
    simpa using (hrpow.const_mul L).mul_const (Gamma (1 - γ))
  rcases (((tendsto_order.mp htend).2 ρ hρ).and (Ioi_mem_atTop 0)).exists with ⟨β, hβ_lt, hβ_pos⟩
  exact ⟨β, hβ_pos, hβ_lt.le⟩

end AbelLaplace

section BieleckiNorm

private noncomputable def bieleckiLinearMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β T : ℝ) : C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun t ↦ exp (-β * (t : ℝ)) • u t, by fun_prop⟩
      map_add' := fun u v ↦ by ext t; exact smul_add _ _ _
      map_smul' := fun c u ↦ by ext t; exact smul_comm _ _ _ } (max 1 (exp (-β * T)))
    fun u ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
      change ‖exp (-β * (t : ℝ)) • u t‖ ≤ _; rw [norm_smul, Real.norm_of_nonneg (exp_nonneg _)]
      refine mul_le_mul ?_ (u.norm_coe_le_norm t) (norm_nonneg _) (by positivity)
      rcases le_or_gt 0 β with hβ | hβ
      · exact le_max_of_le_left (exp_le_one_iff.mpr (by nlinarith [t.property.1]))
      · exact le_max_of_le_right (exp_le_exp.mpr (by nlinarith [t.property.2]))

/-- Bielecki exponential rescaling automorphism
$\mathcal{W}_{\beta, T} \colon C([0, T], E) \simeq_L C([0, T], E)$ sending $u$ to
$t \mapsto e^{-\beta t} u(t)$, with inverse $\mathcal{W}_{-\beta, T}$. -/
noncomputable def bieleckiRescale (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β T : ℝ) : C(Icc (0 : ℝ) T, E) ≃L[ℝ] C(Icc (0 : ℝ) T, E) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (bieleckiLinearMap E β T) (bieleckiLinearMap E (-β) T)
    (by
      ext u t; change exp (-β * (t : ℝ)) • (exp (- -β * (t : ℝ)) • u t) = u t
      rw [smul_smul, ← exp_add, show -β * (t : ℝ) + - -β * (t : ℝ) = 0 by ring, exp_zero, one_smul])
    (by
      ext u t; change exp (- -β * (t : ℝ)) • (exp (-β * (t : ℝ)) • u t) = u t
      rw [smul_smul, ← exp_add, show - -β * (t : ℝ) + -β * (t : ℝ) = 0 by ring, exp_zero, one_smul])

section BieleckiAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise evaluation of `ProbabilityTheory.bieleckiRescale`:
$((\mathrm{bieleckiRescale}\;E\;\beta\;T\;u)(t)) = e^{-\beta t} u(t)$. -/
@[simp, grind =] lemma bieleckiRescale_apply (β T : ℝ) (u : C(Icc (0 : ℝ) T, E))
    (t : Icc (0 : ℝ) T) : bieleckiRescale E β T u t = exp (-β * (t : ℝ)) • u t := by rfl

/-- Pointwise evaluation of the inverse Bielecki rescaling:
$((\mathrm{bieleckiRescale}\;E\;\beta\;T)^{-1} u)(t) = e^{\beta t} u(t)$. -/
@[simp, grind =] lemma bieleckiRescale_symm_apply (β T : ℝ) (u : C(Icc (0 : ℝ) T, E))
    (t : Icc (0 : ℝ) T) : (bieleckiRescale E β T).symm u t = exp (β * (t : ℝ)) • u t := by
  change exp (- -β * (t : ℝ)) • u t = exp (β * (t : ℝ)) • u t; rw [neg_neg]

/-- The inverse of `ProbabilityTheory.bieleckiRescale` with weight $\beta$ is the Bielecki
rescaling with weight $-\beta$. -/
lemma bieleckiRescale_symm (β T : ℝ) :
    (bieleckiRescale E β T).symm = bieleckiRescale E (-β) T := by ext u t; simp

/-- At weight $\beta = 0$, `ProbabilityTheory.bieleckiRescale` is the identity continuous linear
equivalence on $C([0, T], E)$. -/
@[simp, grind =] lemma bieleckiRescale_zero (T : ℝ) :
    bieleckiRescale E 0 T = ContinuousLinearEquiv.refl ℝ C(Icc (0 : ℝ) T, E) := by ext u t; simp

/-- Bielecki exponentially weighted supremum norm $\|u\|_{\beta, T}$ on $C([0, T], E)$. -/
noncomputable def bieleckiNorm (β T : ℝ) (u : C(Icc (0 : ℝ) T, E)) : ℝ := ‖bieleckiRescale E β T u‖

/-- Definitional unfolding of `ProbabilityTheory.bieleckiNorm`. -/
lemma bieleckiNorm_def (β T : ℝ) (u : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T u = ‖bieleckiRescale E β T u‖ := by rfl

/-- The Bielecki norm of the zero curve vanishes. -/
@[simp, grind =] lemma bieleckiNorm_zero (β T : ℝ) :
    bieleckiNorm β T (0 : C(Icc (0 : ℝ) T, E)) = 0 := by simp [bieleckiNorm]

/-- The Bielecki norm is invariant under negation. -/
@[simp, grind =] lemma bieleckiNorm_neg (β T : ℝ) (u : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T (-u) = bieleckiNorm β T u := by simp [bieleckiNorm]

/-- Nonnegativity of `ProbabilityTheory.bieleckiNorm`. -/
lemma bieleckiNorm_nonneg (β T : ℝ) (u : C(Icc (0 : ℝ) T, E)) : 0 ≤ bieleckiNorm β T u :=
  norm_nonneg _

/-- Definiteness of `ProbabilityTheory.bieleckiNorm`: $\|u\|_{\beta, T} = 0$ if and only if
$u = 0$. -/
@[simp, grind =] lemma bieleckiNorm_eq_zero_iff (β T : ℝ) (u : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T u = 0 ↔ u = 0 := by simp [bieleckiNorm]

/-- Absolute scalar homogeneity of `ProbabilityTheory.bieleckiNorm`:
$\|c u\|_{\beta, T} = |c|\,\|u\|_{\beta, T}$. -/
@[simp, grind =] lemma bieleckiNorm_smul (β T c : ℝ) (u : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T (c • u) = |c| * bieleckiNorm β T u := by simp [bieleckiNorm, norm_smul]

/-- Triangle inequality for `ProbabilityTheory.bieleckiNorm`:
$\|u + v\|_{\beta, T} \le \|u\|_{\beta, T} + \|v\|_{\beta, T}$. -/
lemma bieleckiNorm_add_le (β T : ℝ) (u v : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T (u + v) ≤ bieleckiNorm β T u + bieleckiNorm β T v := by
  rw [bieleckiNorm, map_add]; exact norm_add_le _ _

/-- At weight $\beta = 0$, the Bielecki norm agrees with the standard supremum norm on
$C([0, T], E)$. -/
@[simp, grind =] lemma bieleckiNorm_zero_weight (T : ℝ) (u : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm 0 T u = ‖u‖ := by simp [bieleckiNorm]

/-- Evaluating the Bielecki norm on the inverse Bielecki rescaling recovers the supremum norm
$\|w\|$. -/
@[simp, grind =] lemma bieleckiNorm_symm (β T : ℝ) (w : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T ((bieleckiRescale E β T).symm w) = ‖w‖ := by simp [bieleckiNorm]

/-- Pointwise lower bound $e^{-\beta t}\|u(t)\| \le \|u\|_{\beta, T}$ for $t \in [0, T]$. -/
theorem exp_neg_mul_apply_norm_le_bieleckiNorm (β T : ℝ) (u : C(Icc (0 : ℝ) T, E))
    (t : Icc (0 : ℝ) T) : exp (-β * (t : ℝ)) * ‖u t‖ ≤ bieleckiNorm β T u := by
  have h := (bieleckiRescale E β T u).norm_coe_le_norm t
  rwa [bieleckiRescale_apply, norm_smul, Real.norm_of_nonneg (exp_nonneg _)] at h

/-- Pointwise recovery bound $\|u(t)\| \le e^{\beta t}\|u\|_{\beta, T}$ for $t \in [0, T]$. -/
theorem norm_apply_le_exp_mul_bieleckiNorm (β T : ℝ) (u : C(Icc (0 : ℝ) T, E))
    (t : Icc (0 : ℝ) T) : ‖u t‖ ≤ exp (β * (t : ℝ)) * bieleckiNorm β T u := by
  have h := mul_le_mul_of_nonneg_left
    (exp_neg_mul_apply_norm_le_bieleckiNorm β T u t) (exp_nonneg (β * (t : ℝ)))
  rwa [← mul_assoc, ← exp_add, show β * (t : ℝ) + -β * (t : ℝ) = 0 by ring, exp_zero,
    one_mul] at h

/-- For $C \ge 0$, $\|u\|_{\beta, T} \le C$ iff $e^{-\beta t}\|u(t)\| \le C$ on $[0, T]$. -/
theorem bieleckiNorm_le_iff {β T C : ℝ} (hC : 0 ≤ C) (u : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T u ≤ C ↔ ∀ t : Icc (0 : ℝ) T, exp (-β * (t : ℝ)) * ‖u t‖ ≤ C := by
  rw [bieleckiNorm, ContinuousMap.norm_le _ hC]
  exact forall_congr' fun t ↦ by
    rw [bieleckiRescale_apply, norm_smul, Real.norm_of_nonneg (exp_nonneg _)]

/-- Lower norm-equivalence bound: for $\beta \ge 0$, $e^{-\beta T}\|u\| \le \|u\|_{\beta, T}$. -/
theorem exp_neg_mul_norm_le_bieleckiNorm {β T : ℝ} (hβ : 0 ≤ β) (u : C(Icc (0 : ℝ) T, E)) :
    exp (-β * T) * ‖u‖ ≤ bieleckiNorm β T u := by
  have hinv : ‖u‖ ≤ exp (β * T) * bieleckiNorm β T u :=
    (ContinuousMap.norm_le _ (mul_nonneg (exp_nonneg _) (bieleckiNorm_nonneg β T u))).mpr fun t ↦
      (norm_apply_le_exp_mul_bieleckiNorm β T u t).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hβ))
          (bieleckiNorm_nonneg β T u))
  have hmul := mul_le_mul_of_nonneg_left hinv (exp_nonneg (-β * T))
  rwa [← mul_assoc, ← exp_add, show -β * T + β * T = 0 by ring, exp_zero, one_mul] at hmul

/-- Upper norm-equivalence bound: for $\beta \ge 0$, $\|u\|_{\beta, T} \le \|u\|$. -/
theorem bieleckiNorm_le_norm {β T : ℝ} (hβ : 0 ≤ β) (u : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T u ≤ ‖u‖ := by
  rw [bieleckiNorm_le_iff (norm_nonneg u)]; intro t
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (by nlinarith [t.property.1]))).trans (u.norm_coe_le_norm t)

end BieleckiAPI
end BieleckiNorm

section MildContraction

/-- Weakly singular parabolic Lipschitz Volterra predicate on $C([0, T], E)$ with singularity
exponent $\gamma \in [0, 1)$ and Lipschitz constant $L \ge 0$:
$\|(\mathcal{M} u)(t) - (\mathcal{M} v)(t)\| \le
L \int_{(0, t]} (t - s)^{-\gamma}\,\|u(\pi_T(s)) - v(\pi_T(s))\|\,\mathrm{d}s$. -/
def IsSingularParabolicMildMap {E : Type*} [NormedAddCommGroup E]
    (T γ L : ℝ) (hT : 0 ≤ T) (M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)) : Prop :=
  0 ≤ γ ∧ γ < 1 ∧ 0 ≤ L ∧ ∀ u v : C(Icc (0 : ℝ) T, E), ∀ t : Icc (0 : ℝ) T,
    ‖M u t - M v t‖ ≤ L * ∫ s in Ioc 0 (t : ℝ),
      ((t : ℝ) - s) ^ (-γ) * ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖

section MildDefAPI
variable {E : Type*} [NormedAddCommGroup E]

/-- Definitional unfolding of `ProbabilityTheory.IsSingularParabolicMildMap`. -/
lemma isSingularParabolicMildMap_def (T γ L : ℝ) (hT : 0 ≤ T)
    (M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)) :
    IsSingularParabolicMildMap T γ L hT M =
      (0 ≤ γ ∧ γ < 1 ∧ 0 ≤ L ∧ ∀ u v : C(Icc (0 : ℝ) T, E), ∀ t : Icc (0 : ℝ) T,
        ‖M u t - M v t‖ ≤ L * ∫ s in Ioc 0 (t : ℝ),
          ((t : ℝ) - s) ^ (-γ) * ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖) := by rfl

/-- Equivalent characterization of `ProbabilityTheory.IsSingularParabolicMildMap` via its
parameter bounds and weakly singular Volterra Lipschitz inequality. -/
@[simp, grind =] lemma isSingularParabolicMildMap_iff (T γ L : ℝ) (hT : 0 ≤ T)
    (M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)) :
    IsSingularParabolicMildMap T γ L hT M ↔
      0 ≤ γ ∧ γ < 1 ∧ 0 ≤ L ∧ ∀ u v : C(Icc (0 : ℝ) T, E), ∀ t : Icc (0 : ℝ) T,
        ‖M u t - M v t‖ ≤ L * ∫ s in Ioc 0 (t : ℝ),
          ((t : ℝ) - s) ^ (-γ) * ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ := by rfl

end MildDefAPI

section MildAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_rpow_sub_mul_continuous {γ t : ℝ} (hγ : γ < 1) {g : ℝ → ℝ}
    (hg : Continuous g) : IntegrableOn (fun s ↦ (t - s) ^ (-γ) * g s) (Ioc 0 t) volume := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Ioc_eq_empty ht.not_gt]
  · have hrpow : IntegrableOn (fun s ↦ (t - s) ^ (-γ)) (Ioc 0 t) volume := by
      have h2 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
        (by linarith : -1 < -γ)).comp_sub_left t).symm
      rw [sub_self, sub_zero] at h2
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h2
    rcases isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 t)) with ⟨C, hC⟩
    refine (hrpow.mul_const (max C 0)).mono'
      ((Measurable.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ⟨hs0, hst⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (sub_nonneg.mpr hst) _)]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs (g s) ▸ hC s ⟨hs0.le, hst⟩).trans (le_max_left C 0))
      (rpow_nonneg (sub_nonneg.mpr hst) _)

/-- Single-step Bielecki Lipschitz estimate: for $\beta > 0$ and all $u, v \in C([0, T], E)$,
$\|\mathcal{M} u - \mathcal{M} v\|_{\beta, T} \le
(L\,\beta^{\gamma - 1}\,\Gamma(1 - \gamma))\,\|u - v\|_{\beta, T}$. -/
theorem IsSingularParabolicMildMap.bieleckiNorm_sub_le {T γ L : ℝ} {hT : 0 ≤ T}
    {M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)} (hM : IsSingularParabolicMildMap T γ L hT M)
    {β : ℝ} (hβ : 0 < β) (u v : C(Icc (0 : ℝ) T, E)) :
    bieleckiNorm β T (M u - M v) ≤
      (L * β ^ (γ - 1) * Gamma (1 - γ)) * bieleckiNorm β T (u - v) := by
  rcases hM with ⟨_, hγ1, hL, hlip⟩
  have hθ_nn : 0 ≤ L * β ^ (γ - 1) * Gamma (1 - γ) :=
    mul_nonneg (mul_nonneg hL (rpow_nonneg hβ.le _)) (Gamma_pos_of_pos (sub_pos.mpr hγ1)).le
  rw [bieleckiNorm_le_iff (mul_nonneg hθ_nn (bieleckiNorm_nonneg β T (u - v)))]
  intro t
  have hint_le : ∫ s in Ioc 0 (t : ℝ),
        ((t : ℝ) - s) ^ (-γ) * ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ ≤
      ∫ s in Ioc 0 (t : ℝ),
        ((t : ℝ) - s) ^ (-γ) * (exp (β * s) * bieleckiNorm β T (u - v)) := by
    refine setIntegral_mono_on
      (integrableOn_rpow_sub_mul_continuous hγ1
        (continuous_norm.comp ((u - v).continuous.comp continuous_projIcc)))
      (integrableOn_rpow_sub_mul_continuous hγ1 (by fun_prop))
      measurableSet_Ioc fun s ⟨hs0, hst⟩ ↦
        mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (sub_nonneg.mpr hst) _)
    have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs0.le, hst.trans t.property.2⟩
    rw [projIcc_of_mem hT hs_mem]
    exact norm_apply_le_exp_mul_bieleckiNorm β T (u - v) ⟨s, hs_mem⟩
  have hrefl : exp (-β * (t : ℝ)) * (∫ s in Ioc 0 (t : ℝ),
        ((t : ℝ) - s) ^ (-γ) * (exp (β * s) * bieleckiNorm β T (u - v))) =
      abelLaplaceFactor γ β (t : ℝ) * bieleckiNorm β T (u - v) := by
    have hc : ∫ s in Ioc 0 (t : ℝ), exp (-β * (t : ℝ)) *
          (((t : ℝ) - s) ^ (-γ) * (exp (β * s) * bieleckiNorm β T (u - v))) =
        ∫ s in Ioc 0 (t : ℝ), (((t : ℝ) - s) ^ (-γ) * exp (-β * ((t : ℝ) - s))) *
          bieleckiNorm β T (u - v) := setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [show exp (β * s) = exp (-β * ((t : ℝ) - s)) * exp (β * (t : ℝ)) by
        rw [← exp_add, show -β * ((t : ℝ) - s) + β * (t : ℝ) = β * s by ring]]
      have h1 : exp (-β * (t : ℝ)) * exp (β * (t : ℝ)) = 1 := by
        rw [← exp_add, show -β * (t : ℝ) + β * (t : ℝ) = 0 by ring, exp_zero]
      linear_combination ((t : ℝ) - s) ^ (-γ) * exp (-β * ((t : ℝ) - s)) *
        bieleckiNorm β T (u - v) * h1
    rw [← integral_const_mul, hc, integral_mul_const,
      ← intervalIntegral.integral_of_le t.property.1,
      intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ (-γ) * exp (-β * r)) (t : ℝ),
      sub_self, sub_zero, intervalIntegral.integral_of_le t.property.1, abelLaplaceFactor]
  have h1 := mul_le_mul_of_nonneg_left (hlip u v t) (exp_nonneg (-β * (t : ℝ)))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hL)
    (exp_nonneg (-β * (t : ℝ)))
  have hcap := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (abelLaplaceFactor_le_rpow_mul_gamma hγ1 hβ (t : ℝ))
      (bieleckiNorm_nonneg β T (u - v))) hL
  change exp (-β * (t : ℝ)) * ‖M u t - M v t‖ ≤ _
  linarith [show exp (-β * (t : ℝ)) * (L * ∫ s in Ioc 0 (t : ℝ),
      ((t : ℝ) - s) ^ (-γ) * (exp (β * s) * bieleckiNorm β T (u - v))) =
    L * (abelLaplaceFactor γ β (t : ℝ) * bieleckiNorm β T (u - v)) by rw [← hrefl]; ring]

/-- Quantitative two-operator perturbation and initial-datum stability in the Bielecki norm: if
$\mathcal{M} u = u$, $\widetilde{\mathcal{M}} u' = u'$, and
$\|\mathcal{M} u' - \widetilde{\mathcal{M}} u'\|_{\beta, T} \le \delta$ at $\beta > 0$ with
$\theta \coloneqq L\,\beta^{\gamma - 1}\,\Gamma(1 - \gamma) < 1$, then
$\|u - u'\|_{\beta, T} \le \delta / (1 - \theta)$. -/
theorem IsSingularParabolicMildMap.bieleckiNorm_sub_le_of_fixedPoint {T γ L : ℝ} {hT : 0 ≤ T}
    {M M' : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)}
    (hM : IsSingularParabolicMildMap T γ L hT M) {u u' : C(Icc (0 : ℝ) T, E)} (hu : M u = u)
    (hu' : M' u' = u') {β δ : ℝ} (hβ : 0 < β) (hθ : L * β ^ (γ - 1) * Gamma (1 - γ) < 1)
    (hpert : bieleckiNorm β T (M u' - M' u') ≤ δ) :
    bieleckiNorm β T (u - u') ≤ δ / (1 - L * β ^ (γ - 1) * Gamma (1 - γ)) := by
  have htri : bieleckiNorm β T (u - u') ≤
      bieleckiNorm β T (M u - M u') + bieleckiNorm β T (M u' - M' u') := by
    rw [show u - u' = (M u - M u') + (M u' - M' u') by rw [hu, hu']; abel]
    exact bieleckiNorm_add_le β T _ _
  rw [le_div_iff₀ (sub_pos.mpr hθ)]
  linarith [hM.bieleckiNorm_sub_le hβ u u']

section CompleteSpace

variable [CompleteSpace E]

/-- Global existence and uniqueness of mild solutions: every singular parabolic mild operator on a
complete real normed space $E$ possesses a unique fixed point $u^* \in C([0, T], E)$. -/
theorem IsSingularParabolicMildMap.existsUnique_fixedPoint {T γ L : ℝ} {hT : 0 ≤ T}
    {M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)} (hM : IsSingularParabolicMildMap T γ L hT M) :
    ∃! u : C(Icc (0 : ℝ) T, E), M u = u := by
  rcases exists_pos_mul_rpow_mul_gamma_le hM.2.1 L (by norm_num : (0 : ℝ) < 1 / 2) with
    ⟨β, hβ, hθ_half⟩
  let θ : ℝ≥0 := ⟨L * β ^ (γ - 1) * Gamma (1 - γ),
    mul_nonneg (mul_nonneg hM.2.2.1 (rpow_nonneg hβ.le _))
      (Gamma_pos_of_pos (sub_pos.mpr hM.2.1)).le⟩
  have hθ_lt : θ < 1 := by change (θ : ℝ) < (1 : ℝ); exact hθ_half.trans_lt (by norm_num)
  let W := bieleckiRescale E β T
  let Mβ : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := W ∘ M ∘ W.symm
  have hcontr : ContractingWith θ Mβ := by
    refine ⟨hθ_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm,
      show Mβ w₁ - Mβ w₂ = W (M (W.symm w₁) - M (W.symm w₂)) by simp [Mβ, map_sub],
      ← bieleckiNorm_def]
    have hstep := hM.bieleckiNorm_sub_le hβ (W.symm w₁) (W.symm w₂)
    rwa [← map_sub W.symm w₁ w₂, bieleckiNorm_symm] at hstep
  let wStar := hcontr.fixedPoint Mβ
  refine ⟨W.symm wStar, ?_, fun u hu ↦ ?_⟩
  · have hfp : W (M (W.symm wStar)) = wStar := hcontr.fixedPoint_isFixedPt
    exact W.injective (by simpa using hfp)
  · have hfp_u : Mβ (W u) = W u := by simp [Mβ, hu]
    have hweq : W u = wStar := hcontr.fixedPoint_unique hfp_u
    simp [← hweq]

/-- Canonical mild fixed point $u^* \in C([0, T], E)$ of a singular parabolic mild operator. -/
noncomputable def mildFixedPoint {T γ L : ℝ} {hT : 0 ≤ T}
    {M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)} (hM : IsSingularParabolicMildMap T γ L hT M) :
    C(Icc (0 : ℝ) T, E) := hM.existsUnique_fixedPoint.choose

/-- Fixed-point equation $\mathcal{M}(u^*) = u^*$ for `mildFixedPoint`. -/
theorem IsSingularParabolicMildMap.mildFixedPoint_eq {T γ L : ℝ} {hT : 0 ≤ T}
    {M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)} (hM : IsSingularParabolicMildMap T γ L hT M) :
    M (mildFixedPoint hM) = mildFixedPoint hM := hM.existsUnique_fixedPoint.choose_spec.1

/-- Uniqueness characterization: every fixed point of $\mathcal{M}$ equals `mildFixedPoint`. -/
theorem IsSingularParabolicMildMap.eq_mildFixedPoint {T γ L : ℝ} {hT : 0 ≤ T}
    {M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)} (hM : IsSingularParabolicMildMap T γ L hT M)
    {u : C(Icc (0 : ℝ) T, E)} (hu : M u = u) : u = mildFixedPoint hM :=
  hM.existsUnique_fixedPoint.choose_spec.2 u hu

/-- Fixed-point characterization: a curve $u \in C([0, T], E)$ satisfies $\mathcal{M} u = u$ if and
only if $u$ equals the unique fixed point `ProbabilityTheory.mildFixedPoint`. -/
theorem IsSingularParabolicMildMap.fixedPoint_iff_eq_mildFixedPoint {T γ L : ℝ} {hT : 0 ≤ T}
    {M : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)} (hM : IsSingularParabolicMildMap T γ L hT M)
    (u : C(Icc (0 : ℝ) T, E)) : M u = u ↔ u = mildFixedPoint hM :=
  ⟨hM.eq_mildFixedPoint, fun h ↦ h ▸ hM.mildFixedPoint_eq⟩

end CompleteSpace
end MildAPI

private noncomputable def linearVolterraWitness :
    C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun u ↦
  ⟨fun t ↦ 1 + ∫ s in Ioc 0 (t : ℝ), u (projIcc 0 1 zero_le_one s),
    continuous_const.add ((intervalIntegral.continuousOn_primitive
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc)).comp_continuous
      continuous_subtypeVal fun t ↦ t.property)⟩

/-- Positive non-vacuity witness on $E = \mathbb{R}$: on $[0, 1]$,
$(\mathcal{M} u)(t) = 1 + \int_{(0, t]} u(\pi_1(s))\,\mathrm{d}s$ satisfies
`IsSingularParabolicMildMap` with singular heat exponent $\gamma = 1 / 2$ and $L = 1$. -/
theorem exists_isSingularParabolicMildMap_real :
    ∃ M : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ),
      IsSingularParabolicMildMap 1 (1 / 2) 1 zero_le_one M ∧
      M 0 ≠ M (ContinuousMap.const _ 1) := by
  refine ⟨linearVolterraWitness, ⟨by norm_num, by norm_num, zero_le_one, fun u v t ↦ ?_⟩, ?_⟩
  · change ‖(1 + ∫ s in Ioc 0 (t : ℝ), u (projIcc 0 1 zero_le_one s)) -
        (1 + ∫ s in Ioc 0 (t : ℝ), v (projIcc 0 1 zero_le_one s))‖ ≤ _
    have hi (w : C(Icc (0 : ℝ) 1, ℝ)) :
        IntegrableOn (fun s ↦ w (projIcc 0 1 zero_le_one s)) (Ioo 0 (t : ℝ)) volume :=
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right t.property.2))
    rw [one_mul, add_sub_add_left_eq_sub, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo (f := fun s ↦ v _),
      integral_Ioc_eq_integral_Ioo (f := fun s ↦ ((t : ℝ) - s) ^ _ * _),
      ← integral_sub (hi u) (hi v)]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ((hi u).sub (hi v)).norm
      ((integrableOn_rpow_sub_mul_continuous (by norm_num)
        (continuous_norm.comp ((u - v).continuous.comp continuous_projIcc))).mono_set
        Ioo_subset_Ioc_self)
      measurableSet_Ioo fun s ⟨_, hst⟩ ↦ le_mul_of_one_le_left (norm_nonneg _)
        (one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hst) (by linarith [t.property.2])
          (by norm_num)))
  · intro h
    have h1 := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, zero_le_one, le_rfl⟩) h
    change 1 + ∫ s in Ioc (0 : ℝ) 1, (0 : ℝ) = 1 + ∫ s in Ioc (0 : ℝ) 1, (1 : ℝ) at h1
    rw [integral_zero, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
    linarith

/-- Negative non-tautology witness on $E = \mathbb{R}$: `id` violates `IsSingularParabolicMildMap`.
-/
theorem exists_not_isSingularParabolicMildMap_real :
    ∃ M : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ),
      ∀ γ L : ℝ, ¬ IsSingularParabolicMildMap 1 γ L zero_le_one M := by
  refine ⟨id, fun γ L hM ↦ ?_⟩
  have h0 := hM.2.2.2 (ContinuousMap.const _ 1) 0 ⟨0, le_rfl, zero_le_one⟩
  simp at h0; linarith

end MildContraction

section PAMIntermittency

/-- Parabolic Anderson second-moment Volterra operator
$(\mathcal{J}_\kappa m)(t) = \kappa \int_{(0, t]} m(r) / \sqrt{8\pi(t - r)}\,\mathrm{d}r$. -/
noncomputable def pamMomentVolterra (κ : ℝ) (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  κ * ∫ r in Ioc 0 t, m r / √(8 * π * (t - r))

/-- Definitional unfolding of `ProbabilityTheory.pamMomentVolterra`. -/
lemma pamMomentVolterra_def (κ : ℝ) (m : ℝ → ℝ) (t : ℝ) :
    pamMomentVolterra κ m t = κ * ∫ r in Ioc 0 t, m r / √(8 * π * (t - r)) := by rfl

/-- At coupling $\kappa = 0$, the PAM second-moment Volterra operator vanishes identically. -/
@[simp, grind =] lemma pamMomentVolterra_zero_coupling (m : ℝ → ℝ) (t : ℝ) :
    pamMomentVolterra 0 m t = 0 := by simp [pamMomentVolterra]

/-- Applied to the zero function, the PAM second-moment Volterra operator vanishes. -/
@[simp, grind =] lemma pamMomentVolterra_zero_fn (κ t : ℝ) :
    pamMomentVolterra κ 0 t = 0 := by simp [pamMomentVolterra]

/-- At time $t = 0$, the PAM second-moment Volterra operator vanishes. -/
@[simp, grind =] lemma pamMomentVolterra_zero_time (κ : ℝ) (m : ℝ → ℝ) :
    pamMomentVolterra κ m 0 = 0 := by simp [pamMomentVolterra]

/-- At any nonpositive time $t \le 0$, the PAM second-moment Volterra operator vanishes. -/
@[grind =] lemma pamMomentVolterra_of_nonpos {κ t : ℝ} (m : ℝ → ℝ) (ht : t ≤ 0) :
    pamMomentVolterra κ m t = 0 := by simp [pamMomentVolterra, Ioc_eq_empty ht.not_gt]

/-- Exact semicircle / Beta(1/2, 1/2) convolution identity: for all $s < t$,
$\int_{(s, t)} \frac{1}{\sqrt{8\pi(t - r)}\,\sqrt{8\pi(r - s)}}\,\mathrm{d}r = \frac{1}{8}$. -/
theorem integral_semicircle_kernel_Ioo {s t : ℝ} (hst : s < t) :
    ∫ r in Ioo s t, 1 / (√(8 * π * (t - r)) * √(8 * π * (r - s))) = 1 / 8 := by
  let g : ℝ → ℝ := fun r ↦ arcsin ((2 * r - (t + s)) / (t - s))
  let g' : ℝ → ℝ := fun r ↦ 1 / √((t - r) * (r - s))
  have hts : 0 < t - s := sub_pos.mpr hst
  have hcont : ContinuousOn g (Icc s t) := by fun_prop
  have hderiv : ∀ r ∈ Ioo s t, HasDerivAt g (g' r) r := by
    intro r ⟨hsr, hrt⟩
    have hw1 : (2 * r - (t + s)) / (t - s) ≠ -1 := fun h ↦ by linarith [(div_eq_iff hts.ne').mp h]
    have hw2 : (2 * r - (t + s)) / (t - s) ≠ 1 := fun h ↦ by linarith [(div_eq_iff hts.ne').mp h]
    have hd_inner : HasDerivAt (fun r ↦ (2 * r - (t + s)) / (t - s)) (2 / (t - s)) r := by
      simpa using (((hasDerivAt_id r).const_mul 2).sub_const (t + s)).div_const (t - s)
    refine ((hasDerivAt_arcsin hw1 hw2).comp r hd_inner).congr_deriv ?_
    have hsqrt : √(1 - ((2 * r - (t + s)) / (t - s)) ^ 2) =
        2 * √((t - r) * (r - s)) / (t - s) := by
      rw [show 1 - ((2 * r - (t + s)) / (t - s)) ^ 2 =
            4 * ((t - r) * (r - s)) / (t - s) ^ 2 by field_simp [hts.ne']; ring,
        sqrt_div (by positivity), sqrt_mul zero_le_four,
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two],
        sqrt_sq hts.le]
    dsimp only [g']; rw [hsqrt]
    field_simp [hts.ne', (sqrt_pos.mpr (mul_pos (sub_pos.mpr hrt) (sub_pos.mpr hsr))).ne']
  have hint : IntervalIntegrable g' volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun r _ ↦ by
        dsimp only [g']; positivity)
  have hftc : ∫ r in s..t, g' r = π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hcont hderiv hint]
    dsimp only [g]
    rw [show (2 * t - (t + s)) / (t - s) = 1 by field_simp [hts.ne']; ring,
      show (2 * s - (t + s)) / (t - s) = -1 by field_simp [hts.ne']; ring,
      arcsin_neg, arcsin_one]; ring
  have hrew : ∫ r in Ioo s t, 1 / (√(8 * π * (t - r)) * √(8 * π * (r - s))) =
      (1 / (8 * π)) * ∫ r in Ioo s t, g' r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r ⟨_, hrt⟩ ↦ ?_
    dsimp only [g']
    have h8pi : 0 ≤ 8 * π := by positivity
    rw [sqrt_mul h8pi, sqrt_mul h8pi,
      show 1 / (√(8 * π) * √(t - r) * (√(8 * π) * √(r - s))) =
        1 / ((√(8 * π) * √(8 * π)) * (√(t - r) * √(r - s))) by ring,
      mul_self_sqrt h8pi, ← sqrt_mul (sub_nonneg.mpr hrt.le)]; ring
  rw [hrew, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le, hftc]
  field_simp [pi_pos.ne']

private lemma pamMomentVolterra_const (κ c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    pamMomentVolterra κ (fun _ ↦ c) t = κ * c * √t / √(2 * π) := by
  rcases ht.eq_or_lt with rfl | _
  · simp
  · have hrefl : ∫ r in Ioc 0 t, 1 / √(8 * π * (t - r)) =
        ∫ r in Ioc 0 t, (1 / √(8 * π)) * r ^ (-(1 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_comp_sub_left (fun r ↦ 1 / √(8 * π * r)) t, sub_self, sub_zero,
        intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun r ⟨hr0, _⟩ ↦ by
        rw [sqrt_mul (by positivity : 0 ≤ 8 * π), sqrt_eq_rpow r, rpow_neg hr0.le]; field_simp
    rw [pamMomentVolterra,
      show (fun r ↦ c / √(8 * π * (t - r))) = fun r ↦ c * (1 / √(8 * π * (t - r))) by
        ext r; ring,
      integral_const_mul, hrefl, integral_const_mul, ← intervalIntegral.integral_of_le ht,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0), sub_zero,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow t,
      show √(8 * π) = 2 * √(2 * π) by
        rw [show 8 * π = 4 * (2 * π) by ring, sqrt_mul zero_le_four,
          show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
    field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne']

private lemma integrableOn_pam_kernel_mul {m : ℝ → ℝ} (hm_cont : ContinuousOn m (Ici 0))
    (t : ℝ) : IntegrableOn (fun r ↦ m r / √(8 * π * (t - r))) (Ioc 0 t) volume := by
  rcases le_or_gt t 0 with ht | _
  · simp [Ioc_eq_empty ht.not_gt]
  · have hm0 : Continuous (fun r ↦ m (max r 0) / √(8 * π)) :=
      (hm_cont.comp_continuous (continuous_id.max continuous_const)
        fun r ↦ le_max_right r 0).div_const _
    refine (integrableOn_rpow_sub_mul_continuous (t := t) (γ := 1 / 2) (by norm_num)
      hm0).congr_fun (fun r ⟨hr0, hrt⟩ ↦ ?_) measurableSet_Ioc
    dsimp only; rw [max_eq_left hr0.le, sqrt_mul (by positivity : 0 ≤ 8 * π), sqrt_eq_rpow (t - r),
      rpow_neg (sub_nonneg.mpr hrt)]; ring

private lemma pamMomentVolterra_mul_exp_le {κ β M t : ℝ} (hκ : 0 ≤ κ) (hβ : 0 < β) (hM : 0 ≤ M)
    (ht : 0 ≤ t) :
    pamMomentVolterra κ (fun r ↦ M * exp (β * r)) t ≤ (κ / √(8 * β)) * (M * exp (β * t)) := by
  have hcongr : ∫ r in Ioc 0 t, (M * exp (β * r)) / √(8 * π * (t - r)) =
      ∫ r in Ioc 0 t, ((1 / √(8 * π)) * ((t - r) ^ (-(1 / 2 : ℝ)) * exp (-β * (t - r)))) *
        (M * exp (β * t)) :=
    setIntegral_congr_fun measurableSet_Ioc fun r ⟨_, hrt⟩ ↦ by
      rw [sqrt_mul (by positivity : 0 ≤ 8 * π), sqrt_eq_rpow (t - r),
        rpow_neg (sub_nonneg.mpr hrt),
        show exp (β * r) = exp (-β * (t - r)) * exp (β * t) by
          rw [← exp_add, show -β * (t - r) + β * t = β * r by ring]]; ring
  have heq : pamMomentVolterra κ (fun r ↦ M * exp (β * r)) t =
      ((κ / √(8 * π)) * abelLaplaceFactor (1 / 2) β t) * (M * exp (β * t)) := by
    rw [pamMomentVolterra, hcongr, integral_mul_const, integral_const_mul,
      ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-β * r)) t,
      sub_self, sub_zero, intervalIntegral.integral_of_le ht, abelLaplaceFactor]; ring
  have hcap := mul_le_mul_of_nonneg_left
    (abelLaplaceFactor_le_rpow_mul_gamma (γ := 1 / 2) (by norm_num) hβ t)
    (div_nonneg hκ (sqrt_nonneg (8 * π)))
  have hval : (κ / √(8 * π)) * (β ^ ((1 / 2 : ℝ) - 1) * Gamma (1 - 1 / 2)) = κ / √(8 * β) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Gamma_one_half_eq,
      show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hβ.le, ← sqrt_eq_rpow,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    field_simp [(sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr hβ).ne',
      (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne']
  rw [heq, ← hval]
  exact mul_le_mul_of_nonneg_right hcap (mul_nonneg hM (exp_nonneg _))

private lemma pam_volterra_meas_and_semicircle {m : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hm_cont : ContinuousOn m (Ici 0)) (hm_nonneg : ∀ x ≥ 0, 0 ≤ m x) (κ : ℝ) :
    AEStronglyMeasurable (fun r ↦ pamMomentVolterra κ m r / √(8 * π * (t - r)))
        (volume.restrict (Ioo 0 t)) ∧
      ∫ r in Ioc 0 t, pamMomentVolterra κ m r / √(8 * π * (t - r)) =
        (κ / 8) * ∫ s in (0 : ℝ)..t, m s := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let m0 : ℝ → ℝ := fun s ↦ m (max s 0)
  have hm0 : Continuous m0 :=
    hm_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let F : ℝ → ℝ → ℝ := fun r s ↦ {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p ↦ m0 p.2 / (√(8 * π * (t - p.1)) * √(8 * π * (p.1 - p.2)))) (r, s)
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.indicator (by fun_prop) (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hF_nn : ∀ r s, 0 ≤ F r s := fun _ _ ↦
    indicator_nonneg (fun _ _ ↦ div_nonneg (hm_nonneg _ (le_max_right _ 0)) (by positivity)) _
  have h_r_eval : ∀ r ∈ Ioo 0 t, κ * (∫ s, F r s ∂μ) =
      pamMomentVolterra κ m r / √(8 * π * (t - r)) := fun r ⟨_, hrt⟩ ↦ by
    have hinner : (fun s ↦ F r s) =ᵐ[μ]
        (Iio r).indicator (fun s ↦ (1 / √(8 * π * (t - r))) * (m s / √(8 * π * (r - s)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨hs0, _⟩
      by_cases hsr : s < r
      · simp only [F, m0, indicator_of_mem (show (r, s) ∈ {p : ℝ × ℝ | p.2 < p.1} from hsr),
          indicator_of_mem (mem_Iio.mpr hsr), max_eq_left hs0.le]; ring
      · simp only [F, indicator_of_notMem (show (r, s) ∉ {p : ℝ × ℝ | p.2 < p.1} from hsr),
          indicator_of_notMem (show s ∉ Iio r from hsr)]
    rw [integral_congr_ae hinner, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,
      show Iio r ∩ Ioo 0 t = Ioo 0 r by
        ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hrt⟩⟩,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo, pamMomentVolterra]; ring
  refine ⟨((hF_meas.stronglyMeasurable.integral_prod_right'.const_mul κ).aestronglyMeasurable).congr
    ((ae_restrict_mem measurableSet_Ioo).mono h_r_eval), ?_⟩
  have h_s_congr : ∀ s ∈ Ioo 0 t, (fun r ↦ F r s) =ᵐ[μ]
      (Ioi s).indicator (fun r ↦ m s * (1 / (√(8 * π * (t - r)) * √(8 * π * (r - s))))) := by
    intro s ⟨hs0, _⟩; filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
    by_cases hsr : s < r
    · simp only [F, m0, indicator_of_mem (show (r, s) ∈ {p : ℝ × ℝ | p.2 < p.1} from hsr),
        indicator_of_mem (mem_Ioi.mpr hsr), max_eq_left hs0.le]; ring
    · simp only [F, indicator_of_notMem (show (r, s) ∉ {p : ℝ × ℝ | p.2 < p.1} from hsr),
        indicator_of_notMem (show r ∉ Ioi s from hsr)]
  have hinter_Ioi : ∀ s ∈ Ioo 0 t, μ.restrict (Ioi s) = volume.restrict (Ioo s t) :=
    fun s ⟨hs0, _⟩ ↦ by
      rw [Measure.restrict_restrict measurableSet_Ioi]; congr 1; ext r
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs0.trans h1, h2⟩⟩
  have h_s_int : ∀ s ∈ Ioo 0 t, Integrable (fun r ↦ F r s) μ := fun s hs ↦ by
    rw [integrable_congr (h_s_congr s hs), integrable_indicator_iff measurableSet_Ioi,
      IntegrableOn, hinter_Ioi s hs]
    refine (?_ : IntegrableOn _ (Ioo s t)).const_mul (m s)
    by_contra hnot; have h := integral_semicircle_kernel_Ioo hs.2
    rw [integral_undef hnot] at h; norm_num at h
  have h_s_eval : ∀ s ∈ Ioo 0 t, ∫ r, F r s ∂μ = (1 / 8) * m s := fun s hs ↦ by
    rw [integral_congr_ae (h_s_congr s hs), integral_indicator measurableSet_Ioi,
      hinter_Ioi s hs, integral_const_mul, integral_semicircle_kernel_Ioo hs.2]; ring
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono h_s_int, ?_⟩
    have hnorm_ae : (fun s ↦ ∫ r, ‖Function.uncurry F (r, s)‖ ∂μ) =ᵐ[μ] fun s ↦ (1 / 8) * m s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [show (fun r ↦ ‖Function.uncurry F (r, s)‖) = fun r ↦ F r s from
        funext fun r ↦ Real.norm_of_nonneg (hF_nn r s), h_s_eval s hs]
    rw [integrable_congr hnorm_ae]
    exact ((hm_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).const_mul (1 / 8)
  rw [integral_Ioc_eq_integral_Ioo,
    ← integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono h_r_eval),
    integral_const_mul]
  change κ * (∫ r, (∫ s, F r s ∂μ) ∂μ) = _
  rw [integral_integral_swap hF_int,
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono h_s_eval)]
  change κ * (∫ s in Ioo 0 t, (1 / 8) * m s) = _
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  ring

/-- Two-step Volterra reduction for nonnegative continuous subsolutions of the Parabolic Anderson
renewal inequality $m(t) \ge c + (\mathcal{J}_\kappa m)(t)$ on $[0, \infty)$. -/
theorem two_step_le_of_pamMomentVolterra_subsolution {m : ℝ → ℝ} {c κ : ℝ}
    (hm_cont : ContinuousOn m (Ici 0)) (hm_nonneg : ∀ t ≥ 0, 0 ≤ m t) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hsub : ∀ t ≥ 0, c + pamMomentVolterra κ m t ≤ m t) {t : ℝ} (ht : 0 ≤ t) :
    c + κ * c * √t / √(2 * π) + (κ ^ 2 / 8) * (∫ s in (0 : ℝ)..t, m s) ≤ m t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using hsub 0 le_rfl
  · rcases pam_volterra_meas_and_semicircle ht_pos hm_cont hm_nonneg κ with ⟨hF_meas, hsemi⟩
    have hm_int := integrableOn_pam_kernel_mul hm_cont t
    have hc_int := integrableOn_pam_kernel_mul (m := fun _ ↦ c) continuousOn_const t
    have hpam_int : IntegrableOn
        (fun r ↦ pamMomentVolterra κ m r / √(8 * π * (t - r))) (Ioc 0 t) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      refine (hm_int.mono_set Ioo_subset_Ioc_self).mono' hF_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, _⟩
      have hnn : 0 ≤ pamMomentVolterra κ m r :=
        mul_nonneg hκ (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          div_nonneg (hm_nonneg s hs.1.le) (sqrt_nonneg _))
      rw [Real.norm_of_nonneg (div_nonneg hnn (sqrt_nonneg _))]
      exact div_le_div_of_nonneg_right (by linarith [hsub r hr0.le]) (sqrt_nonneg _)
    have hadd_eq : (fun r ↦ (c + pamMomentVolterra κ m r) / √(8 * π * (t - r))) =
        fun r ↦ c / √(8 * π * (t - r)) + pamMomentVolterra κ m r / √(8 * π * (t - r)) :=
      funext fun _ ↦ add_div _ _ _
    have hmono : ∫ r in Ioc 0 t, (c + pamMomentVolterra κ m r) / √(8 * π * (t - r)) ≤
        ∫ r in Ioc 0 t, m r / √(8 * π * (t - r)) := by
      rw [hadd_eq]
      exact setIntegral_mono_on (hc_int.add hpam_int) hm_int measurableSet_Ioc fun r ⟨hr0, _⟩ ↦ by
        rw [← add_div]; exact div_le_div_of_nonneg_right (hsub r hr0.le) (sqrt_nonneg _)
    have hsplit : κ * ∫ r in Ioc 0 t, (c + pamMomentVolterra κ m r) / √(8 * π * (t - r)) =
        κ * c * √t / √(2 * π) + (κ ^ 2 / 8) * (∫ s in (0 : ℝ)..t, m s) := by
      rw [hadd_eq, integral_add hc_int hpam_int, mul_add, ← pamMomentVolterra_def,
        pamMomentVolterra_const κ c ht, hsemi]; ring
    linarith [hsub t ht, hsplit,
      show κ * ∫ r in Ioc 0 t, (c + pamMomentVolterra κ m r) / √(8 * π * (t - r)) ≤
        pamMomentVolterra κ m t from
          pamMomentVolterra_def κ m t ▸ mul_le_mul_of_nonneg_left hmono hκ]

/-- Grönwall integral lower bound from the two-step Parabolic Anderson Volterra reduction. -/
theorem le_of_pamMomentVolterra_subsolution {m : ℝ → ℝ} {c κ : ℝ}
    (hm_cont : ContinuousOn m (Ici 0)) (hm_nonneg : ∀ t ≥ 0, 0 ≤ m t) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hsub : ∀ t ≥ 0, c + pamMomentVolterra κ m t ≤ m t) {t : ℝ} (ht : 0 ≤ t) :
    c + (κ ^ 2 / 8) * (∫ s in (0 : ℝ)..t, m s) ≤ m t := by
  linarith [two_step_le_of_pamMomentVolterra_subsolution hm_cont hm_nonneg hc hκ hsub ht,
    show 0 ≤ κ * c * √t / √(2 * π) by positivity]

private lemma intervalIntegral_sum_pow_div_factorial (α t : ℝ) : ∀ n : ℕ,
    α * (∫ s in (0 : ℝ)..t, ∑ j ∈ Finset.range (n + 1), (α * s) ^ j / (j.factorial : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), (α * t) ^ (j + 1) / ((j + 1).factorial : ℝ)
  | 0 => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      pow_one, Nat.factorial_one]
  | n + 1 => by
    have hfun : (fun s : ℝ ↦ ∑ j ∈ Finset.range (n + 2), (α * s) ^ j / (j.factorial : ℝ)) =
        fun s : ℝ ↦ (∑ j ∈ Finset.range (n + 1), (α * s) ^ j / (j.factorial : ℝ)) +
          (α ^ (n + 1) / ((n + 1).factorial : ℝ)) * s ^ (n + 1) := by
      ext s
      rw [Finset.sum_range_succ (fun j ↦ (α * s) ^ j / (j.factorial : ℝ)) (n + 1), mul_pow]; ring
    rw [hfun, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t), mul_add,
      intervalIntegral_sum_pow_div_factorial α t n,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero (n + 1)),
      sub_zero,
      Finset.sum_range_succ (fun j ↦ (α * t) ^ (j + 1) / ((j + 1).factorial : ℝ)) (n + 1)]
    congr 1; rw [Nat.factorial_succ (n + 1)]; push_cast; rw [mul_pow]
    field_simp [show ((n : ℝ) + 1 + 1) ≠ 0 by positivity,
      (Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero : ((n + 1).factorial : ℝ) ≠ 0)]; ring

/-- Truncated exponential Taylor lower bound of every order $n \in \mathbb{N}$ for nonnegative
continuous subsolutions of the Parabolic Anderson second-moment renewal inequality. -/
theorem sum_pow_div_factorial_le_of_pamMomentVolterra_subsolution {m : ℝ → ℝ} {c κ : ℝ}
    (hm_cont : ContinuousOn m (Ici 0)) (hm_nonneg : ∀ t ≥ 0, 0 ≤ m t) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hsub : ∀ t ≥ 0, c + pamMomentVolterra κ m t ≤ m t) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    c * (∑ j ∈ Finset.range (n + 1), ((κ ^ 2 / 8 * t) ^ j / (j.factorial : ℝ))) ≤ m t := by
  have hα : 0 ≤ κ ^ 2 / 8 := by positivity
  induction n generalizing t with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    have hint0 : 0 ≤ (κ ^ 2 / 8) * ∫ s in (0 : ℝ)..t, m s :=
      mul_nonneg hα (intervalIntegral.integral_nonneg ht fun s hs ↦ hm_nonneg s hs.1)
    linarith [le_of_pamMomentVolterra_subsolution hm_cont hm_nonneg hc hκ hsub ht]
  | succ n ih =>
    have hmono := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on (μ := volume) ht
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        ((hm_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
        fun _ hs ↦ ih hs.1) hα
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (κ ^ 2 / 8) c, mul_assoc,
      intervalIntegral_sum_pow_div_factorial] at hmono
    have hsum := Finset.sum_range_succ' (fun j ↦ (κ ^ 2 / 8 * t) ^ j / (j.factorial : ℝ)) (n + 1)
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
    linarith [le_of_pamMomentVolterra_subsolution hm_cont hm_nonneg hc hκ hsub ht,
      congrArg (c * ·) hsum]

/-- Sharp Bertini–Cancrini $\exp((\kappa^2 / 8) t)$ exponential intermittency lower bound for any
nonnegative continuous subsolution $m(t) \ge c + (\mathcal{J}_\kappa m)(t)$ on $[0, \infty)$. -/
theorem exp_mul_le_of_pamMomentVolterra_subsolution {m : ℝ → ℝ} {c κ : ℝ}
    (hm_cont : ContinuousOn m (Ici 0)) (hm_nonneg : ∀ t ≥ 0, 0 ≤ m t) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hsub : ∀ t ≥ 0, c + pamMomentVolterra κ m t ≤ m t) {t : ℝ} (ht : 0 ≤ t) :
    c * exp ((κ ^ 2 / 8) * t) ≤ m t := by
  have hhas : HasSum
      (fun j : ℕ ↦ ((κ ^ 2 / 8) * t) ^ j / (j.factorial : ℝ)) (exp ((κ ^ 2 / 8) * t)) := by
    rw [exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ((κ ^ 2 / 8) * t)
  exact le_of_tendsto
    ((hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul c)
    (Eventually.of_forall fun n ↦
      sum_pow_div_factorial_le_of_pamMomentVolterra_subsolution hm_cont hm_nonneg hc hκ hsub n ht)

/-- For $\kappa \ge 0$ and $\beta > \kappa^2 / 8$, one has $\kappa / \sqrt{8\beta} < 1$. -/
theorem div_sqrt_eight_mul_lt_one {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : κ ^ 2 / 8 < β) :
    κ / √(8 * β) < 1 := by
  have h8β : κ ^ 2 < 8 * β := by linarith
  rw [div_lt_one (sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg κ) h8β)), ← sqrt_sq hκ]
  exact sqrt_lt_sqrt (sq_nonneg κ) h8β

/-- Matching $\kappa^2 / 8$ exponential upper envelope: for any nonnegative continuous supersolution
$m(t) \le c + (\mathcal{J}_\kappa m)(t)$ on $[0, \infty)$ and every $\beta > \kappa^2 / 8$,
$m(t) \le \frac{c}{1 - \kappa / \sqrt{8\beta}}\,\exp(\beta t)$ for all $t \ge 0$. -/
theorem le_exp_mul_of_pamMomentVolterra_supersolution {m : ℝ → ℝ} {c κ β : ℝ}
    (hm_cont : ContinuousOn m (Ici 0)) (hm_nonneg : ∀ t ≥ 0, 0 ≤ m t)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hsup : ∀ t ≥ 0, m t ≤ c + pamMomentVolterra κ m t)
    (hβ : κ ^ 2 / 8 < β) {t : ℝ} (ht : 0 ≤ t) :
    m t ≤ (c / (1 - κ / √(8 * β))) * exp (β * t) := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hβ
  have h1θ_pos : 0 < 1 - κ / √(8 * β) := sub_pos.mpr (div_sqrt_eight_mul_lt_one hκ hβ)
  let u : C(Icc (0 : ℝ) t, ℝ) :=
    ⟨fun s ↦ m s.val, (hm_cont.mono Icc_subset_Ici_self).comp_continuous
      continuous_subtypeVal fun s ↦ s.property⟩
  let MT : ℝ := bieleckiNorm β t u
  have hMT_nn : 0 ≤ MT := bieleckiNorm_nonneg β t u
  have hMT_bound : MT ≤ c + (κ / √(8 * β)) * MT := by
    rw [bieleckiNorm_le_iff (by positivity)]; intro s
    change exp (-β * (s : ℝ)) * ‖m s.val‖ ≤
      _; rw [Real.norm_of_nonneg (hm_nonneg s.val s.property.1)]
    have hpam_mono :
        pamMomentVolterra κ m s.val ≤ pamMomentVolterra κ (fun r ↦ MT * exp (β * r)) s.val :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrableOn_pam_kernel_mul hm_cont s.val)
          (integrableOn_pam_kernel_mul (Continuous.continuousOn (by fun_prop)) s.val)
          measurableSet_Ioc fun r ⟨hr0, hrs⟩ ↦ div_le_div_of_nonneg_right
            (by
              have hu_le : ‖m r‖ ≤ exp (β * r) * MT :=
                norm_apply_le_exp_mul_bieleckiNorm β t u ⟨r, hr0.le, hrs.trans s.property.2⟩
              rwa [Real.norm_of_nonneg (hm_nonneg r hr0.le), mul_comm] at hu_le)
            (sqrt_nonneg _)) hκ
    have hdamp := mul_le_mul_of_nonneg_left
      (hpam_mono.trans (pamMomentVolterra_mul_exp_le hκ hβ_pos hMT_nn s.property.1))
      (exp_nonneg (-β * (s : ℝ)))
    rw [show exp (-β * (s : ℝ)) * ((κ / √(8 * β)) * (MT * exp (β * s.val))) =
        (κ / √(8 * β)) * MT * (exp (-β * s.val) * exp (β * s.val)) by ring,
      ← exp_add, show -β * s.val + β * s.val = 0 by ring, exp_zero, mul_one] at hdamp
    have hpt := mul_le_mul_of_nonneg_left (hsup s.val s.property.1) (exp_nonneg (-β * (s : ℝ)))
    rw [mul_add] at hpt
    exact hpt.trans (add_le_add
      (mul_le_of_le_one_left hc (exp_le_one_iff.mpr (by nlinarith [s.property.1]))) hdamp)
  have hMT_div : MT ≤ c / (1 - κ / √(8 * β)) := by rw [le_div_iff₀ h1θ_pos]; linarith
  have hut : ‖m t‖ ≤ exp (β * t) * MT :=
    norm_apply_le_exp_mul_bieleckiNorm β t u ⟨t, ht, le_rfl⟩
  rw [Real.norm_of_nonneg (hm_nonneg t ht)] at hut
  exact hut.trans ((mul_le_mul_of_nonneg_left hMT_div (exp_nonneg _)).trans_eq (mul_comm _ _))

/-- Two-sided $\kappa^2 / 8$ exponential intermittency sandwich for any continuous nonnegative
solution of $m(t) = c + (\mathcal{J}_\kappa m)(t)$ on $[0, \infty)$. -/
theorem pamMomentVolterra_intermittency_sandwich {m : ℝ → ℝ} {c κ β : ℝ}
    (hm_cont : ContinuousOn m (Ici 0)) (hm_nonneg : ∀ t ≥ 0, 0 ≤ m t) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hsol : ∀ t ≥ 0, m t = c + pamMomentVolterra κ m t) (hβ : κ ^ 2 / 8 < β) {t : ℝ} (ht : 0 ≤ t) :
    c * exp ((κ ^ 2 / 8) * t) ≤ m t ∧ m t ≤ (c / (1 - κ / √(8 * β))) * exp (β * t) :=
  ⟨exp_mul_le_of_pamMomentVolterra_subsolution hm_cont hm_nonneg hc hκ
      (fun s hs ↦ (hsol s hs).symm.le) ht,
    le_exp_mul_of_pamMomentVolterra_supersolution hm_cont hm_nonneg hc hκ
      (fun s hs ↦ (hsol s hs).le) hβ ht⟩

/-- Zero-coupling contrast: at $\kappa = 0$, $m(t) = c + (\mathcal{J}_0 m)(t)$ forces $m(t) = c$. -/
theorem eq_const_of_pamMomentVolterra_zero {m : ℝ → ℝ} {c : ℝ}
    (hsol : ∀ t ≥ 0, m t = c + pamMomentVolterra 0 m t) {t : ℝ} (ht : 0 ≤ t) : m t = c := by
  simpa using hsol t ht

/-- Nontrivial positive subsolution witness: for $c > 0$, $\kappa > 0$, and $\beta > \kappa^2 / 8$,
$m(t) = \frac{c}{1 - \kappa / \sqrt{8\beta}}\,\exp(\beta t)$ is continuous and strictly positive on
$[0, \infty)$ and satisfies $c + (\mathcal{J}_\kappa m)(t) \le m(t)$ for all $t \ge 0$. -/
theorem exists_pamMomentVolterra_subsolution_pos {c κ β : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) (hβ : κ ^ 2 / 8 < β) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Ici 0) ∧ (∀ t ≥ 0, 0 < m t) ∧
      ∀ t ≥ 0, c + pamMomentVolterra κ m t ≤ m t := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (by positivity) hβ
  have h1θ_pos : 0 < 1 - κ / √(8 * β) := sub_pos.mpr (div_sqrt_eight_mul_lt_one hκ.le hβ)
  let M : ℝ := c / (1 - κ / √(8 * β))
  have hM_pos : 0 < M := div_pos hc h1θ_pos
  refine ⟨fun t ↦ M * exp (β * t), Continuous.continuousOn (by fun_prop),
    fun t _ ↦ mul_pos hM_pos (exp_pos _), fun t ht ↦ ?_⟩
  have hpam_le := pamMomentVolterra_mul_exp_le hκ.le hβ_pos hM_pos.le ht
  have hc_le : c ≤ c * exp (β * t) :=
    le_mul_of_one_le_right hc.le (one_le_exp (mul_nonneg hβ_pos.le ht))
  have hM_id : c + (κ / √(8 * β)) * M = M := by
    have h := div_mul_cancel₀ c h1θ_pos.ne'; dsimp only [M]; linarith
  exact (add_le_add hc_le hpam_le).trans_eq (by linear_combination exp (β * t) * hM_id)

/-- Nontrivial positive supersolution witness: for $c > 0$ and $\kappa > 0$, the non-constant
first-Picard profile $m(t) = c + \frac{\kappa c \sqrt{t}}{\sqrt{2\pi}}$ satisfies
$m(t) \le c + (\mathcal{J}_\kappa m)(t)$ for all $t \ge 0$. -/
theorem exists_pamMomentVolterra_supersolution_pos {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Ici 0) ∧ (∀ t ≥ 0, 0 < m t) ∧ m 1 ≠ m 0 ∧
      ∀ t ≥ 0, m t ≤ c + pamMomentVolterra κ m t := by
  let m : ℝ → ℝ := fun t ↦ c + κ * c * √t / √(2 * π)
  have hm_cont : ContinuousOn m (Ici 0) := Continuous.continuousOn (by fun_prop)
  refine ⟨m, hm_cont, fun t _ ↦ add_pos_of_pos_of_nonneg hc (by positivity), ?_, fun t ht ↦ ?_⟩
  · dsimp only [m]; rw [sqrt_one, sqrt_zero, mul_one, mul_zero, zero_div, add_zero]
    linarith [show 0 < κ * c / √(2 * π) by positivity]
  · have hmono : pamMomentVolterra κ (fun _ ↦ c) t ≤ pamMomentVolterra κ m t :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrableOn_pam_kernel_mul continuousOn_const t)
          (integrableOn_pam_kernel_mul hm_cont t) measurableSet_Ioc fun r _ ↦
            div_le_div_of_nonneg_right
              (by dsimp only [m]; linarith [show 0 ≤ κ * c * √r / √(2 * π) by positivity])
              (sqrt_nonneg _)) hκ.le
    rw [pamMomentVolterra_const κ c ht] at hmono; dsimp only [m]; linarith

end PAMIntermittency

end ProbabilityTheory
