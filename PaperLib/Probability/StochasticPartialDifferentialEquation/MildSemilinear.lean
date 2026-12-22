module

public import Mathlib.Probability.Process.Adapted
public import TauCeti.Analysis.Semigroups.Identity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Probability.Process.Progressive

/-!
# Semilinear Mild Stochastic Evolution Equations and Da Prato–Zabczyk Contraction Theory

Pathwise mild semilinear evolution equations
$u(t) = S(t) x_0 + \int_0^t S_{\mathbb{R}}(t - s) F(s, u(s))\,\mathrm{d}s + (z(t) - S(t) z(0))$
on real Banach spaces $X$ driven by strongly continuous semigroups $(S(t))_{t \ge 0}$ and
continuous additive perturbations $z : \mathbb{R}_{\ge 0} \to X$.

## Main declarations

* `ProbabilityTheory.mildSemilinearPicard`, `ProbabilityTheory.IsMildSemilinearSolution`: mild
  Duhamel Picard operator and mild semilinear solution predicate on Banach spaces.
* `ProbabilityTheory.isMildSemilinearSolution_zero_drift`,
  `ProbabilityTheory.isMildSemilinearSolution_stateIndependent_drift`,
  `ProbabilityTheory.not_exists_isMildSemilinearSolution_sq`: Duhamel compatibility and Riccati
  blowup obstruction.
* `ProbabilityTheory.norm_sub_le_of_isMildSemilinearSolution`,
  `ProbabilityTheory.sSup_norm_sub_le_of_isMildSemilinearSolution`,
  `ProbabilityTheory.IsMildSemilinearSolution.unique`: Grönwall–Duhamel stability and uniqueness.
* `ProbabilityTheory.mildSemilinearIter`, `ProbabilityTheory.mildSemilinearSolution`,
  `ProbabilityTheory.existsUnique_isMildSemilinearSolution`,
  `ProbabilityTheory.mildSemilinearSolution_add`: Picard–Bielecki well-posedness and cocycle law.
* `ProbabilityTheory.stronglyAdapted_mildSemilinearSolution`,
  `ProbabilityTheory.memLp_sSup_norm_mildSemilinearSolution`: strong filtration adaptedness and
  $L^p$ maximal moment bounds on $[0, T]$.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real TauCeti.Semigroups TopologicalSpace
open scoped NNReal ENNReal Topology

section Definition
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The mild Duhamel Picard operator $\mathcal{T}_{S, F, x_0, z}$ sending
$u : \mathbb{R}_{\ge 0} \to X$ to
$t \mapsto S(t) x_0 + \int_0^t S_{\mathbb{R}}(t - s) F(s, u(s))\,\mathrm{d}s
+ (z(t) - S(t) z(0))$. -/
noncomputable def mildSemilinearPicard (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X)
    (x₀ : X) (z u : ℝ≥0 → X) (t : ℝ≥0) : X :=
  S t x₀ + (∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal))) +
    (z t - S t (z 0))

/-- Function-level definitional formula for `ProbabilityTheory.mildSemilinearPicard`. -/
lemma mildSemilinearPicard_def (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X) (x₀ : X)
    (z u : ℝ≥0 → X) : mildSemilinearPicard S F x₀ z u = fun t ↦ S t x₀ +
      (∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal))) +
      (z t - S t (z 0)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.mildSemilinearPicard` at time $t \ge 0$. -/
@[simp, grind =] lemma mildSemilinearPicard_apply (S : StronglyContinuousSemigroup X)
    (F : ℝ≥0 → X → X) (x₀ : X) (z u : ℝ≥0 → X) (t : ℝ≥0) :
    mildSemilinearPicard S F x₀ z u t = S t x₀ +
      (∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal))) +
      (z t - S t (z 0)) := rfl

/-- At $t = 0$, the mild Duhamel Picard operator evaluates unconditionally to the initial datum
$x_0$. -/
lemma mildSemilinearPicard_zero (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X)
    (x₀ : X) (z u : ℝ≥0 → X) : mildSemilinearPicard S F x₀ z u 0 = x₀ := by
  simp [mildSemilinearPicard_apply]

/-- When $z(0) = 0$, $\mathcal{T}_{S, F, x_0, z}(u)(t) =
S(t) x_0 + \int_0^t S_{\mathbb{R}}(t - s) F(s, u(s))\,\mathrm{d}s + z(t)$. -/
lemma mildSemilinearPicard_of_apply_zero_eq_zero (S : StronglyContinuousSemigroup X)
    (F : ℝ≥0 → X → X) (x₀ : X) {z : ℝ≥0 → X} (hz : z 0 = 0) (u : ℝ≥0 → X) (t : ℝ≥0) :
    mildSemilinearPicard S F x₀ z u t = S t x₀ +
      (∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal))) +
      z t := by simp [mildSemilinearPicard_apply, hz]

/-- A trajectory $u : \mathbb{R}_{\ge 0} \to X$ is a mild semilinear solution for $(S, F, x_0, z)$
if $u$ is continuous on $\mathbb{R}_{\ge 0}$ and $u(t) = \mathcal{T}_{S, F, x_0, z}(u)(t)$ for all
$t \ge 0$. -/
def IsMildSemilinearSolution (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X) (x₀ : X)
    (z u : ℝ≥0 → X) : Prop :=
  Continuous u ∧ ∀ t : ℝ≥0, u t = mildSemilinearPicard S F x₀ z u t

/-- Characterization of `ProbabilityTheory.IsMildSemilinearSolution` as continuity together with
the pointwise mild fixed-point equation. -/
@[simp, grind =] lemma isMildSemilinearSolution_iff {S : StronglyContinuousSemigroup X}
    {F : ℝ≥0 → X → X} {x₀ : X} {z u : ℝ≥0 → X} : IsMildSemilinearSolution S F x₀ z u ↔
      Continuous u ∧ ∀ t : ℝ≥0, u t = mildSemilinearPicard S F x₀ z u t := Iff.rfl

namespace IsMildSemilinearSolution
variable {S : StronglyContinuousSemigroup X} {F : ℝ≥0 → X → X} {x₀ : X} {z u : ℝ≥0 → X}

/-- Every mild semilinear solution is continuous on $\mathbb{R}_{\ge 0}$. -/
protected lemma continuous (hu : IsMildSemilinearSolution S F x₀ z u) : Continuous u := hu.1

/-- A mild semilinear solution satisfies the mild Duhamel fixed-point identity at every time
$t \ge 0$. -/
protected lemma eq_at (hu : IsMildSemilinearSolution S F x₀ z u) (t : ℝ≥0) :
    u t = mildSemilinearPicard S F x₀ z u t := hu.2 t

/-- Every mild semilinear solution evaluates to the initial datum $x_0$ at $t = 0$. -/
protected lemma apply_zero (hu : IsMildSemilinearSolution S F x₀ z u) : u 0 = x₀ := by
  simpa using hu.eq_at 0

/-- Congruence of `IsMildSemilinearSolution` under pointwise equality of data and trajectory. -/
lemma congr {F' : ℝ≥0 → X → X} {z' u' : ℝ≥0 → X} (hu : IsMildSemilinearSolution S F x₀ z u)
    (hF : ∀ t x, F t x = F' t x) (hz : ∀ t, z t = z' t) (huu' : ∀ t, u t = u' t) :
    IsMildSemilinearSolution S F' x₀ z' u' := by
  have hueq : u = u' := funext huu'; subst hueq
  exact ⟨hu.continuous, fun t ↦ by simpa [mildSemilinearPicard_apply, hF, hz] using hu.eq_at t⟩

end IsMildSemilinearSolution
section CompleteSpace
variable [CompleteSpace X]
private lemma continuous_orbit_nnreal (S : StronglyContinuousSemigroup X) (x : X) :
    Continuous (fun t : ℝ≥0 ↦ S t x) :=
  ((S.continuous_realOperator_apply x).comp NNReal.continuous_coe).congr fun t ↦ by
    simp [S.realOperator_coe]

private lemma continuous_duhamel_integral (S : StronglyContinuousSemigroup X) {g : ℝ≥0 → X}
    (hg : Continuous g) : Continuous (fun t : ℝ≥0 ↦
      ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (g s.toNNReal)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (continuousOn_univ.mp <| S.continuousOn_realOperator_apply
      ((NNReal.continuous_coe.comp continuous_fst).sub continuous_snd).continuousOn
      (hg.comp (continuous_real_toNNReal.comp continuous_snd)).continuousOn)
    NNReal.continuous_coe

/-- On a Banach space $X$, $\mathcal{T}_{S, F, x_0, z}(u)$ is continuous on $\mathbb{R}_{\ge 0}$
whenever $(t, x) \mapsto F(t, x)$, $z$, and $u$ are continuous. -/
theorem continuous_mildSemilinearPicard (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X}
    (hF : Continuous (Function.uncurry F)) (x₀ : X) {z u : ℝ≥0 → X} (hz : Continuous z)
    (hu : Continuous u) : Continuous (mildSemilinearPicard S F x₀ z u) :=
  ((continuous_orbit_nnreal S x₀).add
    (continuous_duhamel_integral S (hF.comp (continuous_id.prodMk hu)))).add
    (hz.sub (continuous_orbit_nnreal S (z 0)))

end CompleteSpace
end Definition

section DuhamelAndBlowup
section NormedSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- State-independent Duhamel characterization: for any forcing $f : \mathbb{R}_{\ge 0} \to X$ and
zero perturbation $z \equiv 0$, $u$ solves $(S, (t, \_) \mapsto f(t), x_0, 0)$ if and only if $u$ is
continuous and $u(t) = S(t) x_0 + \int_0^t S_{\mathbb{R}}(t - s) f(s)\,\mathrm{d}s$. -/
theorem isMildSemilinearSolution_stateIndependent_drift_iff {S : StronglyContinuousSemigroup X}
    {f : ℝ≥0 → X} {x₀ : X} {u : ℝ≥0 → X} :
    IsMildSemilinearSolution S (fun t _ ↦ f t) x₀ 0 u ↔ Continuous u ∧
      ∀ t : ℝ≥0, u t = S t x₀ +
        ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (f s.toNNReal) := by
  simp [isMildSemilinearSolution_iff, mildSemilinearPicard_apply]

end NormedSpace
section BanachSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Zero-drift specialization: for $F \equiv 0$ and continuous $z : \mathbb{R}_{\ge 0} \to X$,
$u$ solves $(S, 0, x_0, z)$ if and only if $u = (t \mapsto S(t) x_0 + (z(t) - S(t) z(0)))$. -/
theorem isMildSemilinearSolution_zero_drift {S : StronglyContinuousSemigroup X} {x₀ : X}
    {z u : ℝ≥0 → X} (hz : Continuous z) :
    IsMildSemilinearSolution S 0 x₀ z u ↔ u = fun t ↦ S t x₀ + (z t - S t (z 0)) := by
  refine ⟨fun hu ↦ funext fun t ↦ by simpa [mildSemilinearPicard_apply] using hu.eq_at t, ?_⟩
  rintro rfl
  exact ⟨(continuous_orbit_nnreal S x₀).add (hz.sub (continuous_orbit_nnreal S (z 0))),
    fun t ↦ by simp [mildSemilinearPicard_apply]⟩

/-- State-independent forcing specialization under continuity of $f$: when
$f : \mathbb{R}_{\ge 0} \to X$ is continuous and $z \equiv 0$, $u$ solves
$(S, (t, \_) \mapsto f(t), x_0, 0)$ if and only if $u$ equals Duhamel's inhomogeneous
variation-of-constants formula
$t \mapsto S(t) x_0 + \int_0^t S_{\mathbb{R}}(t - s) f(s)\,\mathrm{d}s$. -/
theorem isMildSemilinearSolution_stateIndependent_drift {S : StronglyContinuousSemigroup X}
    {f : ℝ≥0 → X} (hf : Continuous f) {x₀ : X} {u : ℝ≥0 → X} :
    IsMildSemilinearSolution S (fun t _ ↦ f t) x₀ 0 u ↔ u = fun t ↦ S t x₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (f s.toNNReal) := by
  rw [isMildSemilinearSolution_stateIndependent_drift_iff]
  exact ⟨fun ⟨_, h⟩ ↦ funext h, fun h ↦ h ▸
    ⟨(continuous_orbit_nnreal S x₀).add (continuous_duhamel_integral S hf), fun _ ↦ rfl⟩⟩

end BanachSpace

/-- Superlinear Riccati blowup obstruction: on $X = \mathbb{R}$ with $S = \mathrm{id}_{\mathbb{R}}$,
quadratic drift $F(t, x) = x^2$, initial datum $x_0 = 1$, and zero perturbation $z \equiv 0$, no
global mild semilinear solution $u : \mathbb{R}_{\ge 0} \to \mathbb{R}$ exists. -/
theorem not_exists_isMildSemilinearSolution_sq : ¬ ∃ u : ℝ≥0 → ℝ,
    IsMildSemilinearSolution (StronglyContinuousSemigroup.id ℝ) (fun _ x ↦ x ^ 2) 1 0 u := by
  rintro ⟨u, hu⟩
  let U : ℝ → ℝ := fun t ↦ 1 + ∫ s in (0 : ℝ)..t, u s.toNNReal ^ 2
  have hu_sq : Continuous (fun s : ℝ ↦ u s.toNNReal ^ 2) :=
    (hu.continuous.comp continuous_real_toNNReal).pow 2
  have hU_eq : ∀ t : ℝ≥0, U (t : ℝ) = u t := fun t ↦ by
    simpa [U, mildSemilinearPicard_apply, StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.id_apply_apply] using (hu.eq_at t).symm
  have hU_ge : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ U t := fun t ht ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, u s.toNNReal ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    dsimp [U]; linarith
  have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r ↦ -(U r)⁻¹) 1 t := by
    rw [uIcc_of_le zero_le_one]; intro t ht
    have hUt : 0 < U t := lt_of_lt_of_le zero_lt_one (hU_ge t ht)
    have h0 : HasDerivAt U (u t.toNNReal ^ 2) t := by
      simpa [U] using ((hu_sq.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add 1
    rw [← show U t = u t.toNNReal by simpa [Real.coe_toNNReal t ht.1] using hU_eq t.toNNReal] at h0
    have hneg := (h0.inv hUt.ne').neg
    rwa [show -(-(U t ^ 2) / U t ^ 2) = 1 by field_simp [hUt.ne']] at hneg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (intervalIntegrable_const (μ := volume))
  have hG0 : -(U 0)⁻¹ = -1 := by simp [U]
  have hint1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  exact neg_ne_zero.mpr (inv_ne_zero (lt_of_lt_of_le zero_lt_one
    (hU_ge 1 ⟨zero_le_one, le_rfl⟩)).ne') (by linarith [hftc, hint1, hG0])

/-- Non-vacuity positive witness on $\mathbb{R}$: for $S = \mathrm{id}_{\mathbb{R}}$, linear drift
$F(t, x) = x$, $x_0 = 2$, and $z(t) = t$, $u(t) = 3 e^t - 1$ is a mild semilinear solution. -/
theorem isMildSemilinearSolution_exp_witness :
    IsMildSemilinearSolution (StronglyContinuousSemigroup.id ℝ) (fun _ x ↦ x) 2
      (fun t : ℝ≥0 ↦ (t : ℝ)) (fun t : ℝ≥0 ↦ 3 * Real.exp (t : ℝ) - 1) := by
  refine ⟨by fun_prop, fun t ↦ ?_⟩
  have hcongr : ∫ s in (0 : ℝ)..(t : ℝ),
      (StronglyContinuousSemigroup.id ℝ).realOperator ((t : ℝ) - s)
        (3 * Real.exp (s.toNNReal : ℝ) - 1) = ∫ s in (0 : ℝ)..(t : ℝ), (3 * Real.exp s - 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le t.coe_nonneg] at hs
    rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply_apply,
      Real.coe_toNNReal s hs.1]
  have hP : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
      HasDerivAt (fun r ↦ 3 * Real.exp r - r) (3 * Real.exp s - 1) s := fun s _ ↦
    ((Real.hasDerivAt_exp s).const_mul 3 |>.congr_deriv (by ring)).sub (hasDerivAt_id s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP
    ((by fun_prop : Continuous fun s : ℝ ↦ 3 * Real.exp s - 1).intervalIntegrable 0 (t : ℝ))
  simp only [Real.exp_zero, mul_one, sub_zero] at hftc; rw [mildSemilinearPicard_apply, hcongr]
  simp only [StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply, NNReal.coe_zero]
  linarith

/-- Non-tautology negative witness on $\mathbb{R}$: the constant trajectory $u(t) \equiv 2$ is not a
mild semilinear solution for $S = \mathrm{id}_{\mathbb{R}}$, $F(t, x) = x$, $x_0 = 2$, and
$z(t) = t$. -/
theorem not_isMildSemilinearSolution_const_witness :
    ¬ IsMildSemilinearSolution (StronglyContinuousSemigroup.id ℝ) (fun _ x ↦ x) 2
      (fun t : ℝ≥0 ↦ (t : ℝ)) (fun _ : ℝ≥0 ↦ 2) := by
  intro hu; have h1 := hu.eq_at 1
  simp only [mildSemilinearPicard_apply, StronglyContinuousSemigroup.realOperator_def,
    StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply, NNReal.coe_one,
    NNReal.coe_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1; norm_num at h1

end DuhamelAndBlowup

section Stability
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
private lemma duhamel_integrand_continuous (S : StronglyContinuousSemigroup X) {g : ℝ≥0 → X}
    (hg : Continuous g) (r : ℝ) : Continuous (fun s : ℝ ↦ S.realOperator (r - s) (g s.toNNReal)) :=
  continuousOn_univ.mp <| S.continuousOn_realOperator_apply
    (continuous_const.sub continuous_id).continuousOn
    (hg.comp continuous_real_toNNReal).continuousOn

private lemma norm_duhamel_sub_same_drift_le {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hS : S.HasGrowthBound ω M) {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F))
    {L : ℝ} (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) {u₁ u₂ : ℝ≥0 → X}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) {r T : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    ‖(∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F s.toNNReal (u₁ s.toNNReal))) -
        ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F s.toNNReal (u₂ s.toNNReal))‖ ≤
      M * L * Real.exp (max ω 0 * T) * ∫ s in (0 : ℝ)..r, ‖u₁ s.toNNReal - u₂ s.toNNReal‖ := by
  have hFu₁ : Continuous (fun s : ℝ≥0 ↦ F s (u₁ s)) := hF.comp (continuous_id.prodMk hu₁)
  have hFu₂ : Continuous (fun s : ℝ≥0 ↦ F s (u₂ s)) := hF.comp (continuous_id.prodMk hu₂)
  have hi1 := (duhamel_integrand_continuous S hFu₁ r).intervalIntegrable (μ := volume) 0 r
  have hi2 := (duhamel_integrand_continuous S hFu₂ r).intervalIntegrable (μ := volume) 0 r
  have hφ_cont : Continuous (fun s : ℝ ↦ ‖u₁ s.toNNReal - u₂ s.toNNReal‖) :=
    ((hu₁.comp continuous_real_toNNReal).sub (hu₂.comp continuous_real_toNNReal)).norm
  rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hr0).trans
    (intervalIntegral.integral_mono_on hr0
      (((duhamel_integrand_continuous S hFu₁ r).sub
        (duhamel_integrand_continuous S hFu₂ r)).norm.intervalIntegrable 0 r)
      ((hφ_cont.const_mul _).intervalIntegrable 0 r) fun s hs ↦ ?_)
  rw [← map_sub]
  exact ((S.realOperator (r - s)).le_opNorm _).trans
    ((mul_le_mul (hS.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2)
      (by linarith [hs.1, hrT])) (hF_lip s.toNNReal _ _) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hS.one_le) (Real.exp_nonneg _))).trans_eq (by ring))

/-- Quantitative Grönwall–Duhamel stability across initial data, drifts, and additive
perturbations on $[0, T]$ under growth bound $(\omega, M)$, state-$L$-Lipschitz $F_1$, and
$z_1(0) = z_2(0) = 0$. -/
theorem norm_sub_le_of_isMildSemilinearSolution {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hS : S.HasGrowthBound ω M) {F₁ F₂ : ℝ≥0 → X → X} (hF₁ : Continuous (Function.uncurry F₁))
    (hF₂ : Continuous (Function.uncurry F₂)) {L : ℝ} (hL : 0 ≤ L)
    (hF₁_lip : ∀ t x y, ‖F₁ t x - F₁ t y‖ ≤ L * ‖x - y‖) {x₁ x₂ : X} {z₁ z₂ u₁ u₂ : ℝ≥0 → X}
    (hz₁ : Continuous z₁) (hz₂ : Continuous z₂) (hz₁0 : z₁ 0 = 0) (hz₂0 : z₂ 0 = 0)
    (hu₁ : IsMildSemilinearSolution S F₁ x₁ z₁ u₁) (hu₂ : IsMildSemilinearSolution S F₂ x₂ z₂ u₂)
    {T t : ℝ≥0} (ht : t ≤ T) :
    ‖u₁ t - u₂ t‖ ≤ (M * Real.exp (max ω 0 * (T : ℝ)) * ‖x₁ - x₂‖ +
      sSup ((fun s : ℝ≥0 ↦ ‖z₁ s - z₂ s‖) '' Icc 0 T) + M * Real.exp (max ω 0 * (T : ℝ)) *
        ∫ s in (0 : ℝ)..(T : ℝ), ‖F₁ s.toNNReal (u₂ s.toNNReal) - F₂ s.toNNReal (u₂ s.toNNReal)‖) *
      Real.exp (M * L * Real.exp (max ω 0 * (T : ℝ)) * (t : ℝ)) := by
  let K : ℝ := M * Real.exp (max ω 0 * (T : ℝ))
  have hM_nn : 0 ≤ M := zero_le_one.trans hS.one_le
  have hK_nn : 0 ≤ K := mul_nonneg hM_nn (Real.exp_nonneg _)
  let znorm : ℝ≥0 → ℝ := fun s ↦ ‖z₁ s - z₂ s‖
  have hznorm_bdd : BddAbove (znorm '' Icc 0 T) := (isCompact_Icc.image (hz₁.sub hz₂).norm).bddAbove
  let fdiff : ℝ → ℝ := fun s ↦ ‖F₁ s.toNNReal (u₂ s.toNNReal) - F₂ s.toNNReal (u₂ s.toNNReal)‖
  have hF₁u₂ : Continuous fun s : ℝ≥0 ↦ F₁ s (u₂ s) :=
    hF₁.comp (continuous_id.prodMk hu₂.continuous)
  have hF₂u₂ : Continuous fun s : ℝ≥0 ↦ F₂ s (u₂ s) :=
    hF₂.comp (continuous_id.prodMk hu₂.continuous)
  have hfdiff_cont : Continuous fdiff :=
    ((hF₁u₂.comp continuous_real_toNNReal).sub (hF₂u₂.comp continuous_real_toNNReal)).norm
  let α : ℝ := K * ‖x₁ - x₂‖ + sSup (znorm '' Icc 0 T) + K * ∫ s in (0 : ℝ)..(T : ℝ), fdiff s
  let β : ℝ := M * L * Real.exp (max ω 0 * (T : ℝ))
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg hM_nn hL) (Real.exp_nonneg _)
  let φ : ℝ → ℝ := fun r ↦ ‖u₁ r.toNNReal - u₂ r.toNNReal‖
  have hφ_cont : Continuous φ := ((hu₁.continuous.comp continuous_real_toNNReal).sub
    (hu₂.continuous.comp continuous_real_toNNReal)).norm
  have hφ_le : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), φ r ≤ α + β * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr; let r₀ : ℝ≥0 := r.toNNReal
    have hr₀_coe : (r₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hr₀_le : r₀ ≤ T := NNReal.coe_le_coe.mp (hr₀_coe.le.trans hr.2)
    have h1 := hu₁.eq_at r₀; have h2 := hu₂.eq_at r₀
    rw [mildSemilinearPicard_of_apply_zero_eq_zero S F₁ x₁ hz₁0 u₁ r₀, hr₀_coe] at h1
    rw [mildSemilinearPicard_of_apply_zero_eq_zero S F₂ x₂ hz₂0 u₂ r₀, hr₀_coe] at h2
    have hdecomp : u₁ r₀ - u₂ r₀ = S r₀ (x₁ - x₂) + (z₁ r₀ - z₂ r₀) +
        ((∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F₁ s.toNNReal (u₁ s.toNNReal))) -
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F₁ s.toNNReal (u₂ s.toNNReal))) +
        ((∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F₁ s.toNNReal (u₂ s.toNNReal))) -
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F₂ s.toNNReal (u₂ s.toNNReal))) := by
      rw [h1, h2, map_sub]; abel
    have hnorm_x : ‖S r₀ (x₁ - x₂)‖ ≤ K * ‖x₁ - x₂‖ := by
      rw [← S.realOperator_coe r₀]
      exact ((S.realOperator (r₀ : ℝ)).le_opNorm (x₁ - x₂)).trans (mul_le_mul_of_nonneg_right
        (hS.norm_le_mul_exp_max_zero_mul_of_le r₀.coe_nonneg (NNReal.coe_le_coe.mpr hr₀_le))
        (norm_nonneg _))
    have hnorm_z : ‖z₁ r₀ - z₂ r₀‖ ≤ sSup (znorm '' Icc 0 T) :=
      le_csSup hznorm_bdd (mem_image_of_mem znorm ⟨by positivity, hr₀_le⟩)
    have hnorm_lip := norm_duhamel_sub_same_drift_le hS hF₁ hF₁_lip hu₁.continuous
      hu₂.continuous hr.1 hr.2
    have hi1 := (duhamel_integrand_continuous S hF₁u₂ r).intervalIntegrable (μ := volume) 0 r
    have hi2 := (duhamel_integrand_continuous S hF₂u₂ r).intervalIntegrable (μ := volume) 0 r
    have hnorm_drift :
        ‖(∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F₁ s.toNNReal (u₂ s.toNNReal))) -
        ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F₂ s.toNNReal (u₂ s.toNNReal))‖ ≤
        K * ∫ s in (0 : ℝ)..(T : ℝ), fdiff s := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
        ((intervalIntegral.integral_mono_on hr.1
          (((duhamel_integrand_continuous S hF₁u₂ r).sub
            (duhamel_integrand_continuous S hF₂u₂ r)).norm.intervalIntegrable 0 r)
          ((hfdiff_cont.const_mul K).intervalIntegrable 0 r) fun s hs ↦ ?_).trans ?_)
      · dsimp only [Pi.sub_apply]; rw [← map_sub]
        exact ((S.realOperator (r - s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (hS.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2) (by linarith [hs.1, hr.2]))
          (norm_nonneg _))
      · rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hfdiff_cont.intervalIntegrable 0 (T : ℝ))) hK_nn
    have htri := (congrArg norm hdecomp).le.trans ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))
    dsimp [φ, r₀, α, β] at htri hnorm_lip ⊢
    linarith [htri, hnorm_x, hnorm_z, hnorm_lip, hnorm_drift]
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa [φ, α, β, K, znorm, fdiff] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hβ_nn
      (ae_restrict_of_forall_mem measurableSet_Icc hφ_le) ht_mem (hφ_le (t : ℝ) ht_mem)

/-- `LipschitzWith` specialization of `norm_sub_le_of_isMildSemilinearSolution`. -/
theorem _root_.LipschitzWith.norm_sub_le_of_isMildSemilinearSolution
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hS : S.HasGrowthBound ω M) {F₁ F₂ : ℝ≥0 → X → X}
    (hF₁ : Continuous (Function.uncurry F₁)) (hF₂ : Continuous (Function.uncurry F₂)) {L : ℝ≥0}
    (hF₁_lip : ∀ t, LipschitzWith L (F₁ t)) {x₁ x₂ : X} {z₁ z₂ u₁ u₂ : ℝ≥0 → X}
    (hz₁ : Continuous z₁) (hz₂ : Continuous z₂) (hz₁0 : z₁ 0 = 0) (hz₂0 : z₂ 0 = 0)
    (hu₁ : IsMildSemilinearSolution S F₁ x₁ z₁ u₁) (hu₂ : IsMildSemilinearSolution S F₂ x₂ z₂ u₂)
    {T t : ℝ≥0} (ht : t ≤ T) :
    ‖u₁ t - u₂ t‖ ≤ (M * Real.exp (max ω 0 * (T : ℝ)) * ‖x₁ - x₂‖ +
      sSup ((fun s : ℝ≥0 ↦ ‖z₁ s - z₂ s‖) '' Icc 0 T) + M * Real.exp (max ω 0 * (T : ℝ)) *
        ∫ s in (0 : ℝ)..(T : ℝ), ‖F₁ s.toNNReal (u₂ s.toNNReal) - F₂ s.toNNReal (u₂ s.toNNReal)‖) *
      Real.exp (M * (L : ℝ) * Real.exp (max ω 0 * (T : ℝ)) * (t : ℝ)) :=
  ProbabilityTheory.norm_sub_le_of_isMildSemilinearSolution hS hF₁ hF₂ L.coe_nonneg
    (fun t ↦ (hF₁_lip t).norm_sub_le) hz₁ hz₂ hz₁0 hz₂0 hu₁ hu₂ ht

/-- Joint data-to-solution supremum Lipschitz stability on $[0, T]$ for mild semilinear solutions
with common drift $F$. -/
theorem sSup_norm_sub_le_of_isMildSemilinearSolution {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hS : S.HasGrowthBound ω M) {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) {x₁ x₂ : X}
    {z₁ z₂ u₁ u₂ : ℝ≥0 → X} (hz₁ : Continuous z₁) (hz₂ : Continuous z₂) (hz₁0 : z₁ 0 = 0)
    (hz₂0 : z₂ 0 = 0) (hu₁ : IsMildSemilinearSolution S F x₁ z₁ u₁)
    (hu₂ : IsMildSemilinearSolution S F x₂ z₂ u₂) (T : ℝ≥0) :
    sSup ((fun t : ℝ≥0 ↦ ‖u₁ t - u₂ t‖) '' Icc 0 T) ≤
      Real.exp (M * L * Real.exp (max ω 0 * (T : ℝ)) * (T : ℝ)) *
        (M * Real.exp (max ω 0 * (T : ℝ)) * ‖x₁ - x₂‖ +
          sSup ((fun t : ℝ≥0 ↦ ‖z₁ t - z₂ t‖) '' Icc 0 T)) := by
  refine csSup_le ((nonempty_Icc.mpr (by positivity)).image _) ?_; rintro _ ⟨t, ht, rfl⟩
  have hpt := norm_sub_le_of_isMildSemilinearSolution hS hF hF hL hF_lip hz₁ hz₂ hz₁0 hz₂0
    hu₁ hu₂ ht.2
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, mul_zero, add_zero] at hpt
  have hM_nn : 0 ≤ M := zero_le_one.trans hS.one_le
  have hexp_le : Real.exp (M * L * Real.exp (max ω 0 * (T : ℝ)) * (t : ℝ)) ≤
      Real.exp (M * L * Real.exp (max ω 0 * (T : ℝ)) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2)
      (mul_nonneg (mul_nonneg hM_nn hL) (Real.exp_nonneg _)))
  have hznorm_nn : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖z₁ s - z₂ s‖) '' Icc 0 T) :=
    (norm_nonneg (z₁ 0 - z₂ 0)).trans (le_csSup ((isCompact_Icc.image (hz₁.sub hz₂).norm).bddAbove)
      (mem_image_of_mem _ ⟨le_rfl, by positivity⟩))
  exact hpt.trans ((mul_le_mul_of_nonneg_left hexp_le (add_nonneg
    (mul_nonneg (mul_nonneg hM_nn (Real.exp_nonneg _)) (norm_nonneg _)) hznorm_nn)).trans_eq
      (mul_comm _ _))

/-- `LipschitzWith` specialization of `sSup_norm_sub_le_of_isMildSemilinearSolution`. -/
theorem _root_.LipschitzWith.sSup_norm_sub_le_of_isMildSemilinearSolution
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hS : S.HasGrowthBound ω M) {F : ℝ≥0 → X → X}
    (hF : Continuous (Function.uncurry F)) {L : ℝ≥0} (hF_lip : ∀ t, LipschitzWith L (F t))
    {x₁ x₂ : X} {z₁ z₂ u₁ u₂ : ℝ≥0 → X} (hz₁ : Continuous z₁) (hz₂ : Continuous z₂)
    (hz₁0 : z₁ 0 = 0) (hz₂0 : z₂ 0 = 0) (hu₁ : IsMildSemilinearSolution S F x₁ z₁ u₁)
    (hu₂ : IsMildSemilinearSolution S F x₂ z₂ u₂) (T : ℝ≥0) :
    sSup ((fun t : ℝ≥0 ↦ ‖u₁ t - u₂ t‖) '' Icc 0 T) ≤
      Real.exp (M * (L : ℝ) * Real.exp (max ω 0 * (T : ℝ)) * (T : ℝ)) *
        (M * Real.exp (max ω 0 * (T : ℝ)) * ‖x₁ - x₂‖ +
          sSup ((fun t : ℝ≥0 ↦ ‖z₁ t - z₂ t‖) '' Icc 0 T)) :=
  ProbabilityTheory.sSup_norm_sub_le_of_isMildSemilinearSolution hS hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) hz₁ hz₂ hz₁0 hz₂0 hu₁ hu₂ T

/-- Global uniqueness of mild semilinear solutions on $\mathbb{R}_{\ge 0}$ under a jointly
continuous state-Lipschitz drift $F$ (without continuity or $z(0) = 0$ assumptions on $z$). -/
theorem IsMildSemilinearSolution.unique {S : StronglyContinuousSemigroup X} {F : ℝ≥0 → X → X}
    (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) {x₀ : X} {z u₁ u₂ : ℝ≥0 → X}
    (hu₁ : IsMildSemilinearSolution S F x₀ z u₁) (hu₂ : IsMildSemilinearSolution S F x₀ z u₂) :
    u₁ = u₂ := by
  obtain ⟨ω, M, hS⟩ := S.existsGrowthBound; ext t
  let β : ℝ := M * L * Real.exp (max ω 0 * (t : ℝ))
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (zero_le_one.trans hS.one_le) hL) (Real.exp_nonneg _)
  let φ : ℝ → ℝ := fun r ↦ ‖u₁ r.toNNReal - u₂ r.toNNReal‖
  have hφ_cont : Continuous φ := ((hu₁.continuous.comp continuous_real_toNNReal).sub
    (hu₂.continuous.comp continuous_real_toNNReal)).norm
  have hφ_le : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), φ r ≤ 0 + β * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr; have h1 := hu₁.eq_at r.toNNReal; have h2 := hu₂.eq_at r.toNNReal
    rw [mildSemilinearPicard_apply, Real.coe_toNNReal r hr.1] at h1 h2
    have halg : u₁ r.toNNReal - u₂ r.toNNReal =
        (∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F s.toNNReal (u₁ s.toNNReal))) -
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F s.toNNReal (u₂ s.toNNReal)) := by
      rw [h1, h2]; abel
    rw [zero_add]; dsimp [φ]; rw [halg]
    exact norm_duhamel_sub_same_drift_le hS hF hF_lip hu₁.continuous hu₂.continuous hr.1 hr.2
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) := ⟨t.coe_nonneg, le_rfl⟩
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hβ_nn
    (ae_restrict_of_forall_mem measurableSet_Icc hφ_le) ht_mem (hφ_le (t : ℝ) ht_mem)
  simp only [φ, Real.toNNReal_coe, zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- `LipschitzWith` specialization of `IsMildSemilinearSolution.unique`. -/
theorem _root_.LipschitzWith.unique_isMildSemilinearSolution {S : StronglyContinuousSemigroup X}
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ≥0}
    (hF_lip : ∀ t, LipschitzWith L (F t)) {x₀ : X} {z u₁ u₂ : ℝ≥0 → X}
    (hu₁ : IsMildSemilinearSolution S F x₀ z u₁) (hu₂ : IsMildSemilinearSolution S F x₀ z u₂) :
    u₁ = u₂ :=
  hu₁.unique hF L.coe_nonneg (fun t ↦ (hF_lip t).norm_sub_le) hu₂

end Stability

section WellPosedness
section IterDefs
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Picard iteration sequence for the mild semilinear evolution equation:
$u^{(0)}(t) = S(t) x_0 + (z(t) - S(t) z(0))$ and
$u^{(k+1)} = \mathcal{T}_{S, F, x_0, z}(u^{(k)})$. -/
noncomputable def mildSemilinearIter (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X)
    (x₀ : X) (z : ℝ≥0 → X) : ℕ → ℝ≥0 → X
  | 0 => fun t ↦ S t x₀ + (z t - S t (z 0))
  | k + 1 => mildSemilinearPicard S F x₀ z (mildSemilinearIter S F x₀ z k)

/-- Recursive definitional formula for `ProbabilityTheory.mildSemilinearIter`. -/
lemma mildSemilinearIter_def (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X) (x₀ : X)
    (z : ℝ≥0 → X) : mildSemilinearIter S F x₀ z = Nat.rec (fun t ↦ S t x₀ + (z t - S t (z 0)))
      (fun _ uk ↦ mildSemilinearPicard S F x₀ z uk) := by
  ext k t; induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [mildSemilinearIter, funext ih]

/-- Base iterate $u^{(0)}(t) = S(t) x_0 + (z(t) - S(t) z(0))$ of
`ProbabilityTheory.mildSemilinearIter`. -/
@[simp, grind =] lemma mildSemilinearIter_zero (S : StronglyContinuousSemigroup X)
    (F : ℝ≥0 → X → X) (x₀ : X) (z : ℝ≥0 → X) (t : ℝ≥0) :
    mildSemilinearIter S F x₀ z 0 t = S t x₀ + (z t - S t (z 0)) := rfl

/-- Inductive step $u^{(k+1)} = \mathcal{T}_{S, F, x_0, z}(u^{(k)})$ of
`ProbabilityTheory.mildSemilinearIter`. -/
@[simp, grind =] lemma mildSemilinearIter_succ (S : StronglyContinuousSemigroup X)
    (F : ℝ≥0 → X → X) (x₀ : X) (z : ℝ≥0 → X) (k : ℕ) : mildSemilinearIter S F x₀ z (k + 1) =
      mildSemilinearPicard S F x₀ z (mildSemilinearIter S F x₀ z k) := rfl

/-- Every Picard iterate evaluates to the initial datum $x_0$ at $t = 0$. -/
@[simp, grind =] lemma mildSemilinearIter_apply_zero (S : StronglyContinuousSemigroup X)
    (F : ℝ≥0 → X → X) (x₀ : X) (z : ℝ≥0 → X) (k : ℕ) :
    mildSemilinearIter S F x₀ z k 0 = x₀ := by cases k <;> simp

/-- Canonical mild semilinear solution trajectory $\Phi_{S, F}(x_0, z) : \mathbb{R}_{\ge 0} \to X$,
defined pointwise as the limit of `ProbabilityTheory.mildSemilinearIter`. -/
noncomputable def mildSemilinearSolution (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X)
    (x₀ : X) (z : ℝ≥0 → X) (t : ℝ≥0) : X :=
  limUnder atTop (fun k ↦ mildSemilinearIter S F x₀ z k t)

/-- Function-level definitional formula for `ProbabilityTheory.mildSemilinearSolution` as the
pointwise limit of Picard iterates. -/
lemma mildSemilinearSolution_def (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X) (x₀ : X)
    (z : ℝ≥0 → X) : mildSemilinearSolution S F x₀ z =
      fun t ↦ limUnder atTop (fun k ↦ mildSemilinearIter S F x₀ z k t) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.mildSemilinearSolution` at time $t \ge 0$. -/
lemma mildSemilinearSolution_apply (S : StronglyContinuousSemigroup X) (F : ℝ≥0 → X → X) (x₀ : X)
    (z : ℝ≥0 → X) (t : ℝ≥0) : mildSemilinearSolution S F x₀ z t =
      limUnder atTop (fun k ↦ mildSemilinearIter S F x₀ z k t) := rfl

/-- At $t = 0$, `ProbabilityTheory.mildSemilinearSolution` evaluates to the initial datum
$x_0$. -/
@[simp, grind =] lemma mildSemilinearSolution_apply_zero (S : StronglyContinuousSemigroup X)
    (F : ℝ≥0 → X → X) (x₀ : X) (z : ℝ≥0 → X) : mildSemilinearSolution S F x₀ z 0 = x₀ := by
  simpa [mildSemilinearSolution_apply] using
    (tendsto_const_nhds (x := x₀) (f := atTop (α := ℕ))).limUnder_eq

end IterDefs
section BanachWellPosedness
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
private lemma continuous_mildSemilinearIter (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X}
    (hF : Continuous (Function.uncurry F)) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z) :
    ∀ k : ℕ, Continuous (mildSemilinearIter S F x₀ z k)
  | 0 => (continuous_orbit_nnreal S x₀).add (hz.sub (continuous_orbit_nnreal S (z 0)))
  | k + 1 => continuous_mildSemilinearPicard S hF x₀ hz
      (continuous_mildSemilinearIter S hF x₀ hz k)

/-- On every compact horizon $[0, T]$, the Picard iterates `ProbabilityTheory.mildSemilinearIter`
converge uniformly to `ProbabilityTheory.mildSemilinearSolution`. -/
theorem tendstoUniformlyOn_mildSemilinearIter (S : StronglyContinuousSemigroup X)
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z)
    (T : ℝ≥0) : TendstoUniformlyOn (mildSemilinearIter S F x₀ z)
      (mildSemilinearSolution S F x₀ z) atTop (Icc (0 : ℝ≥0) T) := by
  obtain ⟨ω, M, hS⟩ := S.existsGrowthBound
  let β : ℝ := M * L * Real.exp (max ω 0 * (T : ℝ))
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (zero_le_one.trans hS.one_le) hL) (Real.exp_nonneg _)
  let g₀ : ℝ≥0 → ℝ := fun t ↦ Real.exp (-(β + 1) * (t : ℝ)) *
    ‖mildSemilinearIter S F x₀ z 1 t - mildSemilinearIter S F x₀ z 0 t‖
  have hg₀_cont : Continuous g₀ := (Real.continuous_exp.comp
    (continuous_const.mul NNReal.continuous_coe)).mul ((continuous_mildSemilinearIter S hF x₀ hz 1
      ).sub (continuous_mildSemilinearIter S hF x₀ hz 0)).norm
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by positivity)) hg₀_cont.continuousOn with
    ⟨s₀, -, hmax⟩
  set B : ℝ := g₀ s₀; have hB_nn : 0 ≤ B := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let r : ℝ := β / (β + 1); have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by linarith : 0 < β + 1)).mpr (by linarith)
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T, Real.exp (-(β + 1) * (t : ℝ)) *
      ‖mildSemilinearIter S F x₀ z (k + 1) t - mildSemilinearIter S F x₀ z k t‖ ≤ B * r ^ k := by
    intro k; induction k with
    | zero => intro t ht; rw [pow_zero, mul_one]; exact hmax ht
    | succ k ih =>
      intro t ht; have hlam_pos : 0 < β + 1 := by linarith
      have halg : mildSemilinearIter S F x₀ z (k + 2) t - mildSemilinearIter S F x₀ z (k + 1) t =
          (∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
              (F s.toNNReal (mildSemilinearIter S F x₀ z (k + 1) s.toNNReal))) -
            ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
              (F s.toNNReal (mildSemilinearIter S F x₀ z k s.toNNReal)) := by
        rw [mildSemilinearIter_succ, mildSemilinearIter_succ,
          mildSemilinearPicard_apply, mildSemilinearPicard_apply]; abel
      have hstep_int := norm_duhamel_sub_same_drift_le hS hF hF_lip
        (continuous_mildSemilinearIter S hF x₀ hz (k + 1))
        (continuous_mildSemilinearIter S hF x₀ hz k) t.coe_nonneg (NNReal.coe_le_coe.mpr ht.2)
      rw [← halg] at hstep_int
      have hφ_cont : Continuous (fun s : ℝ ↦ ‖mildSemilinearIter S F x₀ z (k + 1) s.toNNReal -
          mildSemilinearIter S F x₀ z k s.toNNReal‖) :=
        (((continuous_mildSemilinearIter S hF x₀ hz (k + 1)).comp continuous_real_toNNReal).sub
          ((continuous_mildSemilinearIter S hF x₀ hz k).comp continuous_real_toNNReal)).norm
      have hint_le : ∫ s in (0 : ℝ)..(t : ℝ), ‖mildSemilinearIter S F x₀ z (k + 1) s.toNNReal -
          mildSemilinearIter S F x₀ z k s.toNNReal‖ ≤
          (B * r ^ k) * ((Real.exp ((β + 1) * (t : ℝ)) - 1) / (β + 1)) := by
        refine (intervalIntegral.integral_mono_on t.coe_nonneg
          (hφ_cont.intervalIntegrable 0 (t : ℝ))
          ((by fun_prop : Continuous fun s : ℝ ↦
            (B * r ^ k) * Real.exp ((β + 1) * s)).intervalIntegrable 0 (t : ℝ))
          fun s hs ↦ ?_).trans_eq ?_
        · have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
          have hih := mul_le_mul_of_nonneg_right (ih s.toNNReal ⟨by positivity, NNReal.coe_le_coe.mp
            (hs_coe.le.trans (hs.2.trans (NNReal.coe_le_coe.mpr ht.2)))⟩)
            (Real.exp_nonneg ((β + 1) * s))
          rw [hs_coe] at hih
          have hexp_c : Real.exp (-(β + 1) * s) * Real.exp ((β + 1) * s) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          let d := ‖mildSemilinearIter S F x₀ z (k + 1) s.toNNReal -
            mildSemilinearIter S F x₀ z k s.toNNReal‖
          linear_combination (norm := linarith) hih - d * hexp_c
        · rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hlam_pos.ne', integral_exp]
          simp only [mul_zero, Real.exp_zero, smul_eq_mul]; field_simp [hlam_pos.ne']
      have hmul_w := mul_le_mul_of_nonneg_left
        (hstep_int.trans (mul_le_mul_of_nonneg_left hint_le hβ_nn))
        (Real.exp_nonneg (-(β + 1) * (t : ℝ)))
      have hexp_prod : Real.exp (-(β + 1) * (t : ℝ)) * Real.exp ((β + 1) * (t : ℝ)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have h_one_sub : Real.exp (-(β + 1) * (t : ℝ)) * (Real.exp ((β + 1) * (t : ℝ)) - 1) ≤ 1 := by
        nlinarith [hexp_prod, Real.exp_nonneg (-(β + 1) * (t : ℝ))]
      calc Real.exp (-(β + 1) * (t : ℝ)) *
            ‖mildSemilinearIter S F x₀ z (k + 2) t - mildSemilinearIter S F x₀ z (k + 1) t‖
          ≤ (r * (B * r ^ k)) *
              (Real.exp (-(β + 1) * (t : ℝ)) * (Real.exp ((β + 1) * (t : ℝ)) - 1)) := by
            refine hmul_w.trans_eq ?_; dsimp only [β, r]; field_simp [hlam_pos.ne']
        _ ≤ (r * (B * r ^ k)) * 1 := mul_le_mul_of_nonneg_left h_one_sub (by positivity)
        _ = B * r ^ (k + 1) := by rw [pow_succ]; ring
  let C : ℝ := Real.exp ((β + 1) * (T : ℝ)) * B
  have hdist_step : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (mildSemilinearIter S F x₀ z k t) (mildSemilinearIter S F x₀ z (k + 1) t) ≤
        C * r ^ k := fun k t ht ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hstep k t ht) (Real.exp_nonneg ((β + 1) * (T : ℝ)))
    have hexp_ge : 1 ≤ Real.exp ((β + 1) * (T : ℝ)) * Real.exp (-(β + 1) * (t : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [NNReal.coe_le_coe.mpr ht.2])
    rw [dist_comm, dist_eq_norm]
    exact (le_mul_of_one_le_left (norm_nonneg _) hexp_ge).trans
      ((by ring : _ = Real.exp ((β + 1) * (T : ℝ)) * _).le.trans (h1.trans_eq (by ring)))
  have hpt : ∀ t ∈ Icc (0 : ℝ≥0) T, Tendsto (fun k ↦ mildSemilinearIter S F x₀ z k t) atTop
      (𝓝 (mildSemilinearSolution S F x₀ z t)) := fun t ht ↦
    (cauchySeq_of_le_geometric r C hr_lt (fun k ↦ hdist_step k t ht)).tendsto_limUnder
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hlim0 : Tendsto (fun k : ℕ ↦ C * r ^ k / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C).div_const (1 - r)
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with k hk t ht
  rw [dist_comm]; exact (dist_le_of_le_geometric_of_tendsto r C hr_lt (fun j ↦ hdist_step j t ht)
    (hpt t ht) k).trans_lt hk

/-- `LipschitzWith` specialization of `tendstoUniformlyOn_mildSemilinearIter`. -/
theorem _root_.LipschitzWith.tendstoUniformlyOn_mildSemilinearIter
    (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F))
    {L : ℝ≥0} (hF_lip : ∀ t, LipschitzWith L (F t)) (x₀ : X) {z : ℝ≥0 → X}
    (hz : Continuous z) (T : ℝ≥0) : TendstoUniformlyOn (mildSemilinearIter S F x₀ z)
      (mildSemilinearSolution S F x₀ z) atTop (Icc (0 : ℝ≥0) T) :=
  ProbabilityTheory.tendstoUniformlyOn_mildSemilinearIter S hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) x₀ hz T

/-- Global existence of mild semilinear solutions on Banach spaces under jointly continuous
state-Lipschitz drift $F$ and continuous perturbation $z$. -/
theorem isMildSemilinearSolution_mildSemilinearSolution (S : StronglyContinuousSemigroup X)
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z) :
    IsMildSemilinearSolution S F x₀ z (mildSemilinearSolution S F x₀ z) := by
  obtain ⟨ω, M, hS⟩ := S.existsGrowthBound
  have hu_cont : Continuous (mildSemilinearSolution S F x₀ z) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((tendstoUniformlyOn_mildSemilinearIter S hF hL hF_lip x₀ hz (t + 1)).continuousOn
        (Frequently.of_forall fun k ↦
          (continuous_mildSemilinearIter S hF x₀ hz k).continuousOn)).continuousAt
        (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun _ hs ↦ ⟨by positivity, le_of_lt hs⟩)
  refine ⟨hu_cont, fun t ↦ ?_⟩
  have hunif := tendstoUniformlyOn_mildSemilinearIter S hF hL hF_lip x₀ hz t
  have hpt_t := hunif.tendsto_at (x := t) ⟨by positivity, le_rfl⟩
  let β : ℝ := M * L * Real.exp (max ω 0 * (t : ℝ))
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (zero_le_one.trans hS.one_le) hL) (Real.exp_nonneg _)
  have hint_conv : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
      (F s.toNNReal (mildSemilinearIter S F x₀ z k s.toNNReal))) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s)
        (F s.toNNReal (mildSemilinearSolution S F x₀ z s.toNNReal)))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpos : 0 < (β + 1) * ((t : ℝ) + 1) := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε / ((β + 1) * ((t : ℝ) + 1))) (div_pos hε hpos)] with k hk
    rw [dist_eq_norm]
    have hstep := norm_duhamel_sub_same_drift_le hS hF hF_lip
      (continuous_mildSemilinearIter S hF x₀ hz k) hu_cont t.coe_nonneg le_rfl
    have hφ_cont : Continuous (fun s : ℝ ↦
        ‖mildSemilinearIter S F x₀ z k s.toNNReal - mildSemilinearSolution S F x₀ z s.toNNReal‖) :=
      (((continuous_mildSemilinearIter S hF x₀ hz k).comp continuous_real_toNNReal).sub
        (hu_cont.comp continuous_real_toNNReal)).norm
    have hint_le : ∫ s in (0 : ℝ)..(t : ℝ),
        ‖mildSemilinearIter S F x₀ z k s.toNNReal - mildSemilinearSolution S F x₀ z s.toNNReal‖ ≤
        (ε / ((β + 1) * ((t : ℝ) + 1))) * (t : ℝ) := by
      refine (intervalIntegral.integral_mono_on t.coe_nonneg (hφ_cont.intervalIntegrable 0 (t : ℝ))
        (intervalIntegrable_const (μ := volume) (c := ε / ((β + 1) * ((t : ℝ) + 1))))
        fun s hs ↦ ?_).trans_eq (by simp; ring)
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (hk s.toNNReal ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩).le
    have hnum : β * (t : ℝ) < (β + 1) * ((t : ℝ) + 1) := by nlinarith [t.coe_nonneg, hβ_nn]
    exact (hstep.trans (mul_le_mul_of_nonneg_left hint_le hβ_nn)).trans_lt <|
      ((by ring : β * ((ε / ((β + 1) * ((t : ℝ) + 1))) * (t : ℝ)) =
        ε * ((β * (t : ℝ)) / ((β + 1) * ((t : ℝ) + 1)))).le.trans_lt
        (mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr hnum) hε)).trans_eq (mul_one ε)
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hpt_t)
    ((tendsto_const_nhds.add hint_conv).add tendsto_const_nhds)

/-- `LipschitzWith` specialization of `isMildSemilinearSolution_mildSemilinearSolution`. -/
theorem _root_.LipschitzWith.isMildSemilinearSolution_mildSemilinearSolution
    (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F))
    {L : ℝ≥0} (hF_lip : ∀ t, LipschitzWith L (F t)) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z) :
    IsMildSemilinearSolution S F x₀ z (mildSemilinearSolution S F x₀ z) :=
  ProbabilityTheory.isMildSemilinearSolution_mildSemilinearSolution S hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) x₀ hz

/-- Any mild semilinear solution for $(S, F, x_0, z)$ with jointly continuous state-Lipschitz drift
$F$ and continuous perturbation $z$ coincides with `ProbabilityTheory.mildSemilinearSolution`. -/
theorem eq_mildSemilinearSolution_of_isMildSemilinearSolution {S : StronglyContinuousSemigroup X}
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) {x₀ : X} {z u : ℝ≥0 → X} (hz : Continuous z)
    (hu : IsMildSemilinearSolution S F x₀ z u) : u = mildSemilinearSolution S F x₀ z :=
  hu.unique hF hL hF_lip (isMildSemilinearSolution_mildSemilinearSolution S hF hL hF_lip x₀ hz)

/-- `LipschitzWith` specialization of `eq_mildSemilinearSolution_of_isMildSemilinearSolution`. -/
theorem _root_.LipschitzWith.eq_mildSemilinearSolution_of_isMildSemilinearSolution
    {S : StronglyContinuousSemigroup X} {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F))
    {L : ℝ≥0} (hF_lip : ∀ t, LipschitzWith L (F t)) {x₀ : X} {z u : ℝ≥0 → X}
    (hz : Continuous z) (hu : IsMildSemilinearSolution S F x₀ z u) :
    u = mildSemilinearSolution S F x₀ z :=
  ProbabilityTheory.eq_mildSemilinearSolution_of_isMildSemilinearSolution hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) hz hu

/-- Global Picard–Bielecki existence and uniqueness for mild semilinear evolution equations on
Banach spaces. -/
theorem existsUnique_isMildSemilinearSolution (S : StronglyContinuousSemigroup X)
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z) :
    ∃! u : ℝ≥0 → X, IsMildSemilinearSolution S F x₀ z u :=
  ⟨mildSemilinearSolution S F x₀ z,
    isMildSemilinearSolution_mildSemilinearSolution S hF hL hF_lip x₀ hz,
    fun _ hu ↦ eq_mildSemilinearSolution_of_isMildSemilinearSolution hF hL hF_lip hz hu⟩

/-- `LipschitzWith` specialization of `existsUnique_isMildSemilinearSolution`. -/
theorem _root_.LipschitzWith.existsUnique_isMildSemilinearSolution
    (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F))
    {L : ℝ≥0} (hF_lip : ∀ t, LipschitzWith L (F t)) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z) :
    ∃! u : ℝ≥0 → X, IsMildSemilinearSolution S F x₀ z u :=
  ProbabilityTheory.existsUnique_isMildSemilinearSolution S hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) x₀ hz

/-- Mild cocycle semiflow law: $\Phi_{S, F}(x_0, z)(r + t) =
\Phi_{S, F_r}(\Phi_{S, F}(x_0, z)(r), \tilde{z}_r)(t)$ with $F_r(s, x) = F(r + s, x)$ and
mild-increment perturbation $\tilde{z}_r(s) = z(r + s) - S(s) z(r)$. -/
theorem mildSemilinearSolution_add (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X}
    (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z)
    (r t : ℝ≥0) : mildSemilinearSolution S F x₀ z (r + t) =
      mildSemilinearSolution S (fun s x ↦ F (r + s) x)
        (mildSemilinearSolution S F x₀ z r) (fun s ↦ z (r + s) - S s (z r)) t := by
  let u := mildSemilinearSolution S F x₀ z
  have hu : IsMildSemilinearSolution S F x₀ z u :=
    isMildSemilinearSolution_mildSemilinearSolution S hF hL hF_lip x₀ hz
  let Fr : ℝ≥0 → X → X := fun s x ↦ F (r + s) x
  have hFr_cont : Continuous (Function.uncurry Fr) :=
    hF.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  let zr : ℝ≥0 → X := fun s ↦ z (r + s) - S s (z r)
  have hzr_cont : Continuous zr :=
    (hz.comp (continuous_const.add continuous_id)).sub (continuous_orbit_nnreal S (z r))
  have hv_sol : IsMildSemilinearSolution S Fr (u r) zr (fun s ↦ u (r + s)) := by
    refine ⟨hu.continuous.comp (continuous_const.add continuous_id), fun s ↦ ?_⟩
    have h_rs := hu.eq_at (r + s); have h_r := hu.eq_at r
    rw [mildSemilinearPicard_apply] at h_rs h_r
    have hFu : Continuous (fun τ : ℝ≥0 ↦ F τ (u τ)) := hF.comp (continuous_id.prodMk hu.continuous)
    have hint_split := (intervalIntegral.integral_add_adjacent_intervals
      ((duhamel_integrand_continuous S hFu ((r + s : ℝ≥0) : ℝ)).intervalIntegrable
        (μ := volume) 0 (r : ℝ))
      ((duhamel_integrand_continuous S hFu ((r + s : ℝ≥0) : ℝ)).intervalIntegrable
        (μ := volume) (r : ℝ) ((r + s : ℝ≥0) : ℝ))).symm
    have hint_first : ∫ τ in (0 : ℝ)..(r : ℝ),
        S.realOperator (((r + s : ℝ≥0) : ℝ) - τ) (F τ.toNNReal (u τ.toNNReal)) =
        S s (∫ τ in (0 : ℝ)..(r : ℝ),
          S.realOperator ((r : ℝ) - τ) (F τ.toNNReal (u τ.toNNReal))) := by
      rw [← (S s).intervalIntegral_comp_comm
        ((duhamel_integrand_continuous S hFu (r : ℝ)).intervalIntegrable 0 (r : ℝ))]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le r.coe_nonneg] at hτ
      rw [show ((r + s : ℝ≥0) : ℝ) - τ = (s : ℝ) + ((r : ℝ) - τ) by push_cast; ring,
        S.realOperator_add_apply (s : ℝ) ((r : ℝ) - τ) s.coe_nonneg (sub_nonneg.mpr hτ.2),
        S.realOperator_coe]
    have hint_second : ∫ τ in (r : ℝ)..((r + s : ℝ≥0) : ℝ),
        S.realOperator (((r + s : ℝ≥0) : ℝ) - τ) (F τ.toNNReal (u τ.toNNReal)) =
        ∫ σ in (0 : ℝ)..(s : ℝ),
          S.realOperator ((s : ℝ) - σ) (Fr σ.toNNReal (u (r + σ.toNNReal))) := by
      have hshift := intervalIntegral.integral_comp_add_right
        (fun τ : ℝ ↦ S.realOperator (((r + s : ℝ≥0) : ℝ) - τ) (F τ.toNNReal (u τ.toNNReal)))
        (r : ℝ) (a := (0 : ℝ)) (b := (s : ℝ))
      simp only [zero_add,
        show (s : ℝ) + (r : ℝ) = ((r + s : ℝ≥0) : ℝ) by push_cast; ring] at hshift
      rw [← hshift]; refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le s.coe_nonneg] at hσ
      rw [show ((r + s : ℝ≥0) : ℝ) - (σ + (r : ℝ)) = (s : ℝ) - σ by push_cast; ring,
        Real.toNNReal_add hσ.1 r.coe_nonneg, Real.toNNReal_coe, add_comm]
    have hSr : S (r + s) x₀ = S s (S r x₀) := by rw [add_comm r s, S.map_add_apply]
    have hSz0 : S (r + s) (z 0) = S s (S r (z 0)) := by rw [add_comm r s, S.map_add_apply]
    dsimp only; rw [mildSemilinearPicard_of_apply_zero_eq_zero S Fr (u r) (by simp [zr]), h_rs,
      hint_split, hint_first, hint_second, hSr, hSz0, h_r]; simp only [zr, map_add, map_sub]; abel
  exact congrFun (eq_mildSemilinearSolution_of_isMildSemilinearSolution hFr_cont hL
    (fun s x y ↦ hF_lip (r + s) x y) hzr_cont hv_sol) t

/-- `LipschitzWith` specialization of `mildSemilinearSolution_add`. -/
theorem _root_.LipschitzWith.mildSemilinearSolution_add (S : StronglyContinuousSemigroup X)
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ≥0}
    (hF_lip : ∀ t, LipschitzWith L (F t)) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z)
    (r t : ℝ≥0) : mildSemilinearSolution S F x₀ z (r + t) = mildSemilinearSolution S
      (fun s x ↦ F (r + s) x) (mildSemilinearSolution S F x₀ z r) (fun s ↦ z (r + s) - S s (z r))
      t :=
  ProbabilityTheory.mildSemilinearSolution_add S hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) x₀ hz r t

end BanachWellPosedness
end WellPosedness

section AdaptedAndMoments
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
private lemma stronglyMeasurable_duhamel_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X}
    (hF : Continuous (Function.uncurry F)) {U : ℝ≥0 → Ω → X} (hU_adap : StronglyAdapted ℱ U)
    (hU_cont : ∀ ω, Continuous (fun s ↦ U s ω)) (t : ℝ≥0) : StronglyMeasurable[ℱ t] (fun ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (F s.toNNReal (U s.toNNReal ω))) := by
  let : MeasurableSpace Ω := ℱ t
  have hprog_U := hU_adap.isStronglyProgressive_of_isRightContinuous fun ω ↦
    (hU_cont ω).isRightContinuous
  have hmin : Measurable (fun p : ℝ × Ω ↦ min p.1.toNNReal t) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).min measurable_const
  have hsub : Measurable (fun p : ℝ × Ω ↦ (⟨min p.1.toNNReal t,
      mem_Iic.mpr (min_le_right _ _)⟩ : Iic t)) := hmin.subtype_mk
  have hF_joint := hF.comp_stronglyMeasurable (hmin.stronglyMeasurable.prodMk
    ((hprog_U t).comp_measurable (hsub.prodMk measurable_snd)))
  have hS_cont : Continuous (Function.uncurry fun (r : ℝ) (x : X) ↦ S.realOperator r x) :=
    continuousOn_univ.mp <| S.continuousOn_realOperator_apply continuous_fst.continuousOn
      continuous_snd.continuousOn
  have hSF_joint : StronglyMeasurable (fun p : ℝ × Ω ↦
      S.realOperator ((t : ℝ) - p.1) (F (min p.1.toNNReal t) (U (min p.1.toNNReal t) p.2))) :=
    hS_cont.comp_stronglyMeasurable
      ((measurable_const.sub measurable_fst).stronglyMeasurable.prodMk hF_joint)
  have hint_Ioc := @StronglyMeasurable.integral_prod_left' _ _ _ _ _
    (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) _ _ _ _ hSF_joint
  have heq : (fun ω : Ω ↦ ∫ s in Ioc (0 : ℝ) (t : ℝ),
        S.realOperator ((t : ℝ) - s) (F (min s.toNNReal t) (U (min s.toNNReal t) ω))) =
      (fun ω : Ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        S.realOperator ((t : ℝ) - s) (F s.toNNReal (U s.toNNReal ω))) := funext fun ω ↦ by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
  exact heq ▸ hint_Ioc

private lemma stronglyAdapted_mildSemilinearIter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X}
    (hF : Continuous (Function.uncurry F)) {ξ : Ω → X} (hξ : StronglyMeasurable[ℱ 0] ξ)
    {Z : ℝ≥0 → Ω → X} (hZ_adap : StronglyAdapted ℱ Z) (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω)) :
    ∀ k : ℕ, StronglyAdapted ℱ (fun t ω ↦ mildSemilinearIter S F (ξ ω) (fun s ↦ Z s ω) k t)
  | 0 => fun t ↦ (((S t).continuous.comp_stronglyMeasurable (hξ.mono (ℱ.mono (by positivity)))).add
      ((hZ_adap t).sub ((S t).continuous.comp_stronglyMeasurable
        ((hZ_adap 0).mono (ℱ.mono (by positivity))))))
  | k + 1 => fun t ↦ ((((S t).continuous.comp_stronglyMeasurable
      (hξ.mono (ℱ.mono (by positivity)))).add (stronglyMeasurable_duhamel_of_adapted S hF
        (stronglyAdapted_mildSemilinearIter S hF hξ hZ_adap hZ_cont k)
        (fun ω ↦ continuous_mildSemilinearIter S hF (ξ ω) (hZ_cont ω) k) t)).add ((hZ_adap t).sub
          ((S t).continuous.comp_stronglyMeasurable ((hZ_adap 0).mono (ℱ.mono (by positivity))))))

/-- Sample-path continuity of $t \mapsto \Phi_{S, F}(\xi(\omega), Z_\cdot(\omega))(t)$ whenever
each sample path $t \mapsto Z_t(\omega)$ is continuous. -/
theorem continuous_mildSemilinearSolution_samplePath (S : StronglyContinuousSemigroup X)
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) {Ω : Type*} (ξ : Ω → X) {Z : ℝ≥0 → Ω → X}
    (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω)) (ω : Ω) :
    Continuous (fun t ↦ mildSemilinearSolution S F (ξ ω) (fun s ↦ Z s ω) t) :=
  (isMildSemilinearSolution_mildSemilinearSolution S hF hL hF_lip (ξ ω) (hZ_cont ω)).continuous

/-- Strong filtration adaptedness of the mild semilinear solution process on a general real Banach
space $X$: if $\xi$ is strongly $\mathcal{F}_0$-measurable and $Z$ is strongly
$(\mathcal{F}_t)$-adapted with continuous sample paths, then
$(t, \omega) \mapsto \Phi_{S, F}(\xi(\omega), Z_\cdot(\omega))(t)$ is strongly
$(\mathcal{F}_t)$-adapted. -/
theorem stronglyAdapted_mildSemilinearSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (S : StronglyContinuousSemigroup X) {F : ℝ≥0 → X → X}
    (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) {ξ : Ω → X} (hξ : StronglyMeasurable[ℱ 0] ξ)
    {Z : ℝ≥0 → Ω → X} (hZ_adap : StronglyAdapted ℱ Z) (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω)) :
    StronglyAdapted ℱ (fun t ω ↦ mildSemilinearSolution S F (ξ ω) (fun s ↦ Z s ω) t) := by
  have hadap_iter := stronglyAdapted_mildSemilinearIter S hF hξ hZ_adap hZ_cont
  intro t; let : MeasurableSpace Ω := ℱ t
  exact stronglyMeasurable_of_tendsto atTop (fun k ↦ hadap_iter k t)
    (tendsto_pi_nhds.mpr fun ω ↦
      (tendstoUniformlyOn_mildSemilinearIter S hF hL hF_lip (ξ ω) (hZ_cont ω) t).tendsto_at
        ⟨by positivity, le_rfl⟩)

/-- `LipschitzWith` specialization of `stronglyAdapted_mildSemilinearSolution`. -/
theorem _root_.LipschitzWith.stronglyAdapted_mildSemilinearSolution {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (S : StronglyContinuousSemigroup X)
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ≥0}
    (hF_lip : ∀ t, LipschitzWith L (F t)) {ξ : Ω → X} (hξ : StronglyMeasurable[ℱ 0] ξ)
    {Z : ℝ≥0 → Ω → X} (hZ_adap : StronglyAdapted ℱ Z) (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω)) :
    StronglyAdapted ℱ (fun t ω ↦ mildSemilinearSolution S F (ξ ω) (fun s ↦ Z s ω) t) :=
  ProbabilityTheory.stronglyAdapted_mildSemilinearSolution S hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) hξ hZ_adap hZ_cont

/-- Pathwise compact-horizon supremum growth bound for `ProbabilityTheory.mildSemilinearSolution`
when $z(0) = 0$. -/
theorem sSup_norm_mildSemilinearSolution_le {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hS : S.HasGrowthBound ω M) {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) (x₀ : X) {z : ℝ≥0 → X}
    (hz : Continuous z) (hz0 : z 0 = 0) (T : ℝ≥0) :
    sSup ((fun t : ℝ≥0 ↦ ‖mildSemilinearSolution S F x₀ z t‖) '' Icc 0 T) ≤
      Real.exp (M * L * Real.exp (max ω 0 * (T : ℝ)) * (T : ℝ)) *
        (M * Real.exp (max ω 0 * (T : ℝ)) * ‖x₀‖ + sSup ((fun t : ℝ≥0 ↦ ‖z t‖) '' Icc 0 T) +
          M * Real.exp (max ω 0 * (T : ℝ)) * ∫ s in (0 : ℝ)..(T : ℝ), ‖F s.toNNReal 0‖) := by
  have hu₁ := isMildSemilinearSolution_mildSemilinearSolution S hF hL hF_lip x₀ hz
  have hu₂ : IsMildSemilinearSolution S 0 0 (fun _ : ℝ≥0 ↦ (0 : X)) (fun _ : ℝ≥0 ↦ (0 : X)) :=
    ⟨continuous_const, fun t ↦ by simp [mildSemilinearPicard_apply]⟩
  refine csSup_le ((nonempty_Icc.mpr (by positivity)).image _) ?_; rintro _ ⟨t, ht, rfl⟩
  have hpt := norm_sub_le_of_isMildSemilinearSolution hS hF continuous_const hL hF_lip
    hz continuous_const hz0 rfl hu₁ hu₂ ht.2
  simp only [Pi.zero_apply, sub_zero] at hpt
  have hM_nn : 0 ≤ M := zero_le_one.trans hS.one_le
  have hK_nn : 0 ≤ M * Real.exp (max ω 0 * (T : ℝ)) := mul_nonneg hM_nn (Real.exp_nonneg _)
  have hexp_le : Real.exp (M * L * Real.exp (max ω 0 * (T : ℝ)) * (t : ℝ)) ≤
      Real.exp (M * L * Real.exp (max ω 0 * (T : ℝ)) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2)
      (mul_nonneg (mul_nonneg hM_nn hL) (Real.exp_nonneg _)))
  have hznorm_nn : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖z s‖) '' Icc 0 T) :=
    (norm_nonneg (z 0)).trans (le_csSup ((isCompact_Icc.image hz.norm).bddAbove)
      (mem_image_of_mem _ ⟨le_rfl, by positivity⟩))
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(T : ℝ), ‖F s.toNNReal 0‖ :=
    intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦ norm_nonneg _
  exact hpt.trans ((mul_le_mul_of_nonneg_left hexp_le (add_nonneg (add_nonneg
    (mul_nonneg hK_nn (norm_nonneg _)) hznorm_nn) (mul_nonneg hK_nn hint_nn))).trans_eq
      (mul_comm _ _))

/-- `LipschitzWith` specialization of `sSup_norm_mildSemilinearSolution_le`. -/
theorem _root_.LipschitzWith.sSup_norm_mildSemilinearSolution_le {S : StronglyContinuousSemigroup X}
    {ω M : ℝ} (hS : S.HasGrowthBound ω M) {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F))
    {L : ℝ≥0} (hF_lip : ∀ t, LipschitzWith L (F t)) (x₀ : X) {z : ℝ≥0 → X} (hz : Continuous z)
    (hz0 : z 0 = 0) (T : ℝ≥0) :
    sSup ((fun t : ℝ≥0 ↦ ‖mildSemilinearSolution S F x₀ z t‖) '' Icc 0 T) ≤
      Real.exp (M * (L : ℝ) * Real.exp (max ω 0 * (T : ℝ)) * (T : ℝ)) *
        (M * Real.exp (max ω 0 * (T : ℝ)) * ‖x₀‖ + sSup ((fun t : ℝ≥0 ↦ ‖z t‖) '' Icc 0 T) +
          M * Real.exp (max ω 0 * (T : ℝ)) * ∫ s in (0 : ℝ)..(T : ℝ), ‖F s.toNNReal 0‖) :=
  ProbabilityTheory.sSup_norm_mildSemilinearSolution_le hS hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) x₀ hz hz0 T

/-- $L^p$ maximal moment bound on $[0, T]$ for mild semilinear SPDE solutions on a finite measure
space $(\Omega, \mathcal{F}, P)$ for any exponent $p \in [0, \infty]$: if $\xi$ is strongly
$\mathcal{F}_0$-measurable with $\xi \in L^p(\Omega; X)$, and $Z$ is strongly
$(\mathcal{F}_t)$-adapted with continuous sample paths starting at $0$ and maximal norm in
$L^p(\Omega; \mathbb{R})$, then $\omega \mapsto \sup_{t \in [0, T]} \Vert U_t(\omega) \Vert$
belongs to $L^p(\Omega; \mathbb{R})$. -/
theorem memLp_sSup_norm_mildSemilinearSolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {S : StronglyContinuousSemigroup X}
    {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F)) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ t x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖) {ξ : Ω → X}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ) {Z : ℝ≥0 → Ω → X} (hZ_adap : StronglyAdapted ℱ Z)
    (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω)) (hZ0 : ∀ ω, Z 0 ω = 0) (T : ℝ≥0) {p : ℝ≥0∞}
    (hξ_lp : MemLp ξ p P) (hZ_lp : MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Z t ω‖) '' Icc 0 T)) p P) :
    MemLp (fun ω ↦
      sSup ((fun t : ℝ≥0 ↦ ‖mildSemilinearSolution S F (ξ ω) (fun s ↦ Z s ω) t‖) '' Icc 0 T))
      p P := by
  obtain ⟨ω₀, M, hS⟩ := S.existsGrowthBound
  let U : ℝ≥0 → Ω → X := fun t ω ↦ mildSemilinearSolution S F (ξ ω) (fun s ↦ Z s ω) t
  have hU_adap := stronglyAdapted_mildSemilinearSolution S hF hL hF_lip hξ_meas hZ_adap hZ_cont
  have hU_norm_cont : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ ‖U t ω‖) := fun ω ↦
    (continuous_mildSemilinearSolution_samplePath S hF hL hF_lip ξ hZ_cont ω).norm
  have hsup_meas : Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖U t ω‖) '' Icc 0 T)) := by
    have hiSup : Measurable (⨆ t : Icc (0 : ℝ≥0) T, fun ω ↦ ENNReal.ofReal ‖U t.val ω‖) :=
      measurable_iSup_of_lowerSemicontinuous
        (fun t ↦ ((hU_adap t.val).mono (ℱ.le t.val)).norm.measurable.ennreal_ofReal)
        (fun ω ↦ (ENNReal.continuous_ofReal.comp
          ((hU_norm_cont ω).comp continuous_subtypeVal)).lowerSemicontinuous)
    have heq : (fun ω ↦ ((⨆ t : Icc (0 : ℝ≥0) T, fun ω ↦ ENNReal.ofReal ‖U t.val ω‖) ω).toReal) =
        fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖U t ω‖) '' Icc 0 T) := funext fun ω ↦ by
      obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by positivity))
        (hU_norm_cont ω).continuousOn
      have htop : (⨆ t : Icc (0 : ℝ≥0) T, ENNReal.ofReal ‖U t.val ω‖) = ENNReal.ofReal ‖U t₀ ω‖ :=
        le_antisymm (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (hmax t.property))
          (le_iSup (fun t : Icc (0 : ℝ≥0) T ↦ ENNReal.ofReal ‖U t.val ω‖) ⟨t₀, ht₀⟩)
      have hsSup : sSup ((fun t : ℝ≥0 ↦ ‖U t ω‖) '' Icc 0 T) = ‖U t₀ ω‖ :=
        le_antisymm (csSup_le ((nonempty_Icc.mpr (by positivity)).image _)
          (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht))
          (le_csSup (isCompact_Icc.image (hU_norm_cont ω)).bddAbove (mem_image_of_mem _ ht₀))
      rw [iSup_apply, htop, hsSup, ENNReal.toReal_ofReal (norm_nonneg _)]
    exact heq ▸ hiSup.ennreal_toReal
  let K : ℝ := M * Real.exp (max ω₀ 0 * (T : ℝ))
  let E : ℝ := Real.exp (M * L * Real.exp (max ω₀ 0 * (T : ℝ)) * (T : ℝ))
  let C₀ : ℝ := K * ∫ s in (0 : ℝ)..(T : ℝ), ‖F s.toNNReal 0‖
  have hdom_lp := (((hξ_lp.norm.const_mul K).add hZ_lp).add (memLp_const C₀)).const_mul E
  refine MemLp.mono' hdom_lp hsup_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hsup_nn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖U t ω‖) '' Icc 0 T) :=
    (norm_nonneg (U 0 ω)).trans (le_csSup ((isCompact_Icc.image (hU_norm_cont ω)).bddAbove)
      (mem_image_of_mem _ ⟨le_rfl, by positivity⟩))
  rw [Real.norm_of_nonneg hsup_nn]
  exact sSup_norm_mildSemilinearSolution_le hS hF hL hF_lip (ξ ω) (hZ_cont ω) (hZ0 ω) T

/-- `LipschitzWith` specialization of `memLp_sSup_norm_mildSemilinearSolution`. -/
theorem _root_.LipschitzWith.memLp_sSup_norm_mildSemilinearSolution {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {S : StronglyContinuousSemigroup X} {F : ℝ≥0 → X → X} (hF : Continuous (Function.uncurry F))
    {L : ℝ≥0} (hF_lip : ∀ t, LipschitzWith L (F t)) {ξ : Ω → X}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ) {Z : ℝ≥0 → Ω → X} (hZ_adap : StronglyAdapted ℱ Z)
    (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω)) (hZ0 : ∀ ω, Z 0 ω = 0) (T : ℝ≥0) {p : ℝ≥0∞}
    (hξ_lp : MemLp ξ p P) (hZ_lp : MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Z t ω‖) '' Icc 0 T)) p P) :
    MemLp (fun ω ↦
      sSup ((fun t : ℝ≥0 ↦ ‖mildSemilinearSolution S F (ξ ω) (fun s ↦ Z s ω) t‖) '' Icc 0 T))
      p P :=
  ProbabilityTheory.memLp_sSup_norm_mildSemilinearSolution hF L.coe_nonneg
    (fun t ↦ (hF_lip t).norm_sub_le) hξ_meas hZ_adap hZ_cont hZ0 T hξ_lp hZ_lp

end AdaptedAndMoments
end ProbabilityTheory
