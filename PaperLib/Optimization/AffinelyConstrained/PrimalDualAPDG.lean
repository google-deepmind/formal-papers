/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Accelerated Primal-Dual Gradient (APDG) Method for Affinely Constrained Optimization

Accelerated Primal-Dual Gradient (APDG) method of Kovalev, Gasnikov, and Richtárik for smooth
`μ`-strongly convex optimization under linear equality constraints `A x = 0` (`0 < μ ≤ L`,
`0 < μA ≤ LA`).

## Main declarations

* `Optimization.APDGConfig`, `Optimization.APDGConfig.IsAdmissible`, `Optimization.APDGState`,
  `Optimization.apdgInit`, `Optimization.apdgYM`, `Optimization.apdgXG`, `Optimization.apdgYG`,
  `Optimization.apdgStep`, `Optimization.apdgIter`, `Optimization.apdgIter_mem_submodule`.
* `Optimization.apdgCanonicalConfig`, `Optimization.apdgCanonicalConfig_isAdmissible`,
  `Optimization.apdgCanonicalConfig_theta_mem_Ico`,
  `Optimization.one_sub_apdgCanonicalConfig_theta_ge`.
* `Optimization.apdgLyapunov`, `Optimization.apdgLyapunov_eq_bregmanDivergence`,
  `Optimization.le_apdgLyapunov`, `Optimization.apdgLyapunov_coercive`,
  `Optimization.apdgLyapunov_coercive_bregmanDivergence`, `Optimization.apdgLyapunov_nonneg`,
  `Optimization.norm_sub_x_sq_le_apdgLyapunov`, `Optimization.norm_sub_y_sq_le_apdgLyapunov`.
* `Optimization.apdgLyapunov_step_le`, `Optimization.apdgLyapunov_iter_le`,
  `Optimization.apdgIter_accuracy_of_steps`, `Optimization.apdgCanonicalConfig_one`,
  `Optimization.apdg_real_quadratic_witness`.

## References

* Alexander Rogozin, Demyan Yarmoshik, Ksenia Kopylova, Alexander Gasnikov, *Decentralized
  Strongly-Convex Optimization with Affine Constraints: Primal and Dual Approaches*,
  arXiv:2207.04555 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Optimization

/-! ### APDG configuration and state -/

/-- Step-size, penalty, convex-combination, and momentum parameters for the APDG algorithm. -/
@[ext] structure APDGConfig where
  /-- Primal step size `\eta_x`. -/
  etaX : ℝ
  /-- Dual step size `\eta_y`. -/
  etaY : ℝ
  /-- Primal strong-convexity coupling parameter `\alpha_x`. -/
  alphaX : ℝ
  /-- Primal augmented-Lagrangian penalty parameter `\beta_x`. -/
  betaX : ℝ
  /-- Dual stabilization parameter `\beta_y`. -/
  betaY : ℝ
  /-- Primal Nesterov interpolation weight `\tau_x`. -/
  tauX : ℝ
  /-- Dual interpolation weight `\tau_y`. -/
  tauY : ℝ
  /-- Primal auxiliary extrapolation weight `\sigma_x`. -/
  sigmaX : ℝ
  /-- Dual auxiliary extrapolation weight `\sigma_y`. -/
  sigmaY : ℝ
  /-- Dual momentum and Lyapunov contraction factor `\theta`. -/
  theta : ℝ

namespace APDGConfig
/-- Admissibility conditions on `APDGConfig`: positive step/penalty parameters, weights in `(0, 1]`,
and momentum `theta ∈ (0, 1)`. -/
def IsAdmissible (c : APDGConfig) : Prop :=
  0 < c.etaX ∧ 0 < c.etaY ∧ 0 < c.alphaX ∧ 0 < c.betaX ∧ 0 < c.betaY ∧
    c.tauX ∈ Set.Ioc 0 1 ∧ c.tauY ∈ Set.Ioc 0 1 ∧ c.sigmaX ∈ Set.Ioc 0 1 ∧
    c.sigmaY ∈ Set.Ioc 0 1 ∧ c.theta ∈ Set.Ioo 0 1

/-- Definitional unfolding of `Optimization.APDGConfig.IsAdmissible`. -/
theorem isAdmissible_def (c : APDGConfig) : c.IsAdmissible =
    (0 < c.etaX ∧ 0 < c.etaY ∧ 0 < c.alphaX ∧ 0 < c.betaX ∧ 0 < c.betaY ∧
      c.tauX ∈ Set.Ioc 0 1 ∧ c.tauY ∈ Set.Ioc 0 1 ∧ c.sigmaX ∈ Set.Ioc 0 1 ∧
      c.sigmaY ∈ Set.Ioc 0 1 ∧ c.theta ∈ Set.Ioo 0 1) := rfl

/-- Componentwise characterization of `Optimization.APDGConfig.IsAdmissible`. -/
theorem isAdmissible_iff {c : APDGConfig} : c.IsAdmissible ↔
    0 < c.etaX ∧ 0 < c.etaY ∧ 0 < c.alphaX ∧ 0 < c.betaX ∧ 0 < c.betaY ∧
      c.tauX ∈ Set.Ioc 0 1 ∧ c.tauY ∈ Set.Ioc 0 1 ∧ c.sigmaX ∈ Set.Ioc 0 1 ∧
      c.sigmaY ∈ Set.Ioc 0 1 ∧ c.theta ∈ Set.Ioo 0 1 := Iff.rfl
end APDGConfig

/-- Primal-dual iterate state `(x^k, y^k, y^{k-1}, x_f^k, y_f^k)` of the APDG algorithm. -/
@[ext] structure APDGState (X Y : Type*) where
  /-- Current primal iterate `x^k`. -/
  x : X
  /-- Current dual iterate `y^k`. -/
  y : Y
  /-- Previous dual iterate `y^{k-1}`. -/
  yPrev : Y
  /-- Auxiliary primal extrapolation iterate `x_f^k`. -/
  xF : X
  /-- Auxiliary dual extrapolation iterate `y_f^k`. -/
  yF : Y

/-- Canonical APDG initialization `(x0, y0, y0, x0, y0)` from `(x0, y0)`. -/
def apdgInit {X Y : Type*} (x0 : X) (y0 : Y) : APDGState X Y := ⟨x0, y0, y0, x0, y0⟩

/-- Definitional formula for `Optimization.apdgInit`. -/
theorem apdgInit_def {X Y : Type*} (x0 : X) (y0 : Y) : apdgInit x0 y0 = ⟨x0, y0, y0, x0, y0⟩ := rfl

@[simp, grind =] theorem apdgInit_x {X Y : Type*} (x0 : X) (y0 : Y) : (apdgInit x0 y0).x = x0 := rfl

@[simp, grind =] theorem apdgInit_y {X Y : Type*} (x0 : X) (y0 : Y) : (apdgInit x0 y0).y = y0 := rfl

@[simp, grind =] theorem apdgInit_yPrev {X Y : Type*} (x0 : X) (y0 : Y) :
    (apdgInit x0 y0).yPrev = y0 := rfl

@[simp, grind =]
theorem apdgInit_xF {X Y : Type*} (x0 : X) (y0 : Y) : (apdgInit x0 y0).xF = x0 := rfl

@[simp, grind =]
theorem apdgInit_yF {X Y : Type*} (x0 : X) (y0 : Y) : (apdgInit x0 y0).yF = y0 := rfl

/-! ### APDG auxiliary points, one-step map, trajectory, and subspace invariance -/

section AuxX
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X]

/-- Primal Nesterov interpolation point `x_g^k = \tau_x x^k + (1 - \tau_x) x_f^k`. -/
def apdgXG (c : APDGConfig) (s : APDGState X Y) : X := c.tauX • s.x + (1 - c.tauX) • s.xF

/-- Definitional formula for `Optimization.apdgXG`. -/
theorem apdgXG_def (c : APDGConfig) (s : APDGState X Y) :
    apdgXG c s = c.tauX • s.x + (1 - c.tauX) • s.xF := rfl

@[simp, grind =] theorem apdgXG_apply (c : APDGConfig) (s : APDGState X Y) :
    apdgXG c s = c.tauX • s.x + (1 - c.tauX) • s.xF := rfl
end AuxX

section AuxY
variable {X Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Dual momentum extrapolation point `y_m^k = y^k + \theta (y^k - y^{k-1})`. -/
def apdgYM (c : APDGConfig) (s : APDGState X Y) : Y := s.y + c.theta • (s.y - s.yPrev)

/-- Definitional formula for `Optimization.apdgYM`. -/
theorem apdgYM_def (c : APDGConfig) (s : APDGState X Y) :
    apdgYM c s = s.y + c.theta • (s.y - s.yPrev) := rfl

@[simp, grind =] theorem apdgYM_apply (c : APDGConfig) (s : APDGState X Y) :
    apdgYM c s = s.y + c.theta • (s.y - s.yPrev) := rfl

/-- Dual interpolation point `y_g^k = \tau_y y^k + (1 - \tau_y) y_f^k`. -/
def apdgYG (c : APDGConfig) (s : APDGState X Y) : Y := c.tauY • s.y + (1 - c.tauY) • s.yF

/-- Definitional formula for `Optimization.apdgYG`. -/
theorem apdgYG_def (c : APDGConfig) (s : APDGState X Y) :
    apdgYG c s = c.tauY • s.y + (1 - c.tauY) • s.yF := rfl

@[simp, grind =] theorem apdgYG_apply (c : APDGConfig) (s : APDGState X Y) :
    apdgYG c s = c.tauY • s.y + (1 - c.tauY) • s.yF := rfl
end AuxY

section StepAndIter
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Single primal-dual iteration step of the APDG algorithm. -/
def apdgStep (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X) (s : APDGState X Y) :
    APDGState X Y :=
  let yM := apdgYM c s; let xG := apdgXG c s; let yG := apdgYG c s
  let xNext := s.x + (c.etaX * c.alphaX) • (xG - s.x) - (c.etaX * c.betaX) • AT (A s.x) -
    c.etaX • (g xG + AT yM)
  let yNext := s.y - (c.etaY * c.betaY) • A (AT s.y + g xG) + c.etaY • A xNext
  ⟨xNext, yNext, s.y, xG + c.sigmaX • (xNext - s.x), yG + c.sigmaY • (yNext - s.y)⟩

/-- Definitional unfolding of `Optimization.apdgStep`. -/
theorem apdgStep_def (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X)
    (s : APDGState X Y) : apdgStep c g A AT s =
      let yM := apdgYM c s; let xG := apdgXG c s; let yG := apdgYG c s
      let xNext := s.x + (c.etaX * c.alphaX) • (xG - s.x) - (c.etaX * c.betaX) • AT (A s.x) -
        c.etaX • (g xG + AT yM)
      let yNext := s.y - (c.etaY * c.betaY) • A (AT s.y + g xG) + c.etaY • A xNext
      ⟨xNext, yNext, s.y, xG + c.sigmaX • (xNext - s.x), yG + c.sigmaY • (yNext - s.y)⟩ := rfl

private lemma apdgStep_x (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X)
    (s : APDGState X Y) : (apdgStep c g A AT s).x = s.x + (c.etaX * c.alphaX) • (apdgXG c s - s.x) -
      (c.etaX * c.betaX) • AT (A s.x) - c.etaX • (g (apdgXG c s) + AT (apdgYM c s)) := rfl

private lemma apdgStep_y (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X)
    (s : APDGState X Y) : (apdgStep c g A AT s).y = s.y -
      (c.etaY * c.betaY) • A (AT s.y + g (apdgXG c s)) + c.etaY • A (apdgStep c g A AT s).x := rfl

@[simp, grind =] theorem apdgStep_yPrev (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y)
    (AT : Y →ₗ[ℝ] X) (s : APDGState X Y) : (apdgStep c g A AT s).yPrev = s.y := rfl

private lemma apdgStep_xF (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X)
    (s : APDGState X Y) : (apdgStep c g A AT s).xF =
      apdgXG c s + c.sigmaX • ((apdgStep c g A AT s).x - s.x) := rfl

private lemma apdgStep_yF (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X)
    (s : APDGState X Y) : (apdgStep c g A AT s).yF =
      apdgYG c s + c.sigmaY • ((apdgStep c g A AT s).y - s.y) := rfl

/-- Full `ℕ`-indexed trajectory of the APDG algorithm starting at `apdgInit x0 y0`. -/
def apdgIter (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X) (x0 : X) (y0 : Y) :
    ℕ → APDGState X Y := Nat.rec (apdgInit x0 y0) (fun _ s ↦ apdgStep c g A AT s)

/-- Definitional formula for `Optimization.apdgIter`. -/
theorem apdgIter_def (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X) (x0 : X)
    (y0 : Y) : apdgIter c g A AT x0 y0 =
      Nat.rec (apdgInit x0 y0) (fun _ s ↦ apdgStep c g A AT s) := rfl

@[simp, grind =] theorem apdgIter_zero (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y)
    (AT : Y →ₗ[ℝ] X) (x0 : X) (y0 : Y) : apdgIter c g A AT x0 y0 0 = apdgInit x0 y0 := rfl

@[simp, grind =] theorem apdgIter_succ (c : APDGConfig) (g : X → X) (A : X →ₗ[ℝ] Y)
    (AT : Y →ₗ[ℝ] X) (x0 : X) (y0 : Y) (k : ℕ) :
    apdgIter c g A AT x0 y0 (k + 1) = apdgStep c g A AT (apdgIter c g A AT x0 y0 k) := rfl

/-- One-step subspace invariance of the dual iterates in `S ≥ LinearMap.range A`. -/
theorem apdgStep_mem_submodule (c : APDGConfig) (g : X → X) {A : X →ₗ[ℝ] Y} (AT : Y →ₗ[ℝ] X)
    {S : Submodule ℝ Y} (hrange : LinearMap.range A ≤ S) {s : APDGState X Y} (hy : s.y ∈ S)
    (hyF : s.yF ∈ S) : (apdgStep c g A AT s).y ∈ S ∧ (apdgStep c g A AT s).yPrev ∈ S ∧
      (apdgStep c g A AT s).yF ∈ S := by
  have hyNext : (apdgStep c g A AT s).y ∈ S := by
    rw [apdgStep_y]; exact S.add_mem
      (S.sub_mem hy (S.smul_mem _ (hrange (LinearMap.mem_range_self A _))))
      (S.smul_mem _ (hrange (LinearMap.mem_range_self A _)))
  refine ⟨hyNext, hy, ?_⟩; rw [apdgStep_yF, apdgYG_def]
  exact S.add_mem (S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hyF))
    (S.smul_mem _ (S.sub_mem hyNext hy))

/-- Global subspace invariance along `apdgIter` whenever `LinearMap.range A ≤ S` and `y0 ∈ S`. -/
theorem apdgIter_mem_submodule (c : APDGConfig) (g : X → X) {A : X →ₗ[ℝ] Y} (AT : Y →ₗ[ℝ] X)
    {S : Submodule ℝ Y} (hrange : LinearMap.range A ≤ S) (x0 : X) {y0 : Y} (hy0 : y0 ∈ S)
    (k : ℕ) : (apdgIter c g A AT x0 y0 k).y ∈ S ∧ (apdgIter c g A AT x0 y0 k).yPrev ∈ S ∧
      (apdgIter c g A AT x0 y0 k).yF ∈ S := by
  induction k with | zero => exact ⟨hy0, hy0, hy0⟩ | succ k ih =>
    exact apdgStep_mem_submodule c g AT hrange ih.1 ih.2.2

end StepAndIter

/-! ### Canonical Kovalev–Gasnikov–Richtárik parameter schedule and rate bounds -/

/-- Canonical Kovalev–Gasnikov–Richtárik parameter schedule for `0 < μ ≤ L` and `0 < μA ≤ LA`. -/
noncomputable def apdgCanonicalConfig (μ L μA LA : ℝ) : APDGConfig :=
  let χA := LA / μA; let betaY := 1 / (2 * L)
  let etaY := min (L / LA) (Real.sqrt (μ * L * χA) / (2 * LA))
  let sigmaX := Real.sqrt (μ / (L * χA)); let etaX := 1 / (μ + 4 * etaY * LA + L * sigmaX)
  { etaX := etaX, etaY := etaY, alphaX := μ, betaX := 2 * etaY, betaY := betaY,
    tauX := 2 * sigmaX / (2 + sigmaX), tauY := 1 / 2, sigmaX := sigmaX, sigmaY := 1 / 2,
    theta := 1 - min (etaX * μ) (min (etaY * betaY * μA) (sigmaX / 2)) }

/-- Definitional unfolding of `Optimization.apdgCanonicalConfig`. -/
theorem apdgCanonicalConfig_def (μ L μA LA : ℝ) : apdgCanonicalConfig μ L μA LA =
    let χA := LA / μA; let betaY := 1 / (2 * L)
    let etaY := min (L / LA) (Real.sqrt (μ * L * χA) / (2 * LA))
    let sigmaX := Real.sqrt (μ / (L * χA)); let etaX := 1 / (μ + 4 * etaY * LA + L * sigmaX)
    { etaX := etaX, etaY := etaY, alphaX := μ, betaX := 2 * etaY, betaY := betaY,
      tauX := 2 * sigmaX / (2 + sigmaX), tauY := 1 / 2, sigmaX := sigmaX, sigmaY := 1 / 2,
      theta := 1 - min (etaX * μ) (min (etaY * betaY * μA) (sigmaX / 2)) } := rfl

@[simp, grind =]
theorem apdgCanonicalConfig_alphaX (μ L μA LA : ℝ) : (apdgCanonicalConfig μ L μA LA).alphaX = μ :=
  rfl

@[simp, grind =] theorem apdgCanonicalConfig_betaY (μ L μA LA : ℝ) :
    (apdgCanonicalConfig μ L μA LA).betaY = 1 / (2 * L) := rfl

@[simp, grind =] theorem apdgCanonicalConfig_tauY (μ L μA LA : ℝ) :
    (apdgCanonicalConfig μ L μA LA).tauY = 1 / 2 := rfl

@[simp, grind =] theorem apdgCanonicalConfig_sigmaY (μ L μA LA : ℝ) :
    (apdgCanonicalConfig μ L μA LA).sigmaY = 1 / 2 := rfl

/-- `betaX = 2 * etaY` under `apdgCanonicalConfig`. -/
theorem apdgCanonicalConfig_betaX (μ L μA LA : ℝ) :
    (apdgCanonicalConfig μ L μA LA).betaX = 2 * (apdgCanonicalConfig μ L μA LA).etaY := rfl

/-- Under `0 < μ ≤ L` and `0 < μA ≤ LA`, `apdgCanonicalConfig μ L μA LA` is admissible. -/
theorem apdgCanonicalConfig_isAdmissible {μ L μA LA : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hμA : 0 < μA) (hμALA : μA ≤ LA) : (apdgCanonicalConfig μ L μA LA).IsAdmissible := by
  have hL := hμ.trans_le hμL; have hLA := hμA.trans_le hμALA
  have hχA_one : 1 ≤ LA / μA := (one_le_div hμA).2 hμALA
  have hχA_pos : 0 < LA / μA := zero_lt_one.trans_le hχA_one; set c := apdgCanonicalConfig μ L μA LA
  have hbetaY : 0 < c.betaY := by change 0 < 1 / (2 * L); positivity
  have hetaY : 0 < c.etaY := lt_min (by positivity)
    (div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity))
  have hbetaX : 0 < c.betaX := by rw [apdgCanonicalConfig_betaX]; positivity
  have hsigmaX_pos : 0 < c.sigmaX := Real.sqrt_pos.2 (by positivity)
  have hsigmaX_le : c.sigmaX ≤ 1 := Real.sqrt_le_one.2
    ((div_le_one (by positivity)).2 (hμL.trans (le_mul_of_one_le_right hL.le hχA_one)))
  have htauX_pos : 0 < c.tauX := by change 0 < 2 * c.sigmaX / (2 + c.sigmaX); positivity
  have htauX_le : c.tauX ≤ 1 := by
    change 2 * c.sigmaX / (2 + c.sigmaX) ≤ 1; rw [div_le_one (by linarith)]; linarith
  have hetaX : 0 < c.etaX := by change 0 < 1 / (μ + 4 * c.etaY * LA + L * c.sigmaX); positivity
  have hm_pos : 0 < min (c.etaX * μ) (min (c.etaY * c.betaY * μA) (c.sigmaX / 2)) :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hm_le : min (c.etaX * μ) (min (c.etaY * c.betaY * μA) (c.sigmaX / 2)) ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  rw [APDGConfig.isAdmissible_iff]
  refine ⟨hetaX, hetaY, hμ, hbetaX, hbetaY, ⟨htauX_pos, htauX_le⟩, ?_, ⟨hsigmaX_pos, hsigmaX_le⟩,
    ?_, ⟨sub_pos.2 (hm_le.trans_lt (by norm_num)), sub_lt_self 1 hm_pos⟩⟩ <;>
    simp [c, Set.mem_Ioc] <;> norm_num

/-- Under `0 < μ ≤ L` and `0 < μA ≤ LA`, the canonical momentum factor lies in `[1 / 2, 1)`. -/
theorem apdgCanonicalConfig_theta_mem_Ico {μ L μA LA : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hμA : 0 < μA) (hμALA : μA ≤ LA) :
    (apdgCanonicalConfig μ L μA LA).theta ∈ Set.Ico (1 / 2) 1 := by
  rcases apdgCanonicalConfig_isAdmissible hμ hμL hμA hμALA with
    ⟨_, _, _, _, _, _, _, ⟨_, hsigmaX_le⟩, _, _, htheta_lt⟩
  set c := apdgCanonicalConfig μ L μA LA
  have hm_le : min (c.etaX * μ) (min (c.etaY * c.betaY * μA) (c.sigmaX / 2)) ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  refine ⟨?_, htheta_lt⟩
  change 1 / 2 ≤ 1 - min (c.etaX * μ) (min (c.etaY * c.betaY * μA) (c.sigmaX / 2)); linarith

/-- Contraction-margin lower bound `1 / (4 * max √((LA / μA) * (L / μ)) (LA / μA)) ≤ 1 - θ`. -/
theorem one_sub_apdgCanonicalConfig_theta_ge {μ L μA LA : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hμA : 0 < μA) (hμALA : μA ≤ LA) :
    1 / (4 * max (Real.sqrt ((LA / μA) * (L / μ))) (LA / μA)) ≤
      1 - (apdgCanonicalConfig μ L μA LA).theta := by
  have hL := hμ.trans_le hμL; have hLA := hμA.trans_le hμALA
  rcases apdgCanonicalConfig_isAdmissible hμ hμL hμA hμALA with
    ⟨_, hetaY_pos, _, _, _, _, _, ⟨hsig_pos, _⟩, _, _, _⟩
  set χA := LA / μA; have hχA_one : 1 ≤ χA := (one_le_div hμA).2 hμALA
  have hχA_pos : 0 < χA := zero_lt_one.trans_le hχA_one
  have hLμ_one : 1 ≤ L / μ := (one_le_div hμ).2 hμL; set r := Real.sqrt (χA * (L / μ))
  have hr_one : 1 ≤ r := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_one
  set κ := max r χA; have hκ_one : 1 ≤ κ := hr_one.trans (le_max_left r χA)
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_one
  have hr_le_κ : r ≤ κ := le_max_left r χA; have hχA_le_κ : χA ≤ κ := le_max_right r χA
  set c := apdgCanonicalConfig μ L μA LA
  have hr_mul_sigmaX : r * c.sigmaX = 1 := by
    change Real.sqrt (χA * (L / μ)) * Real.sqrt (μ / (L * χA)) = 1
    rw [← Real.sqrt_mul (by positivity), show χA * (L / μ) * (μ / (L * χA)) = 1 by
      have := hμ.ne'; have := hL.ne'; have := hχA_pos.ne'; field_simp, Real.sqrt_one]
  have hsqrt_eq_rmu : Real.sqrt (μ * L * χA) = r * μ := by
    rw [show μ * L * χA = (χA * (L / μ)) * μ ^ 2 by have := hμ.ne'; field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hμ.le]
  have hb3 : 1 / (4 * κ) ≤ c.sigmaX / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hr_mul_sigmaX.symm.trans_le (mul_le_mul_of_nonneg_right hr_le_κ hsig_pos.le)]
  have hb2 : 1 / (4 * κ) ≤ c.etaY * c.betaY * μA := by
    rw [show c.etaY * c.betaY * μA = min ((L / LA) * (1 / (2 * L)) * μA)
        ((Real.sqrt (μ * L * χA) / (2 * LA)) * (1 / (2 * L)) * μA) by
      change min (L / LA) (Real.sqrt (μ * L * χA) / (2 * LA)) * (1 / (2 * L)) * μA = _
      rw [min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ hμA.le]]
    refine le_min ?_ ?_
    · rw [show (L / LA) * (1 / (2 * L)) * μA = 1 / (2 * χA) by
        dsimp only [χA]; have := hL.ne'; have := hLA.ne'; have := hμA.ne'; field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [hsqrt_eq_rmu]; have hr_sq : r ^ 2 = (LA / μA) * (L / μ) := Real.sq_sqrt (by positivity)
      have hmul_eq : r * μ * μA * (4 * r) = 2 * LA * (2 * L) := by
        calc r * μ * μA * (4 * r) = 4 * (r ^ 2 * μ * μA) := by ring
          _ = 4 * (((LA / μA) * (L / μ)) * μ * μA) := by rw [hr_sq]
          _ = 2 * LA * (2 * L) := by have := hμ.ne'; have := hμA.ne'; field_simp; ring
      rw [show (r * μ / (2 * LA)) * (1 / (2 * L)) * μA = 1 / (4 * r) by
        have := hLA.ne'; have := hL.ne'; have := hr_pos.ne'; field_simp; linarith]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hb1 : 1 / (4 * κ) ≤ c.etaX * μ := by
    have h4etaY : 4 * c.etaY * LA ≤ 2 * κ * μ := by
      calc 4 * c.etaY * LA ≤ 4 * (Real.sqrt (μ * L * χA) / (2 * LA)) * LA := by
            gcongr; exact min_le_right _ _
        _ = 2 * (r * μ) := by rw [← hsqrt_eq_rmu]; have := hLA.ne'; field_simp; ring
        _ ≤ 2 * κ * μ := by nlinarith
    have hLsigmaX : L * c.sigmaX ≤ κ * μ := by
      have hsq_le : (L * c.sigmaX) ^ 2 ≤ (r * μ) ^ 2 := by
        rw [mul_pow, show c.sigmaX ^ 2 = μ / (L * χA) from Real.sq_sqrt (by positivity),
          ← hsqrt_eq_rmu, Real.sq_sqrt (by positivity),
          show L ^ 2 * (μ / (L * χA)) = (μ * L) / χA by
            have := hL.ne'; have := hχA_pos.ne'; field_simp, div_le_iff₀ hχA_pos]
        exact (le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le hχA_one hχA_one)).trans_eq (by ring)
      exact ((sq_le_sq₀ (mul_nonneg hL.le hsig_pos.le)
        (mul_nonneg hr_pos.le hμ.le)).1 hsq_le).trans (mul_le_mul_of_nonneg_right hr_le_κ hμ.le)
    have hden_pos : 0 < μ + 4 * c.etaY * LA + L * c.sigmaX := by positivity
    have h1mu : μ ≤ κ * μ := le_mul_of_one_le_left hμ.le hκ_one
    change 1 / (4 * κ) ≤ (1 / (μ + 4 * c.etaY * LA + L * c.sigmaX)) * μ
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hden_pos]; linarith
  exact (le_min hb1 (le_min hb2 hb3)).trans_eq (sub_sub_cancel 1 _).symm

/-! ### Lyapunov functional, Bregman bridge, coercivity, and linear convergence -/

section Lyapunov

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Six-term APDG Lyapunov functional `V(s)` anchored at a KKT saddle point `(xStar, yStar)`. -/
noncomputable def apdgLyapunov (c : APDGConfig) (F : X → ℝ) (g : X → X) (A : X →ₗ[ℝ] Y)
    (xStar : X) (yStar : Y) (s : APDGState X Y) : ℝ :=
  ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) + ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) +
    (F s.xF - F xStar - ⟪g xStar, s.xF - xStar⟫_ℝ) / c.sigmaX +
    (c.betaX / 2) * ‖A (s.x - xStar)‖ ^ 2 - ⟪s.y - s.yPrev, A (s.x - xStar)⟫_ℝ +
    ‖s.y - s.yPrev‖ ^ 2 / (4 * c.etaY)

/-- Definitional unfolding of `Optimization.apdgLyapunov`. -/
theorem apdgLyapunov_def (c : APDGConfig) (F : X → ℝ) (g : X → X) (A : X →ₗ[ℝ] Y) (xStar : X)
    (yStar : Y) (s : APDGState X Y) : apdgLyapunov c F g A xStar yStar s =
      ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) + ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) +
        (F s.xF - F xStar - ⟪g xStar, s.xF - xStar⟫_ℝ) / c.sigmaX +
        (c.betaX / 2) * ‖A (s.x - xStar)‖ ^ 2 - ⟪s.y - s.yPrev, A (s.x - xStar)⟫_ℝ +
        ‖s.y - s.yPrev‖ ^ 2 / (4 * c.etaY) := rfl

/-- Bridge expressing the objective term in `apdgLyapunov` via `bregmanDivergence F s.xF xStar`. -/
theorem apdgLyapunov_eq_bregmanDivergence (c : APDGConfig) {F : X → ℝ} {g : X → X}
    (A : X →ₗ[ℝ] Y) {xStar : X} (yStar : Y) (hd : HasFDerivAt F (innerSL ℝ (g xStar)) xStar)
    (s : APDGState X Y) : apdgLyapunov c F g A xStar yStar s =
      ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) + ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) +
        bregmanDivergence F s.xF xStar / c.sigmaX + (c.betaX / 2) * ‖A (s.x - xStar)‖ ^ 2 -
        ⟪s.y - s.yPrev, A (s.x - xStar)⟫_ℝ + ‖s.y - s.yPrev‖ ^ 2 / (4 * c.etaY) := by
  rw [apdgLyapunov_def, hd.bregmanDivergence_eq s.xF, innerSL_apply_apply]

/-- When `0 < c.etaY` and `c.betaX = 2 * c.etaY`, `apdgLyapunov` dominates the sum of primal
squared distance, dual squared distance, and rescaled Bregman residual. -/
theorem le_apdgLyapunov {c : APDGConfig} (F : X → ℝ) (g : X → X) (A : X →ₗ[ℝ] Y) (xStar : X)
    (yStar : Y) (hetaY : 0 < c.etaY) (hbetaX : c.betaX = 2 * c.etaY) (s : APDGState X Y) :
    ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) + ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) +
      (F s.xF - F xStar - ⟪g xStar, s.xF - xStar⟫_ℝ) / c.sigmaX ≤
      apdgLyapunov c F g A xStar yStar s := by
  rw [apdgLyapunov_def, hbetaX]; set u := A (s.x - xStar); set v := s.y - s.yPrev
  have hsq_nonneg : 0 ≤ c.etaY * ‖u - (1 / (2 * c.etaY)) • v‖ ^ 2 := by positivity
  linarith [show c.etaY * ‖u - (1 / (2 * c.etaY)) • v‖ ^ 2 =
    (2 * c.etaY / 2) * ‖u‖ ^ 2 - ⟪v, u⟫_ℝ + ‖v‖ ^ 2 / (4 * c.etaY) by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm v u, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow]; have := hetaY.ne'; field_simp; ring]

/-- `bregmanDivergence` form of `Optimization.le_apdgLyapunov`. -/
theorem apdgLyapunov_coercive_bregmanDivergence {c : APDGConfig} {F : X → ℝ} {g : X → X}
    (A : X →ₗ[ℝ] Y) {xStar : X} (yStar : Y) (hetaY : 0 < c.etaY) (hbetaX : c.betaX = 2 * c.etaY)
    (hd : HasFDerivAt F (innerSL ℝ (g xStar)) xStar) (s : APDGState X Y) :
    ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) + ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) +
      bregmanDivergence F s.xF xStar / c.sigmaX ≤ apdgLyapunov c F g A xStar yStar s := by
  rw [hd.bregmanDivergence_eq s.xF, innerSL_apply_apply]
  exact le_apdgLyapunov F g A xStar yStar hetaY hbetaX s

/-- **Coercivity of `apdgLyapunov`**: each of the three leading terms is nonnegative and their sum
is bounded above by `apdgLyapunov`. -/
theorem apdgLyapunov_coercive {c : APDGConfig} {F : X → ℝ} {g : X → X} (A : X →ₗ[ℝ] Y)
    {xStar : X} (yStar : Y) (hetaX : 0 < c.etaX) (hetaY : 0 < c.etaY) (hsigmaX : 0 < c.sigmaX)
    (hbetaX : c.betaX = 2 * c.etaY) (hconv : ConvexOn ℝ Set.univ F)
    (hd : HasFDerivAt F (innerSL ℝ (g xStar)) xStar) (s : APDGState X Y) :
    0 ≤ ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) ∧ 0 ≤ ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) ∧
      0 ≤ (F s.xF - F xStar - ⟪g xStar, s.xF - xStar⟫_ℝ) / c.sigmaX ∧
      ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) + ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) +
        (F s.xF - F xStar - ⟪g xStar, s.xF - xStar⟫_ℝ) / c.sigmaX ≤
        apdgLyapunov c F g A xStar yStar s :=
  ⟨by positivity, by positivity,
    div_nonneg (by linarith [hconv.add_inner_le_of_hasFDerivAt hd s.xF]) hsigmaX.le,
    le_apdgLyapunov F g A xStar yStar hetaY hbetaX s⟩

/-- Nonnegativity of `apdgLyapunov` under convexity of `F` and `c.betaX = 2 * c.etaY`. -/
theorem apdgLyapunov_nonneg {c : APDGConfig} {F : X → ℝ} {g : X → X} (A : X →ₗ[ℝ] Y) {xStar : X}
    (yStar : Y) (hetaX : 0 < c.etaX) (hetaY : 0 < c.etaY) (hsigmaX : 0 < c.sigmaX)
    (hbetaX : c.betaX = 2 * c.etaY) (hconv : ConvexOn ℝ Set.univ F)
    (hd : HasFDerivAt F (innerSL ℝ (g xStar)) xStar) (s : APDGState X Y) :
    0 ≤ apdgLyapunov c F g A xStar yStar s := by
  obtain ⟨h1, h2, h3, h4⟩ := apdgLyapunov_coercive A yStar hetaX hetaY hsigmaX hbetaX hconv hd s
  exact (add_nonneg (add_nonneg h1 h2) h3).trans h4

/-- Primal squared-distance bound `‖s.x - xStar‖ ^ 2 ≤ 2 * c.etaX * apdgLyapunov ...`. -/
theorem norm_sub_x_sq_le_apdgLyapunov {c : APDGConfig} {F : X → ℝ} {g : X → X} (A : X →ₗ[ℝ] Y)
    {xStar : X} (yStar : Y) (hetaX : 0 < c.etaX) (hetaY : 0 < c.etaY) (hsigmaX : 0 < c.sigmaX)
    (hbetaX : c.betaX = 2 * c.etaY) (hconv : ConvexOn ℝ Set.univ F)
    (hd : HasFDerivAt F (innerSL ℝ (g xStar)) xStar) (s : APDGState X Y) :
    ‖s.x - xStar‖ ^ 2 ≤ 2 * c.etaX * apdgLyapunov c F g A xStar yStar s := by
  obtain ⟨_, h2, h3, h4⟩ := apdgLyapunov_coercive A yStar hetaX hetaY hsigmaX hbetaX hconv hd s
  rw [mul_comm]; exact (div_le_iff₀ (mul_pos two_pos hetaX)).1 (by linarith)

/-- Dual squared-distance bound `‖s.y - yStar‖ ^ 2 ≤ 2 * c.etaY * apdgLyapunov ...`. -/
theorem norm_sub_y_sq_le_apdgLyapunov {c : APDGConfig} {F : X → ℝ} {g : X → X} (A : X →ₗ[ℝ] Y)
    {xStar : X} (yStar : Y) (hetaX : 0 < c.etaX) (hetaY : 0 < c.etaY) (hsigmaX : 0 < c.sigmaX)
    (hbetaX : c.betaX = 2 * c.etaY) (hconv : ConvexOn ℝ Set.univ F)
    (hd : HasFDerivAt F (innerSL ℝ (g xStar)) xStar) (s : APDGState X Y) :
    ‖s.y - yStar‖ ^ 2 ≤ 2 * c.etaY * apdgLyapunov c F g A xStar yStar s := by
  obtain ⟨h1, _, h3, h4⟩ := apdgLyapunov_coercive A yStar hetaX hetaY hsigmaX hbetaX hconv hd s
  rw [mul_comm]; exact (div_le_iff₀ (mul_pos two_pos hetaY)).1 (by linarith)

/-! ### Private algebraic and Bregman-smoothness helpers for one-step contraction -/

private lemma convexOn_of_strongConvexOn_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} {F : E → ℝ} (hμ : 0 ≤ μ) (hf : StrongConvexOn Set.univ μ F) :
    ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := hf.2 hx hy ha hb hab; have hnn : 0 ≤ a * b * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
  simp only [smul_eq_mul] at hsc ⊢; linarith

private lemma three_point_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u‖ ^ 2 = ‖v‖ ^ 2 - ‖u - v‖ ^ 2 + 2 * ⟪u - v, u⟫_ℝ := by
  have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, u - v⟫_ℝ + ‖u - v‖ ^ 2 := by
    nth_rw 1 [show v = u - (u - v) by abel]; exact norm_sub_sq_real u (u - v)
  rw [real_inner_comm (u - v) u] at hsq; linarith

private lemma four_point_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) :
    2 * ⟪a - b, c - d⟫_ℝ = ‖a - d‖ ^ 2 - ‖b - d‖ ^ 2 + ‖c - b‖ ^ 2 - ‖c - a‖ ^ 2 := by
  have h1 : ‖c - b‖ ^ 2 = ‖c - d‖ ^ 2 - 2 * ⟪c - d, b - d⟫_ℝ + ‖b - d‖ ^ 2 := by
    rw [show c - b = (c - d) - (b - d) by abel]; exact norm_sub_sq_real (c - d) (b - d)
  have h2 : ‖c - a‖ ^ 2 = ‖c - d‖ ^ 2 - 2 * ⟪c - d, a - d⟫_ℝ + ‖a - d‖ ^ 2 := by
    rw [show c - a = (c - d) - (a - d) by abel]; exact norm_sub_sq_real (c - d) (a - d)
  rw [show a - b = (a - d) - (b - d) by abel, inner_sub_left,
    real_inner_comm (c - d) (a - d), real_inner_comm (c - d) (b - d)]; linarith

private lemma bregman_cocoercive_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {F : E → ℝ} {g : E → E} (hL : 0 < L)
    (hconv : ConvexOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad L F g) (u v : E) :
    ‖g u - g v‖ ^ 2 ≤ 2 * L * (F u - F v - ⟪g v, u - v⟫_ℝ) := by
  set z : E := u - (1 / L) • (g u - g v)
  have hlow := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt v) z
  have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq u z
  have hzu : z - u = -((1 / L) • (g u - g v)) := by simp [z]
  have hinner_diff : ⟪g u, z - u⟫_ℝ - ⟪g v, z - v⟫_ℝ =
      -⟪g v, u - v⟫_ℝ - (1 / L) * ‖g u - g v‖ ^ 2 := by
    rw [show z - v = (u - v) + (z - u) by abel, inner_add_right]
    linarith [show ⟪g u, z - u⟫_ℝ - ⟪g v, z - u⟫_ℝ = -(1 / L) * ‖g u - g v‖ ^ 2 by
      rw [← inner_sub_left, hzu, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring]
  rw [show ‖z - u‖ ^ 2 = (1 / L) ^ 2 * ‖g u - g v‖ ^ 2 by
    rw [hzu, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]] at hupp
  have hcoef : -(1 / L) * ‖g u - g v‖ ^ 2 + L / 2 * ((1 / L) ^ 2 * ‖g u - g v‖ ^ 2) =
      -(1 / (2 * L)) * ‖g u - g v‖ ^ 2 := by have := hL.ne'; field_simp; ring
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : (1 / (2 * L)) * ‖g u - g v‖ ^ 2 ≤ F u - F v - ⟪g v, u - v⟫_ℝ)
    (by positivity : (0 : ℝ) ≤ 2 * L)
  linarith [show (2 * L) * ((1 / (2 * L)) * ‖g u - g v‖ ^ 2) = ‖g u - g v‖ ^ 2 by
    have := hL.ne'; field_simp]

private lemma apdg_primal_step_bound {c : APDGConfig} {g : X → X} {A : X →ₗ[ℝ] Y}
    {AT : Y →ₗ[ℝ] X} {LA : ℝ} (hadm : c.IsAdmissible) (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2) (hbetaX : c.betaX = 2 * c.etaY) {xStar : X} {yStar : Y}
    (hxStar : A xStar = 0) (hKKT : g xStar + AT yStar = 0) (s : APDGState X Y) :
    let s' := apdgStep c g A AT s; let xG := apdgXG c s
    ‖s'.x - xStar‖ ^ 2 / (2 * c.etaX) + (c.betaX / 2) * ‖A (s'.x - xStar)‖ ^ 2 ≤
      ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) - (c.alphaX / 2) * ‖s.x - xStar‖ ^ 2 +
        (c.alphaX / 2) * ‖xG - xStar‖ ^ 2 - (c.betaX / 2) * ‖A (s.x - xStar)‖ ^ 2 -
        c.theta * ⟪s.y - s.yPrev, A (s.x - xStar)⟫_ℝ +
        c.theta * (‖s.y - s.yPrev‖ ^ 2 / (4 * c.etaY)) -
        ⟪g xG - g xStar, s'.x - xStar⟫_ℝ - ⟪s.y - yStar, A (s'.x - xStar)⟫_ℝ +
        (-1 / (2 * c.etaX) + c.alphaX / 2 + 2 * c.etaY * LA) * ‖s'.x - s.x‖ ^ 2 := by
  intro s' xG; rcases hadm with ⟨hetaX, hetaY, halphaX, _, _, _, _, _, _, htheta_pos, htheta_lt⟩
  set dx := s.x - xStar; set dx' := s'.x - xStar; set ddx := s'.x - s.x
  set dy := s.y - yStar; set dyPrev := s.y - s.yPrev
  have hddx_eq : dx' - dx = ddx := by simp [dx', dx, ddx]
  have hstep_vec : ddx = -c.etaX • (c.alphaX • (s.x - xG) + c.betaX • AT (A dx) +
      (g xG - g xStar) + AT (dy + c.theta • dyPrev)) := by
    have hyM_sub : apdgYM c s - yStar = dy + c.theta • dyPrev := by
      dsimp only [dy, dyPrev]; rw [apdgYM_def]; module
    have hgAT : g xG + AT (apdgYM c s) = (g xG - g xStar) + AT (dy + c.theta • dyPrev) := by
      rw [← hyM_sub, map_sub, eq_neg_of_add_eq_zero_left hKKT]; abel
    calc ddx = (c.etaX * c.alphaX) • (xG - s.x) - (c.etaX * c.betaX) • AT (A s.x) -
          c.etaX • (g xG + AT (apdgYM c s)) := by dsimp only [ddx, s', xG]; rw [apdgStep_x]; abel
      _ = _ := by rw [show A dx = A s.x by rw [map_sub, hxStar, sub_zero], hgAT]; module
  have h3pt : ‖dx'‖ ^ 2 / (2 * c.etaX) =
      ‖dx‖ ^ 2 / (2 * c.etaX) - ‖ddx‖ ^ 2 / (2 * c.etaX) + (1 / c.etaX) * ⟪ddx, dx'⟫_ℝ := by
    have h := three_point_norm_sq dx' dx; rw [hddx_eq] at h; have := hetaX.ne'; rw [h]; field_simp
  have hinner_expand : (1 / c.etaX) * ⟪ddx, dx'⟫_ℝ = 0 - c.alphaX * ⟪s.x - xG, dx'⟫_ℝ -
      c.betaX * ⟪AT (A dx), dx'⟫_ℝ - ⟪g xG - g xStar, dx'⟫_ℝ - ⟪dy, A dx'⟫_ℝ -
      c.theta * ⟪dyPrev, A dx'⟫_ℝ := by
    rw [hstep_vec, inner_smul_left]
    simp only [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm dx' (AT dy), ← hadj dx' dy, real_inner_comm dy (A dx'),
      real_inner_comm dx' (AT dyPrev), ← hadj dx' dyPrev, real_inner_comm dyPrev (A dx')]
    have := hetaX.ne'; field_simp; ring
  have ht1 : 0 - c.alphaX * ⟪s.x - xG, dx'⟫_ℝ ≤ 0 - (c.alphaX / 2) * ‖dx‖ ^ 2 +
      (c.alphaX / 2) * ‖xG - xStar‖ ^ 2 + (c.alphaX / 2) * ‖ddx‖ ^ 2 := by
    have h4 := four_point_inner s.x xG s'.x xStar
    have hnn : 0 ≤ (c.alphaX / 2) * ‖s'.x - xG‖ ^ 2 := by positivity
    dsimp only [dx, dx', ddx]; nlinarith
  have ht2 : 0 - c.betaX * ⟪AT (A dx), dx'⟫_ℝ = 0 - (c.betaX / 2) * ‖A dx‖ ^ 2 -
      (c.betaX / 2) * ‖A dx'‖ ^ 2 + (c.betaX / 2) * ‖A ddx‖ ^ 2 := by
    rw [real_inner_comm dx' (AT (A dx)), ← hadj dx' (A dx)]
    nlinarith [show ‖A ddx‖ ^ 2 = ‖A dx'‖ ^ 2 - 2 * ⟪A dx', A dx⟫_ℝ + ‖A dx‖ ^ 2 by
      rw [show A ddx = A dx' - A dx by rw [← map_sub, hddx_eq]]; exact norm_sub_sq_real (A dx') _]
  have ht3 : 0 - c.theta * ⟪dyPrev, A dx'⟫_ℝ ≤ 0 - c.theta * ⟪dyPrev, A dx⟫_ℝ +
      c.theta * (‖dyPrev‖ ^ 2 / (4 * c.etaY)) + c.theta * c.etaY * ‖A ddx‖ ^ 2 := by
    rw [show A dx' = A dx + A ddx by rw [← map_add, ← hddx_eq]; congr 1; abel, inner_add_right]
    have hsq_nn : 0 ≤ ‖(1 / (2 * c.etaY)) • dyPrev + A ddx‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      inner_smul_left, RCLike.conj_to_real] at hsq_nn
    have hmul := mul_le_mul_of_nonneg_left hsq_nn hetaY.le
    have hexp : c.etaY * ((1 / (2 * c.etaY)) ^ 2 * ‖dyPrev‖ ^ 2 +
        2 * (1 / (2 * c.etaY) * ⟪dyPrev, A ddx⟫_ℝ) + ‖A ddx‖ ^ 2) =
        ‖dyPrev‖ ^ 2 / (4 * c.etaY) + ⟪dyPrev, A ddx⟫_ℝ + c.etaY * ‖A ddx‖ ^ 2 := by
      have := hetaY.ne'; field_simp; ring
    nlinarith [show -⟪dyPrev, A ddx⟫_ℝ ≤ ‖dyPrev‖ ^ 2 / (4 * c.etaY) + c.etaY * ‖A ddx‖ ^ 2 by
      linarith]
  have hAddx_bound : (c.betaX / 2) * ‖A ddx‖ ^ 2 + c.theta * c.etaY * ‖A ddx‖ ^ 2 ≤
      2 * c.etaY * LA * ‖ddx‖ ^ 2 := by
    refine (?_ : _ ≤ 2 * c.etaY * ‖A ddx‖ ^ 2).trans
      ((mul_le_mul_of_nonneg_left (hLA ddx) (by positivity)).trans_eq (by ring))
    rw [hbetaX, show (2 * c.etaY / 2) * ‖A ddx‖ ^ 2 + c.theta * c.etaY * ‖A ddx‖ ^ 2 =
      (1 + c.theta) * (c.etaY * ‖A ddx‖ ^ 2) by ring,
      show 2 * c.etaY * ‖A ddx‖ ^ 2 = 2 * (c.etaY * ‖A ddx‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum1 : ‖dx'‖ ^ 2 / (2 * c.etaX) + (c.betaX / 2) * ‖A dx'‖ ^ 2 ≤
      ‖dx‖ ^ 2 / (2 * c.etaX) - (c.alphaX / 2) * ‖dx‖ ^ 2 + (c.alphaX / 2) * ‖xG - xStar‖ ^ 2 -
        (c.betaX / 2) * ‖A dx‖ ^ 2 - c.theta * ⟪dyPrev, A dx⟫_ℝ +
        c.theta * (‖dyPrev‖ ^ 2 / (4 * c.etaY)) - ⟪g xG - g xStar, dx'⟫_ℝ - ⟪dy, A dx'⟫_ℝ +
        (0 - ‖ddx‖ ^ 2 / (2 * c.etaX) + (c.alphaX / 2) * ‖ddx‖ ^ 2 +
          2 * c.etaY * LA * ‖ddx‖ ^ 2) := by rw [h3pt, hinner_expand]; linarith
  rwa [show 0 - ‖ddx‖ ^ 2 / (2 * c.etaX) + (c.alphaX / 2) * ‖ddx‖ ^ 2 +
    2 * c.etaY * LA * ‖ddx‖ ^ 2 =
    (-1 / (2 * c.etaX) + c.alphaX / 2 + 2 * c.etaY * LA) * ‖ddx‖ ^ 2 by ring] at hsum1

private lemma apdg_dual_step_bound {c : APDGConfig} {g : X → X} {A : X →ₗ[ℝ] Y}
    {AT : Y →ₗ[ℝ] X} {L μA LA : ℝ} (hadm : c.IsAdmissible) (hL : 0 < L)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2)
    (hetaY_LA : c.etaY * LA ≤ L) (hbetaY_eq : c.betaY = 1 / (2 * L))
    {S : Submodule ℝ Y} (hμA : ∀ y ∈ S, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2) {xStar : X} {yStar : Y}
    (hyStar : yStar ∈ S) (hxStar : A xStar = 0) (hKKT : g xStar + AT yStar = 0)
    {s : APDGState X Y} (hy : s.y ∈ S) : let s' := apdgStep c g A AT s; let xG := apdgXG c s
    ‖s'.y - yStar‖ ^ 2 / (2 * c.etaY) - ⟪s'.y - s'.yPrev, A (s'.x - xStar)⟫_ℝ +
      ‖s'.y - s'.yPrev‖ ^ 2 / (4 * c.etaY) ≤
      ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) - (c.betaY * μA / 2) * ‖s.y - yStar‖ ^ 2 +
        ⟪s.y - yStar, A (s'.x - xStar)⟫_ℝ + (c.betaY / 2) * ‖g xG - g xStar‖ ^ 2 := by
  intro s' xG; rcases hadm with ⟨_, hetaY, _, _, hbetaY, _, _, _, _, _, _⟩
  set dy := s.y - yStar; set dy' := s'.y - yStar; set ddy := s'.y - s.y; set dx' := s'.x - xStar
  set w : X := AT dy + (g xG - g xStar)
  have hyPrev_eq : s'.yPrev = s.y := rfl; have hddy_eq : dy' - dy = ddy := by simp [dy', dy, ddy]
  have hddy_vec : ddy = -(c.etaY * c.betaY) • A w + c.etaY • A dx' := by
    have hw_eq : AT s.y + g xG = w := by
      dsimp only [w, dy]; rw [map_sub, eq_neg_of_add_eq_zero_right hKKT]; abel
    dsimp only [ddy, s', xG]
    rw [apdgStep_y, hw_eq, show A s'.x = A dx' by dsimp only [dx']; rw [map_sub, hxStar, sub_zero]]
    module
  have h3pt : ‖dy'‖ ^ 2 / (2 * c.etaY) =
      ‖dy‖ ^ 2 / (2 * c.etaY) - ‖ddy‖ ^ 2 / (2 * c.etaY) + (1 / c.etaY) * ⟪ddy, dy'⟫_ℝ := by
    have h := three_point_norm_sq dy' dy; rw [hddy_eq] at h; have := hetaY.ne'; rw [h]; field_simp
  have hinner_ddy : (1 / c.etaY) * ⟪ddy, dy'⟫_ℝ = 0 - c.betaY * ⟪w, AT dy⟫_ℝ -
      c.betaY * ⟪A w, ddy⟫_ℝ + ⟪dy, A dx'⟫_ℝ + ⟪ddy, A dx'⟫_ℝ := by
    nth_rw 1 [hddy_vec]; rw [show dy' = dy + ddy by simp [dy', dy, ddy]]
    simp only [inner_add_left, inner_add_right, inner_smul_left, RCLike.conj_to_real]
    rw [hadj w dy, real_inner_comm dy (A dx'), real_inner_comm ddy (A dx')]
    have := hetaY.ne'; field_simp; ring
  have hyoung_w : 0 - c.betaY * ⟪A w, ddy⟫_ℝ - ‖ddy‖ ^ 2 / (4 * c.etaY) ≤
      c.etaY * c.betaY ^ 2 * LA * ‖w‖ ^ 2 := by
    have hsq_nn : 0 ≤ (1 / (4 * c.etaY)) * ‖ddy + (2 * c.etaY * c.betaY) • A w‖ ^ 2 := by positivity
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      inner_smul_right, real_inner_comm (A w) ddy] at hsq_nn
    have hexp : (1 / (4 * c.etaY)) * (‖ddy‖ ^ 2 + 2 * (2 * c.etaY * c.betaY * ⟪A w, ddy⟫_ℝ) +
        (2 * c.etaY * c.betaY) ^ 2 * ‖A w‖ ^ 2) = ‖ddy‖ ^ 2 / (4 * c.etaY) +
        c.betaY * ⟪A w, ddy⟫_ℝ + c.etaY * c.betaY ^ 2 * ‖A w‖ ^ 2 := by
      have := hetaY.ne'; field_simp; ring
    have hAw : c.etaY * c.betaY ^ 2 * ‖A w‖ ^ 2 ≤ c.etaY * c.betaY ^ 2 * LA * ‖w‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hLA w) (by positivity)).trans_eq (by ring)
    linarith
  have hw_inner : 0 - c.betaY * ⟪w, AT dy⟫_ℝ = 0 - (c.betaY / 2) * ‖AT dy‖ ^ 2 -
      (c.betaY / 2) * ‖w‖ ^ 2 + (c.betaY / 2) * ‖g xG - g xStar‖ ^ 2 := by
    nlinarith [show ‖g xG - g xStar‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, AT dy⟫_ℝ + ‖AT dy‖ ^ 2 by
      rw [show g xG - g xStar = w - AT dy by simp [w]]; exact norm_sub_sq_real w (AT dy)]
  have hw_cancel : c.etaY * c.betaY ^ 2 * LA * ‖w‖ ^ 2 - (c.betaY / 2) * ‖w‖ ^ 2 ≤ 0 := by
    have hcoef : c.etaY * c.betaY * LA ≤ 1 / 2 := by
      rw [hbetaY_eq]; calc c.etaY * (1 / (2 * L)) * LA = (c.etaY * LA) / (2 * L) := by ring
        _ ≤ L / (2 * L) := by gcongr
        _ = 1 / 2 := by have := hL.ne'; field_simp
    rw [show c.etaY * c.betaY ^ 2 * LA * ‖w‖ ^ 2 - (c.betaY / 2) * ‖w‖ ^ 2 =
      (c.betaY * (c.etaY * c.betaY * LA - 1 / 2)) * ‖w‖ ^ 2 by ring]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hbetaY.le (by linarith)) (sq_nonneg ‖w‖)
  have hAT_dy : 0 - (c.betaY / 2) * ‖AT dy‖ ^ 2 ≤ 0 - (c.betaY * μA / 2) * ‖dy‖ ^ 2 := by
    nlinarith [hμA dy (S.sub_mem hy hyStar)]
  rw [hyPrev_eq, h3pt, show ‖ddy‖ ^ 2 / (2 * c.etaY) =
    ‖ddy‖ ^ 2 / (4 * c.etaY) + ‖ddy‖ ^ 2 / (4 * c.etaY) by ring, hinner_ddy]; linarith

private lemma apdg_bregman_step_bound {c : APDGConfig} {F : X → ℝ} {g : X → X}
    (A : X →ₗ[ℝ] Y) (AT : Y →ₗ[ℝ] X) {μ L : ℝ} (hadm : c.IsAdmissible) (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (xStar : X) (s : APDGState X Y) : let s' := apdgStep c g A AT s; let xG := apdgXG c s
    let D := fun z : X ↦ F z - F xStar - ⟪g xStar, z - xStar⟫_ℝ
    D s'.xF / c.sigmaX - ⟪g xG - g xStar, s'.x - xStar⟫_ℝ ≤
      ((1 - c.tauX) / c.tauX) * D s.xF + (1 / c.sigmaX - 1 / c.tauX) * D xG -
        (μ / 2) * ‖xG - xStar‖ ^ 2 + (L * c.sigmaX / 2) * ‖s'.x - s.x‖ ^ 2 := by
  intro s' xG D; rcases hadm with ⟨_, _, _, _, _, ⟨htauX_pos, htauX_le⟩, _, ⟨hsigmaX, _⟩, _, _, _⟩
  set ddx := s'.x - s.x; have hconv := convexOn_of_strongConvexOn_nonneg hμ.le hstrong
  have hxF_eq : s'.xF = xG + c.sigmaX • ddx := apdgStep_xF c g A AT s
  have hdesc : D s'.xF / c.sigmaX ≤
      D xG / c.sigmaX + ⟪g xG - g xStar, ddx⟫_ℝ + (L * c.sigmaX / 2) * ‖ddx‖ ^ 2 := by
    have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq xG s'.xF
    rw [show s'.xF - xG = c.sigmaX • ddx by rw [hxF_eq, add_sub_cancel_left], inner_smul_right,
      norm_smul, Real.norm_of_nonneg hsigmaX.le, mul_pow] at hsm
    have hin2 : ⟪g xStar, s'.xF - xStar⟫_ℝ =
        ⟪g xStar, xG - xStar⟫_ℝ + c.sigmaX * ⟪g xStar, ddx⟫_ℝ := by
      rw [show s'.xF - xStar = (xG - xStar) + c.sigmaX • ddx by rw [hxF_eq]; abel,
        inner_add_right, inner_smul_right]
    have hD_le : D s'.xF ≤
        D xG + c.sigmaX * ⟪g xG - g xStar, ddx⟫_ℝ + (L * c.sigmaX ^ 2 / 2) * ‖ddx‖ ^ 2 := by
      dsimp only [D]; rw [hin2, inner_sub_left]; linarith
    rw [div_le_iff₀ hsigmaX]
    linarith [show (D xG / c.sigmaX + ⟪g xG - g xStar, ddx⟫_ℝ + (L * c.sigmaX / 2) * ‖ddx‖ ^ 2) *
      c.sigmaX = D xG + c.sigmaX * ⟪g xG - g xStar, ddx⟫_ℝ + (L * c.sigmaX ^ 2 / 2) * ‖ddx‖ ^ 2 by
        have := hsigmaX.ne'; field_simp]
  have hcomb_inner : ⟪g xG - g xStar, ddx⟫_ℝ - ⟪g xG - g xStar, s'.x - xStar⟫_ℝ =
      ⟪g xG - g xStar, xStar - xG⟫_ℝ +
        ((1 - c.tauX) / c.tauX) * ⟪g xG - g xStar, s.xF - xG⟫_ℝ := by
    have htau0 : c.tauX ≠ 0 := htauX_pos.ne'
    have hmul : c.tauX • (xStar - s.x) = c.tauX • (xStar - xG) + (1 - c.tauX) • (s.xF - xG) := by
      dsimp only [xG]; rw [apdgXG_def]; module
    have hx_interp : xStar - s.x = (xStar - xG) + ((1 - c.tauX) / c.tauX) • (s.xF - xG) := by
      calc xStar - s.x = (1 / c.tauX) • (c.tauX • (xStar - s.x)) := by
            rw [smul_smul, one_div_mul_cancel htau0, one_smul]
        _ = _ := by rw [hmul, smul_add, smul_smul, smul_smul, one_div_mul_cancel htau0, one_smul,
            one_div_mul_eq_div]
    rw [← inner_sub_right, show ddx - (s'.x - xStar) = xStar - s.x by dsimp only [ddx]; abel,
      hx_interp, inner_add_right, inner_smul_right]
  have hsc_xStar : ⟪g xG - g xStar, xStar - xG⟫_ℝ ≤ -D xG - (μ / 2) * ‖xG - xStar‖ ^ 2 := by
    have hsc := hstrong.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xG) xStar
    rw [norm_sub_rev xStar xG] at hsc; rw [inner_sub_left, show ⟪g xStar, xStar - xG⟫_ℝ =
      -⟪g xStar, xG - xStar⟫_ℝ by rw [show xStar - xG = -(xG - xStar) by abel, inner_neg_right]]
    dsimp only [D]; linarith
  have hcv_xF : ⟪g xG - g xStar, s.xF - xG⟫_ℝ ≤ D s.xF - D xG := by
    have hcv := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xG) s.xF
    rw [inner_sub_left, show ⟪g xStar, s.xF - xG⟫_ℝ =
      ⟪g xStar, s.xF - xStar⟫_ℝ - ⟪g xStar, xG - xStar⟫_ℝ by
        rw [← inner_sub_right]; congr 1; abel]; dsimp only [D]; linarith
  have hmul_xF := mul_le_mul_of_nonneg_left hcv_xF
    (div_nonneg (sub_nonneg.2 htauX_le) htauX_pos.le)
  linarith [show D xG / c.sigmaX - D xG - ((1 - c.tauX) / c.tauX) * D xG =
    (1 / c.sigmaX - 1 / c.tauX) * D xG by
      have := htauX_pos.ne'; have := hsigmaX.ne'; field_simp; ring]

private lemma apdg_lyapunov_scalar_combine
    {θ Vx' Ax' Vy' Cxy' Qy' Db' Vx Vy Db dx_t xG_t Ax Cxy Qy Gx Gy ddx1 dy_t Gg Db_s D_xG ddx2 : ℝ}
    (hp : Vx' + Ax' ≤ Vx - dx_t + xG_t - Ax - θ * Cxy + θ * Qy - Gx - Gy + ddx1)
    (hd : Vy' - Cxy' + Qy' ≤ Vy - dy_t + Gy + Gg) (hb : Db' - Gx ≤ Db_s + D_xG - xG_t + ddx2)
    (hcoco : D_xG + Gg ≤ 0) (hstep : ddx1 + ddx2 = 0) (hx : Vx - dx_t ≤ θ * Vx)
    (hy : Vy - dy_t ≤ θ * Vy) (hbreg : Db_s ≤ θ * Db) (hAx : 0 - Ax ≤ θ * Ax) :
    Vx' + Vy' + Db' + Ax' - Cxy' + Qy' ≤ θ * (Vx + Vy + Db + Ax - Cxy + Qy) := by
  rw [show θ * (Vx + Vy + Db + Ax - Cxy + Qy) =
    θ * Vx + θ * Vy + θ * Db + θ * Ax - θ * Cxy + θ * Qy by ring]; linarith

/-! ### Main APDG Lyapunov contraction and convergence theorems -/

/-- **One-step APDG Lyapunov contraction (`\mathcal{V}_{k+1} \le \theta \mathcal{V}_k`)** along the
trajectory `apdgIter (apdgCanonicalConfig μ L μA LA) g A AT x0 y0`. -/
theorem apdgLyapunov_step_le {μ L μA LA : ℝ} {F : X → ℝ} {g : X → X}
    {A : X →ₗ[ℝ] Y} {AT : Y →ₗ[ℝ] X} {S : Submodule ℝ Y} {xStar : X} {yStar : Y}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA_pos : 0 < μA) (hμALA : μA ≤ LA)
    (hstrong : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2)
    (hrange : LinearMap.range A ≤ S) (hμA : ∀ y ∈ S, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2)
    (hyStar : yStar ∈ S) (hxStar : A xStar = 0) (hKKT : g xStar + AT yStar = 0)
    (x0 : X) {y0 : Y} (hy0 : y0 ∈ S) (k : ℕ) :
    let c := apdgCanonicalConfig μ L μA LA; let seq := apdgIter c g A AT x0 y0
    apdgLyapunov c F g A xStar yStar (seq (k + 1)) ≤
      c.theta * apdgLyapunov c F g A xStar yStar (seq k) := by
  intro c seq; dsimp only [seq]; rw [apdgIter_succ]; set s := apdgIter c g A AT x0 y0 k
  have hy : s.y ∈ S := (apdgIter_mem_submodule c g AT hrange x0 hy0 k).1
  have hL := hμ.trans_le hμL; have hLA_pos := hμA_pos.trans_le hμALA
  have hadm : c.IsAdmissible := apdgCanonicalConfig_isAdmissible hμ hμL hμA_pos hμALA
  have hadm' : c.IsAdmissible := hadm
  rcases hadm' with ⟨hetaX_pos, hetaY_pos, _, hbetaX_pos, _, _, _, ⟨hsig_pos, _⟩, _, htheta_pos, _⟩
  have hconv : ConvexOn ℝ Set.univ F := convexOn_of_strongConvexOn_nonneg hμ.le hstrong
  have hbetaX_eq : c.betaX = 2 * c.etaY := apdgCanonicalConfig_betaX μ L μA LA
  have hbetaY_eq : c.betaY = 1 / (2 * L) := apdgCanonicalConfig_betaY μ L μA LA
  have halphaX_eq : c.alphaX = μ := apdgCanonicalConfig_alphaX μ L μA LA
  have hetaY_LA : c.etaY * LA ≤ L := (mul_le_mul_of_nonneg_right (min_le_left _ _)
    hLA_pos.le).trans_eq (div_mul_cancel₀ L hLA_pos.ne')
  have hp := apdg_primal_step_bound hadm hadj hLA hbetaX_eq hxStar hKKT s
  have hd := apdg_dual_step_bound hadm hL hadj hLA hetaY_LA hbetaY_eq hμA hyStar hxStar hKKT hy
  have hb := apdg_bregman_step_bound A AT hadm hμ hstrong hsmooth xStar s
  set s' := apdgStep c g A AT s; set xG := apdgXG c s
  set D := fun z : X ↦ F z - F xStar - ⟪g xStar, z - xStar⟫_ℝ
  have htau_rel1 : 1 / c.sigmaX - 1 / c.tauX = -1 / 2 := by
    have := hsig_pos.ne'; have : 2 + c.sigmaX ≠ 0 := by linarith
    change 1 / c.sigmaX - 1 / (2 * c.sigmaX / (2 + c.sigmaX)) = -1 / 2; field_simp; ring
  have htau_rel2 : (1 - c.tauX) / c.tauX = (1 - c.sigmaX / 2) / c.sigmaX := by
    have := hsig_pos.ne'; have : 2 + c.sigmaX ≠ 0 := by linarith
    change (1 - 2 * c.sigmaX / (2 + c.sigmaX)) / (2 * c.sigmaX / (2 + c.sigmaX)) =
      (1 - c.sigmaX / 2) / c.sigmaX; field_simp; ring
  have hcoco_cancel : (1 / c.sigmaX - 1 / c.tauX) * D xG +
      (c.betaY / 2) * ‖g xG - g xStar‖ ^ 2 ≤ 0 := by
    rw [htau_rel1, hbetaY_eq]; have hmul := mul_le_mul_of_nonneg_left
      (bregman_cocoercive_of_hasLipschitzGrad hL hconv hsmooth xG xStar)
      (by positivity : (0 : ℝ) ≤ 1 / (4 * L))
    have hrhs : (1 / (4 * L)) * (2 * L * D xG) = (1 / 2) * D xG := by
      have := hL.ne'; field_simp; ring
    linarith [show (1 / (4 * L)) * ‖g xG - g xStar‖ ^ 2 =
      (1 / (2 * L) / 2) * ‖g xG - g xStar‖ ^ 2 by ring]
  have hstep_cancel : (-1 / (2 * c.etaX) + μ / 2 + 2 * c.etaY * LA) * ‖s'.x - s.x‖ ^ 2 +
      (L * c.sigmaX / 2) * ‖s'.x - s.x‖ ^ 2 = 0 := by
    rw [← add_mul]; have hden_pos : 0 < μ + 4 * c.etaY * LA + L * c.sigmaX := by positivity
    have hinv : 1 / (2 * c.etaX) = (μ + 4 * c.etaY * LA + L * c.sigmaX) / 2 := by
      change 1 / (2 * (1 / (μ + 4 * c.etaY * LA + L * c.sigmaX))) = _
      have := hden_pos.ne'; field_simp
    rw [show (-1 / (2 * c.etaX) + μ / 2 + 2 * c.etaY * LA) + L * c.sigmaX / 2 = 0 by
      rw [neg_div, hinv]; ring, zero_mul]
  have hx_contract : ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) - (μ / 2) * ‖s.x - xStar‖ ^ 2 ≤
      c.theta * (‖s.x - xStar‖ ^ 2 / (2 * c.etaX)) := by
    rw [show ‖s.x - xStar‖ ^ 2 / (2 * c.etaX) - (μ / 2) * ‖s.x - xStar‖ ^ 2 =
      (1 - c.etaX * μ) * (‖s.x - xStar‖ ^ 2 / (2 * c.etaX)) by have := hetaX_pos.ne'; field_simp]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) (by positivity)
  have hy_contract : ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) - (c.betaY * μA / 2) * ‖s.y - yStar‖ ^ 2 ≤
      c.theta * (‖s.y - yStar‖ ^ 2 / (2 * c.etaY)) := by
    rw [show ‖s.y - yStar‖ ^ 2 / (2 * c.etaY) - (c.betaY * μA / 2) * ‖s.y - yStar‖ ^ 2 =
      (1 - c.etaY * c.betaY * μA) * (‖s.y - yStar‖ ^ 2 / (2 * c.etaY)) by
        have := hetaY_pos.ne'; field_simp]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((min_le_right _ _).trans (min_le_left _ _)) 1) (by positivity)
  have hbreg_contract : ((1 - c.tauX) / c.tauX) * D s.xF ≤ c.theta * (D s.xF / c.sigmaX) := by
    have hDs_nn : 0 ≤ D s.xF := by
      dsimp only [D]; linarith [hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) s.xF]
    rw [htau_rel2, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((min_le_right _ _).trans (min_le_right _ _)) 1)
      (div_nonneg hDs_nn hsig_pos.le)
  dsimp only [s', xG, D] at hp hd hb ⊢; rw [halphaX_eq] at hp
  rw [apdgLyapunov_def, apdgLyapunov_def]
  exact apdg_lyapunov_scalar_combine hp hd hb hcoco_cancel hstep_cancel hx_contract hy_contract
    hbreg_contract ((sub_nonpos.2 (by positivity)).trans (by positivity))

/-- **Multi-step geometric Lyapunov convergence (`\mathcal{V}_k \le \theta^k \mathcal{V}_0`)** for
the canonical APDG iteration. -/
theorem apdgLyapunov_iter_le {μ L μA LA : ℝ} {F : X → ℝ} {g : X → X}
    {A : X →ₗ[ℝ] Y} {AT : Y →ₗ[ℝ] X} {S : Submodule ℝ Y} {xStar : X} {yStar : Y}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA_pos : 0 < μA) (hμALA : μA ≤ LA)
    (hstrong : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2)
    (hrange : LinearMap.range A ≤ S) (hμA : ∀ y ∈ S, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2)
    (hyStar : yStar ∈ S) (hxStar : A xStar = 0) (hKKT : g xStar + AT yStar = 0)
    (x0 : X) {y0 : Y} (hy0 : y0 ∈ S) (k : ℕ) :
    let c := apdgCanonicalConfig μ L μA LA; let seq := apdgIter c g A AT x0 y0
    apdgLyapunov c F g A xStar yStar (seq k) ≤
      c.theta ^ k * apdgLyapunov c F g A xStar yStar (seq 0) := by
  intro c seq; rcases apdgCanonicalConfig_isAdmissible hμ hμL hμA_pos hμALA with
    ⟨_, _, _, _, _, _, _, _, _, htheta_pos, _⟩
  induction k with
  | zero => simp
  | succ k ih =>
    exact (apdgLyapunov_step_le hμ hμL hμA_pos hμALA hstrong hsmooth hadj hLA hrange hμA
      hyStar hxStar hKKT x0 hy0 k).trans ((mul_le_mul_of_nonneg_left ih htheta_pos.le).trans_eq
        (by rw [pow_succ']; ring))

/-- **Explicit `N`-step primal accuracy, linear feasibility, and suboptimality guarantees** for
APDG: once `(1 - c.theta) * N ≥ log (max 1 (2 * c.etaX * V_0 / ε ^ 2))`, the `N`-th primal iterate
satisfies `‖x^N - xStar‖ ≤ ε`, `‖A x^N‖ ≤ √LA * ε`, and
`F x^N - F xStar ≤ ‖g xStar‖ * ε + (L / 2) * ε ^ 2` (`≤ (L / 2) * ε ^ 2` when `A x^N = 0`). -/
theorem apdgIter_accuracy_of_steps {μ L μA LA : ℝ} {F : X → ℝ} {g : X → X}
    {A : X →ₗ[ℝ] Y} {AT : Y →ₗ[ℝ] X} {S : Submodule ℝ Y} {xStar : X} {yStar : Y}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA_pos : 0 < μA) (hμALA : μA ≤ LA)
    (hstrong : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F g)
    (hadj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ) (hLA : ∀ x, ‖A x‖ ^ 2 ≤ LA * ‖x‖ ^ 2)
    (hrange : LinearMap.range A ≤ S) (hμA : ∀ y ∈ S, μA * ‖y‖ ^ 2 ≤ ‖AT y‖ ^ 2)
    (hyStar : yStar ∈ S) (hxStar : A xStar = 0) (hKKT : g xStar + AT yStar = 0)
    (x0 : X) {y0 : Y} (hy0 : y0 ∈ S) {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN : Real.log (max 1 (2 * (apdgCanonicalConfig μ L μA LA).etaX *
      apdgLyapunov (apdgCanonicalConfig μ L μA LA) F g A xStar yStar (apdgInit x0 y0) / ε ^ 2)) ≤
      (1 - (apdgCanonicalConfig μ L μA LA).theta) * (N : ℝ)) :
    let c := apdgCanonicalConfig μ L μA LA; let seq := apdgIter c g A AT x0 y0
    ‖(seq N).x - xStar‖ ≤ ε ∧ ‖A (seq N).x‖ ≤ Real.sqrt LA * ε ∧
      F (seq N).x - F xStar ≤ ‖g xStar‖ * ε + (L / 2) * ε ^ 2 ∧
      (A (seq N).x = 0 → F (seq N).x - F xStar ≤ (L / 2) * ε ^ 2) := by
  intro c seq; have hL := hμ.trans_le hμL; have hLA_pos := hμA_pos.trans_le hμALA
  rcases apdgCanonicalConfig_isAdmissible hμ hμL hμA_pos hμALA with
    ⟨hetaX_pos, hetaY_pos, _, _, _, _, _, ⟨hsig_pos, _⟩, _, htheta_pos, _⟩
  have hconv : ConvexOn ℝ Set.univ F := convexOn_of_strongConvexOn_nonneg hμ.le hstrong
  set V0 := apdgLyapunov c F g A xStar yStar (apdgInit x0 y0)
  have hV0_nn : 0 ≤ V0 := apdgLyapunov_nonneg A yStar hetaX_pos hetaY_pos hsig_pos
    (apdgCanonicalConfig_betaX μ L μA LA) hconv (hsmooth.hasFDerivAt xStar) (apdgInit x0 y0)
  set M := max 1 (2 * c.etaX * V0 / ε ^ 2)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have htheta_exp : c.theta ≤ Real.exp (-(1 - c.theta)) := by
    linarith [Real.add_one_le_exp (-(1 - c.theta))]
  have hpow_le : c.theta ^ N ≤ M⁻¹ := (pow_le_pow_left₀ htheta_pos.le htheta_exp N).trans <| by
    rw [← Real.exp_natCast_mul, show (N : ℝ) * -(1 - c.theta) = -(1 - c.theta) * N by ring,
      ← Real.exp_log hM_pos, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  have hdist_sq : ‖(seq N).x - xStar‖ ^ 2 ≤ ε ^ 2 := by
    have hx_le := norm_sub_x_sq_le_apdgLyapunov A yStar hetaX_pos hetaY_pos hsig_pos
      (apdgCanonicalConfig_betaX μ L μA LA) hconv (hsmooth.hasFDerivAt xStar) (seq N)
    have hiter : apdgLyapunov c F g A xStar yStar (seq N) ≤ c.theta ^ N * V0 :=
      apdgLyapunov_iter_le hμ hμL hμA_pos hμALA hstrong hsmooth hadj hLA hrange
        hμA hyStar hxStar hKKT x0 hy0 N
    have h2eta_le_M : 2 * c.etaX * V0 ≤ M * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).1 (le_max_right 1 _)
    exact hx_le.trans <| (mul_le_mul_of_nonneg_left hiter (by positivity)).trans <| by
      rw [show 2 * c.etaX * (c.theta ^ N * V0) = c.theta ^ N * (2 * c.etaX * V0) by ring]
      exact (mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans
        ((mul_le_mul_of_nonneg_left h2eta_le_M (inv_nonneg.2 hM_pos.le)).trans_eq
          (inv_mul_cancel_left₀ hM_pos.ne' (ε ^ 2)))
  have hdist : ‖(seq N).x - xStar‖ ≤ ε := (sq_le_sq₀ (norm_nonneg _) hε.le).1 hdist_sq
  have hfeas : ‖A (seq N).x‖ ≤ Real.sqrt LA * ε := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    (by rw [show A (seq N).x = A ((seq N).x - xStar) by rw [map_sub, hxStar, sub_zero], mul_pow,
          Real.sq_sqrt hLA_pos.le]
        exact (hLA ((seq N).x - xStar)).trans (mul_le_mul_of_nonneg_left hdist_sq hLA_pos.le))
  have hsm_N := hsmooth.apply_le_add_inner_add_div_norm_sq xStar (seq N).x
  have hquad : L / 2 * ‖(seq N).x - xStar‖ ^ 2 ≤ (L / 2) * ε ^ 2 :=
    mul_le_mul_of_nonneg_left hdist_sq (by positivity)
  have hgap : F (seq N).x - F xStar ≤ ‖g xStar‖ * ε + (L / 2) * ε ^ 2 := by
    have hin := (real_inner_le_norm (g xStar) ((seq N).x - xStar)).trans
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
    linarith
  refine ⟨hdist, hfeas, hgap, fun hAx0 ↦ ?_⟩
  linarith [show ⟪g xStar, (seq N).x - xStar⟫_ℝ = 0 by
    rw [eq_neg_of_add_eq_zero_left hKKT, inner_neg_left,
      real_inner_comm ((seq N).x - xStar) (AT yStar), ← hadj, map_sub, hAx0, hxStar,
      sub_self, inner_zero_left, neg_zero]]

end Lyapunov

/-! ### Concrete non-vacuity witness on `ℝ` -/

section RealWitness

/-- Exact evaluation of `apdgCanonicalConfig 1 1 1 1`, yielding `theta = 3 / 4`. -/
theorem apdgCanonicalConfig_one : apdgCanonicalConfig 1 1 1 1 =
    { etaX := 1 / 4, etaY := 1 / 2, alphaX := 1, betaX := 1, betaY := 1 / 2,
      tauX := 2 / 3, tauY := 1 / 2, sigmaX := 1, sigmaY := 1 / 2, theta := 3 / 4 } := by
  rw [apdgCanonicalConfig_def]; ext <;> simp <;> norm_num

/-- **Concrete APDG witness on `ℝ`**: for `F(x) = x ^ 2 / 2` (`g = id`, `μ = L = 1`),
`A = AT = LinearMap.id` (`μA = LA = 1`), KKT point `(xStar, yStar) = (0, 0)`, and initialization
`(x0, y0) = (1, 0)`, the initial Lyapunov potential equals `3`, `theta = 3 / 4`, and for every
`k : ℕ`, `apdgLyapunov ... (seq k) ≤ (3 / 4) ^ k * 3` and `‖(seq k).x‖ ^ 2 ≤ (3 / 2) * (3 / 4) ^ k`.
-/
theorem apdg_real_quadratic_witness :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2; let c := apdgCanonicalConfig 1 1 1 1
    let seq := apdgIter c id LinearMap.id LinearMap.id (1 : ℝ) (0 : ℝ)
    StrongConvexOn Set.univ 1 F ∧ TauCeti.HasLipschitzGrad 1 F id ∧ c.IsAdmissible ∧
      c.theta = 3 / 4 ∧
      apdgLyapunov c F id LinearMap.id (0 : ℝ) (0 : ℝ) (apdgInit (1 : ℝ) (0 : ℝ)) = 3 ∧
      ∀ k : ℕ, apdgLyapunov c F id LinearMap.id (0 : ℝ) (0 : ℝ) (seq k) ≤ (3 / 4 : ℝ) ^ k * 3 ∧
        ‖(seq k).x‖ ^ 2 ≤ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by
  intro F c seq; have hstrong : StrongConvexOn Set.univ 1 F := by
    rw [strongConvexOn_iff_convex, show (fun x : ℝ ↦ F x - (1 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 by
      ext x; simp only [F, Real.norm_eq_abs, sq_abs]; ring]; exact convexOn_const 0 convex_univ
  have hsmooth : TauCeti.HasLipschitzGrad 1 F id := by
    rw [show F = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 by ext x; simp [F, Real.norm_eq_abs]]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hadm := apdgCanonicalConfig_isAdmissible (μ := 1) (L := 1) (μA := 1) (LA := 1)
    zero_lt_one le_rfl zero_lt_one le_rfl
  have hadm' : c.IsAdmissible := hadm
  rcases hadm' with ⟨hetaX_pos, hetaY_pos, _, _, _, _, _, ⟨hsig_pos, _⟩, _, _, _⟩
  have htheta : c.theta = 3 / 4 := by
    change (apdgCanonicalConfig 1 1 1 1).theta = 3 / 4; rw [apdgCanonicalConfig_one]
  have hetaX : c.etaX = 1 / 4 := by
    change (apdgCanonicalConfig 1 1 1 1).etaX = 1 / 4; rw [apdgCanonicalConfig_one]
  have hV0 : apdgLyapunov c F id LinearMap.id (0 : ℝ) (0 : ℝ) (apdgInit (1 : ℝ) (0 : ℝ)) = 3 := by
    dsimp only [c, F]; rw [apdgLyapunov_def, apdgCanonicalConfig_one]; simp; norm_num
  refine ⟨hstrong, hsmooth, hadm, htheta, hV0, fun k ↦ ?_⟩
  have hiter : apdgLyapunov c F id LinearMap.id (0 : ℝ) (0 : ℝ) (seq k) ≤
      c.theta ^ k * apdgLyapunov c F id LinearMap.id (0 : ℝ) (0 : ℝ) (seq 0) :=
    apdgLyapunov_iter_le (A := LinearMap.id) (AT := LinearMap.id) (S := (⊤ : Submodule ℝ ℝ))
      (xStar := (0 : ℝ)) (yStar := (0 : ℝ)) (y0 := (0 : ℝ)) zero_lt_one le_rfl zero_lt_one le_rfl
      hstrong hsmooth (fun _ _ ↦ rfl) (fun x ↦ by simp) le_top (fun y _ ↦ by simp) Submodule.mem_top
      rfl (by simp) (1 : ℝ) Submodule.mem_top k
  have hVk : apdgLyapunov c F id LinearMap.id (0 : ℝ) (0 : ℝ) (seq k) ≤ (3 / 4 : ℝ) ^ k * 3 := by
    have hseq0 : seq 0 = apdgInit (1 : ℝ) (0 : ℝ) := rfl; rwa [hseq0, htheta, hV0] at hiter
  have hconv : ConvexOn ℝ Set.univ F := convexOn_of_strongConvexOn_nonneg zero_le_one hstrong
  have hx_sq := norm_sub_x_sq_le_apdgLyapunov LinearMap.id (0 : ℝ) hetaX_pos hetaY_pos hsig_pos
    (apdgCanonicalConfig_betaX 1 1 1 1) hconv (hsmooth.hasFDerivAt 0) (seq k)
  rw [sub_zero, hetaX] at hx_sq; exact ⟨hVk, by linarith⟩

end RealWitness

end Optimization

end
