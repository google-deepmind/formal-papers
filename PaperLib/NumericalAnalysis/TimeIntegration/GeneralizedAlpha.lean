module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Chung–Hulbert Generalized-$\alpha$ Scheme and Effective Mass Operators

This module develops the parameter hierarchy, $\alpha$-level affine combinations, Newmark
predictor-corrector kinematics, and displacement-form and acceleration-form effective mass
operators for the Chung–Hulbert generalized-$\alpha$ time-integration scheme for second-order
evolution systems, together with symmetry, coercivity, strict positive definiteness, predictor-
corrector system equivalences, and nontrivial parameter predicate witnesses.

## Main declarations

- `GeneralizedAlphaScheme`, `newmarkScheme`, `averageAccelerationScheme`, `chungHulbertScheme`
- `GeneralizedAlphaScheme.IsNewmark`, `GeneralizedAlphaScheme.IsSecondOrder`,
  `GeneralizedAlphaScheme.IsAdmissible`
- `alphaCombo`, `GeneralizedAlphaScheme.alphaMCombo`, `GeneralizedAlphaScheme.alphaFCombo`,
  `GeneralizedAlphaScheme.alphaTime`
- `GeneralizedAlphaScheme.displUpdate`, `GeneralizedAlphaScheme.velUpdate`,
  `GeneralizedAlphaScheme.displPred`, `GeneralizedAlphaScheme.velPred`,
  `GeneralizedAlphaScheme.displCorr`, `GeneralizedAlphaScheme.velCorr`,
  `GeneralizedAlphaScheme.displToAccel`, `GeneralizedAlphaScheme.displToVel`
- `GeneralizedAlphaScheme.effectiveMassMatrix`, `GeneralizedAlphaScheme.accelEffectiveMatrix`,
  `GeneralizedAlphaScheme.generalizedAlphaLHS`, `GeneralizedAlphaScheme.accelEffectiveRHS`,
  `GeneralizedAlphaScheme.displEffectiveRHS`
- `GeneralizedAlphaScheme.exists_isNewmark`, `GeneralizedAlphaScheme.exists_not_isNewmark`,
  `GeneralizedAlphaScheme.exists_isSecondOrder`, `GeneralizedAlphaScheme.exists_not_isSecondOrder`,
  `GeneralizedAlphaScheme.exists_isAdmissible`, `GeneralizedAlphaScheme.exists_not_isAdmissible`
-/

@[expose] public section

open scoped Matrix

section ParametersAndKinematics

/-- Scheme parameters $(\beta, \gamma, \alpha_m, \alpha_f, \Delta t)$ for the Chung–Hulbert
generalized-$\alpha$ and Newmark-$\beta$ second-order time-integration schemes over $R$. -/
@[ext] structure GeneralizedAlphaScheme (R : Type*) where
  /-- The Newmark displacement quadrature weight $\beta$. -/
  beta : R
  /-- The Newmark velocity quadrature weight $\gamma$. -/
  gamma : R
  /-- The inertial generalized-$\alpha$ averaging weight $\alpha_m$. -/
  alphaM : R
  /-- The internal/external force generalized-$\alpha$ averaging weight $\alpha_f$. -/
  alphaF : R
  /-- The time step size $\Delta t$. -/
  dt : R

/-- Classical Newmark-$\beta$ scheme $(\beta, \gamma, 0, 0, \Delta t)$ over a type $R$ with zero,
obtained by setting $\alpha_m = 0$ and $\alpha_f = 0$. -/
def newmarkScheme {R : Type*} [Zero R] (beta gamma dt : R) : GeneralizedAlphaScheme R :=
  ⟨beta, gamma, 0, 0, dt⟩

/-- Definitional unfolding of `newmarkScheme`. -/
lemma newmarkScheme_def {R : Type*} [Zero R] (beta gamma dt : R) :
    newmarkScheme beta gamma dt = ⟨beta, gamma, 0, 0, dt⟩ := rfl

/-- The displacement quadrature weight $\beta$ of `newmarkScheme`. -/
@[simp, grind =] lemma newmarkScheme_beta {R : Type*} [Zero R] (beta gamma dt : R) :
    (newmarkScheme beta gamma dt).beta = beta := rfl

/-- The velocity quadrature weight $\gamma$ of `newmarkScheme`. -/
@[simp, grind =] lemma newmarkScheme_gamma {R : Type*} [Zero R] (beta gamma dt : R) :
    (newmarkScheme beta gamma dt).gamma = gamma := rfl

/-- The inertial averaging weight $\alpha_m = 0$ of `newmarkScheme`. -/
@[simp, grind =] lemma newmarkScheme_alphaM {R : Type*} [Zero R] (beta gamma dt : R) :
    (newmarkScheme beta gamma dt).alphaM = 0 := rfl

/-- The force/state averaging weight $\alpha_f = 0$ of `newmarkScheme`. -/
@[simp, grind =] lemma newmarkScheme_alphaF {R : Type*} [Zero R] (beta gamma dt : R) :
    (newmarkScheme beta gamma dt).alphaF = 0 := rfl

/-- The time step size $\Delta t$ of `newmarkScheme`. -/
@[simp, grind =] lemma newmarkScheme_dt {R : Type*} [Zero R] (beta gamma dt : R) :
    (newmarkScheme beta gamma dt).dt = dt := rfl

/-- Classical constant-average-acceleration (trapezoidal) Newmark scheme with $\beta = 1/4$,
$\gamma = 1/2$, and $\alpha_m = \alpha_f = 0$ over a division ring $R$. -/
def averageAccelerationScheme {R : Type*} [DivisionRing R] (dt : R) : GeneralizedAlphaScheme R :=
  newmarkScheme (1 / 4) (1 / 2) dt

/-- Definitional unfolding of `averageAccelerationScheme`. -/
lemma averageAccelerationScheme_def {R : Type*} [DivisionRing R] (dt : R) :
    averageAccelerationScheme dt = newmarkScheme (1 / 4) (1 / 2) dt := rfl

/-- The displacement quadrature weight $\beta = 1/4$ of `averageAccelerationScheme`. -/
@[simp, grind =] lemma averageAccelerationScheme_beta {R : Type*} [DivisionRing R] (dt : R) :
    (averageAccelerationScheme dt).beta = 1 / 4 := rfl

/-- The velocity quadrature weight $\gamma = 1/2$ of `averageAccelerationScheme`. -/
@[simp, grind =] lemma averageAccelerationScheme_gamma {R : Type*} [DivisionRing R] (dt : R) :
    (averageAccelerationScheme dt).gamma = 1 / 2 := rfl

/-- The inertial averaging weight $\alpha_m = 0$ of `averageAccelerationScheme`. -/
@[simp, grind =] lemma averageAccelerationScheme_alphaM {R : Type*} [DivisionRing R] (dt : R) :
    (averageAccelerationScheme dt).alphaM = 0 := rfl

/-- The force/state averaging weight $\alpha_f = 0$ of `averageAccelerationScheme`. -/
@[simp, grind =] lemma averageAccelerationScheme_alphaF {R : Type*} [DivisionRing R] (dt : R) :
    (averageAccelerationScheme dt).alphaF = 0 := rfl

/-- The time step size $\Delta t$ of `averageAccelerationScheme`. -/
@[simp, grind =] lemma averageAccelerationScheme_dt {R : Type*} [DivisionRing R] (dt : R) :
    (averageAccelerationScheme dt).dt = dt := rfl

/-- Chung–Hulbert generalized-$\alpha$ spectral scheme over a field $R$ parameterized by the
high-frequency spectral radius $\rho_\infty \in R$ and time step $\Delta t \in R$:
$\alpha_m = \frac{2\rho_\infty - 1}{\rho_\infty + 1}$,
$\alpha_f = \frac{\rho_\infty}{\rho_\infty + 1}$,
$\gamma = \frac{1}{2} - \alpha_m + \alpha_f$, and
$\beta = \frac{1}{4}(1 - \alpha_m + \alpha_f)^2$. -/
def chungHulbertScheme {R : Type*} [Field R] (rhoInf dt : R) : GeneralizedAlphaScheme R :=
  let am := (2 * rhoInf - 1) / (rhoInf + 1)
  let af := rhoInf / (rhoInf + 1)
  ⟨(1 / 4) * (1 - am + af) ^ 2, 1 / 2 - am + af, am, af, dt⟩

/-- Definitional unfolding of `chungHulbertScheme`. -/
lemma chungHulbertScheme_def {R : Type*} [Field R] (rhoInf dt : R) :
    chungHulbertScheme rhoInf dt =
      ⟨(1 / 4) * (1 - (2 * rhoInf - 1) / (rhoInf + 1) + rhoInf / (rhoInf + 1)) ^ 2,
        1 / 2 - (2 * rhoInf - 1) / (rhoInf + 1) + rhoInf / (rhoInf + 1),
        (2 * rhoInf - 1) / (rhoInf + 1), rhoInf / (rhoInf + 1), dt⟩ := rfl

/-- The displacement quadrature weight $\beta$ of `chungHulbertScheme`. -/
@[simp, grind =] lemma chungHulbertScheme_beta {R : Type*} [Field R] (rhoInf dt : R) :
    (chungHulbertScheme rhoInf dt).beta =
      (1 / 4) * (1 - (2 * rhoInf - 1) / (rhoInf + 1) + rhoInf / (rhoInf + 1)) ^ 2 := rfl

/-- The velocity quadrature weight $\gamma$ of `chungHulbertScheme`. -/
@[simp, grind =] lemma chungHulbertScheme_gamma {R : Type*} [Field R] (rhoInf dt : R) :
    (chungHulbertScheme rhoInf dt).gamma =
      1 / 2 - (2 * rhoInf - 1) / (rhoInf + 1) + rhoInf / (rhoInf + 1) := rfl

/-- The inertial averaging weight $\alpha_m$ of `chungHulbertScheme`. -/
@[simp, grind =] lemma chungHulbertScheme_alphaM {R : Type*} [Field R] (rhoInf dt : R) :
    (chungHulbertScheme rhoInf dt).alphaM = (2 * rhoInf - 1) / (rhoInf + 1) := rfl

/-- The force/state averaging weight $\alpha_f$ of `chungHulbertScheme`. -/
@[simp, grind =] lemma chungHulbertScheme_alphaF {R : Type*} [Field R] (rhoInf dt : R) :
    (chungHulbertScheme rhoInf dt).alphaF = rhoInf / (rhoInf + 1) := rfl

/-- The time step size $\Delta t$ of `chungHulbertScheme`. -/
@[simp, grind =] lemma chungHulbertScheme_dt {R : Type*} [Field R] (rhoInf dt : R) :
    (chungHulbertScheme rhoInf dt).dt = dt := rfl

/-- The $\alpha$-level affine combination $X_{n+1-\alpha} = (1 - \alpha) X_{n+1} + \alpha X_n$ of a
prior state $x_n$ and next state $x_{n+1}$ in an $R$-module $E$. -/
def alphaCombo {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] (alpha : R)
    (x_n x_n1 : E) : E := (1 - alpha) • x_n1 + alpha • x_n

/-- Function-level unfolding of `alphaCombo`. -/
lemma alphaCombo_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] (alpha : R) :
    alphaCombo (E := E) alpha = fun x_n x_n1 ↦ (1 - alpha) • x_n1 + alpha • x_n := rfl

/-- Pointwise evaluation of `alphaCombo`. -/
@[grind =] lemma alphaCombo_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] (alpha : R)
    (x_n x_n1 : E) : alphaCombo alpha x_n x_n1 = (1 - alpha) • x_n1 + alpha • x_n := rfl

/-- At $\alpha = 0$, the $\alpha$-level affine combination evaluates to the next state $X_{n+1}$. -/
@[simp, grind =] theorem alphaCombo_zero {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (x_n x_n1 : E) : alphaCombo (0 : R) x_n x_n1 = x_n1 := by simp [alphaCombo_apply]

/-- At $\alpha = 1$, the $\alpha$-level affine combination evaluates to the prior state $X_n$. -/
@[simp, grind =] theorem alphaCombo_one {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (x_n x_n1 : E) : alphaCombo (1 : R) x_n x_n1 = x_n := by simp [alphaCombo_apply]

/-- When $x_n = x_{n+1} = x$, the $\alpha$-level affine combination reproduces $x$. -/
@[simp, grind =] theorem alphaCombo_self {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (alpha : R) (x : E) : alphaCombo alpha x x = x := by
  rw [alphaCombo_apply, ← add_smul, sub_add_cancel, one_smul]

/-- Every $R$-linear map $L : E \to_R F$ commutes with `alphaCombo`. -/
theorem map_alphaCombo {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F]
    [Module R F] (L : E →ₗ[R] F) (alpha : R) (x_n x_n1 : E) :
    L (alphaCombo alpha x_n x_n1) = alphaCombo alpha (L x_n) (L x_n1) := by simp [alphaCombo_apply]

/-- Matrix-vector multiplication distributes across `alphaCombo` over a commutative ring. -/
theorem mulVec_alphaCombo {ι R : Type*} [Fintype ι] [CommRing R] (M : Matrix ι ι R) (alpha : R)
    (x_n x_n1 : ι → R) :
    M *ᵥ alphaCombo alpha x_n x_n1 = alphaCombo alpha (M *ᵥ x_n) (M *ᵥ x_n1) := by
  simp [alphaCombo_apply, Matrix.mulVec_add, Matrix.mulVec_smul]

namespace GeneralizedAlphaScheme

/-- Predicate stating that a generalized-$\alpha$ scheme reduces to the classical Newmark-$\beta$
scheme ($\alpha_m = 0$ and $\alpha_f = 0$). -/
def IsNewmark {R : Type*} [Zero R] (p : GeneralizedAlphaScheme R) : Prop :=
  p.alphaM = 0 ∧ p.alphaF = 0

/-- Definitional unfolding of `GeneralizedAlphaScheme.IsNewmark`. -/
lemma isNewmark_def {R : Type*} [Zero R] (p : GeneralizedAlphaScheme R) :
    p.IsNewmark = (p.alphaM = 0 ∧ p.alphaF = 0) := rfl

/-- Unfolding characterization of `GeneralizedAlphaScheme.IsNewmark`. -/
@[grind =] lemma isNewmark_iff {R : Type*} [Zero R] (p : GeneralizedAlphaScheme R) :
    p.IsNewmark ↔ p.alphaM = 0 ∧ p.alphaF = 0 := Iff.rfl

/-- First projection of `GeneralizedAlphaScheme.IsNewmark`: $\alpha_m = 0$. -/
lemma IsNewmark.alphaM_eq_zero {R : Type*} [Zero R] {p : GeneralizedAlphaScheme R}
    (hp : p.IsNewmark) : p.alphaM = 0 := hp.1

/-- Second projection of `GeneralizedAlphaScheme.IsNewmark`: $\alpha_f = 0$. -/
lemma IsNewmark.alphaF_eq_zero {R : Type*} [Zero R] {p : GeneralizedAlphaScheme R}
    (hp : p.IsNewmark) : p.alphaF = 0 := hp.2

/-- Every scheme constructed via `newmarkScheme` satisfies `GeneralizedAlphaScheme.IsNewmark`. -/
theorem isNewmark_newmarkScheme {R : Type*} [Zero R] (beta gamma dt : R) :
    (newmarkScheme beta gamma dt).IsNewmark := ⟨rfl, rfl⟩

/-- `averageAccelerationScheme` satisfies `GeneralizedAlphaScheme.IsNewmark`. -/
theorem isNewmark_averageAccelerationScheme {R : Type*} [DivisionRing R] (dt : R) :
    (averageAccelerationScheme dt).IsNewmark := ⟨rfl, rfl⟩

/-- Predicate stating that a generalized-$\alpha$ scheme over a division ring $R$ satisfies the
Chung–Hulbert second-order accuracy condition $\gamma = \frac{1}{2} - \alpha_m + \alpha_f$. -/
def IsSecondOrder {R : Type*} [DivisionRing R] (p : GeneralizedAlphaScheme R) : Prop :=
  p.gamma = 1 / 2 - p.alphaM + p.alphaF

/-- Definitional unfolding of `GeneralizedAlphaScheme.IsSecondOrder`. -/
lemma isSecondOrder_def {R : Type*} [DivisionRing R] (p : GeneralizedAlphaScheme R) :
    p.IsSecondOrder = (p.gamma = 1 / 2 - p.alphaM + p.alphaF) := rfl

/-- Unfolding characterization of `GeneralizedAlphaScheme.IsSecondOrder`. -/
@[grind =] lemma isSecondOrder_iff {R : Type*} [DivisionRing R]
    (p : GeneralizedAlphaScheme R) :
    p.IsSecondOrder ↔ p.gamma = 1 / 2 - p.alphaM + p.alphaF := Iff.rfl

/-- For a classical Newmark scheme ($\alpha_m = \alpha_f = 0$), the second-order accuracy condition
reduces to $\gamma = 1/2$. -/
theorem IsNewmark.isSecondOrder_iff {R : Type*} [DivisionRing R] {p : GeneralizedAlphaScheme R}
    (hp : p.IsNewmark) : p.IsSecondOrder ↔ p.gamma = 1 / 2 := by
  rw [GeneralizedAlphaScheme.isSecondOrder_iff, hp.alphaM_eq_zero, hp.alphaF_eq_zero, sub_zero,
    add_zero]

/-- `averageAccelerationScheme` satisfies `GeneralizedAlphaScheme.IsSecondOrder`. -/
theorem isSecondOrder_averageAccelerationScheme {R : Type*} [DivisionRing R] (dt : R) :
    (averageAccelerationScheme dt).IsSecondOrder := by simp [isSecondOrder_iff]

/-- Every `chungHulbertScheme` over a field $R$ satisfies `GeneralizedAlphaScheme.IsSecondOrder`. -/
theorem isSecondOrder_chungHulbertScheme {R : Type*} [Field R] (rhoInf dt : R) :
    (chungHulbertScheme rhoInf dt).IsSecondOrder := rfl

/-- Admissibility mixin class for generalized-$\alpha$ time-stepping parameters over a preordered
type $R$ with $0$ and $1$: $\beta > 0$, $\gamma \ge 0$, $\Delta t > 0$, $\alpha_m < 1$, and
$\alpha_f \le 1$. -/
class IsAdmissible {R : Type*} [Zero R] [One R] [Preorder R]
    (p : GeneralizedAlphaScheme R) : Prop where
  /-- Positivity of the Newmark displacement quadrature weight $\beta > 0$. -/
  beta_pos : 0 < p.beta
  /-- Nonnegativity of the Newmark velocity quadrature weight $\gamma \ge 0$. -/
  gamma_nonneg : 0 ≤ p.gamma
  /-- Positivity of the time step size $\Delta t > 0$. -/
  dt_pos : 0 < p.dt
  /-- Strict upper bound $\alpha_m < 1$ on the inertial averaging weight. -/
  alphaM_lt_one : p.alphaM < 1
  /-- Upper bound $\alpha_f \le 1$ on the force/state averaging weight. -/
  alphaF_le_one : p.alphaF ≤ 1

/-- Unfolding characterization of `GeneralizedAlphaScheme.IsAdmissible`. -/
@[grind =] lemma isAdmissible_iff {R : Type*} [Zero R] [One R] [Preorder R]
    (p : GeneralizedAlphaScheme R) :
    p.IsAdmissible ↔ 0 < p.beta ∧ 0 ≤ p.gamma ∧ 0 < p.dt ∧ p.alphaM < 1 ∧ p.alphaF ≤ 1 :=
  ⟨fun h ↦ ⟨h.beta_pos, h.gamma_nonneg, h.dt_pos, h.alphaM_lt_one, h.alphaF_le_one⟩, fun h ↦ ⟨h.1,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Strict positivity $1 - \alpha_m > 0$ for admissible generalized-$\alpha$ schemes. -/
theorem IsAdmissible.one_sub_alphaM_pos {R : Type*} [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {p : GeneralizedAlphaScheme R} (hp : p.IsAdmissible) : 0 < 1 - p.alphaM :=
  sub_pos.mpr hp.alphaM_lt_one

/-- Nonnegativity $1 - \alpha_f \ge 0$ for admissible generalized-$\alpha$ schemes. -/
theorem IsAdmissible.one_sub_alphaF_nonneg {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] {p : GeneralizedAlphaScheme R} (hp : p.IsAdmissible) :
    0 ≤ 1 - p.alphaF := sub_nonneg.mpr hp.alphaF_le_one

/-- Nonvanishing $\beta \ne 0$ for admissible generalized-$\alpha$ schemes. -/
theorem IsAdmissible.beta_ne_zero {R : Type*} [Zero R] [One R] [PartialOrder R]
    {p : GeneralizedAlphaScheme R} (hp : p.IsAdmissible) : p.beta ≠ 0 := hp.beta_pos.ne'

/-- Nonvanishing $\Delta t \ne 0$ for admissible generalized-$\alpha$ schemes. -/
theorem IsAdmissible.dt_ne_zero {R : Type*} [Zero R] [One R] [PartialOrder R]
    {p : GeneralizedAlphaScheme R} (hp : p.IsAdmissible) : p.dt ≠ 0 := hp.dt_pos.ne'

/-- The real constant-average-acceleration Newmark scheme is admissible whenever $\Delta t > 0$. -/
theorem isAdmissible_averageAccelerationScheme {dt : ℝ} (hdt : 0 < dt) :
    (averageAccelerationScheme dt).IsAdmissible := by
  refine ⟨by norm_num [averageAccelerationScheme_beta],
    by norm_num [averageAccelerationScheme_gamma], hdt,
    by norm_num [averageAccelerationScheme_alphaM],
    by norm_num [averageAccelerationScheme_alphaF]⟩

/-- At unit time step $\Delta t = 1$, the real average-acceleration Newmark scheme satisfies
`GeneralizedAlphaScheme.IsAdmissible`. -/
scoped instance instIsAdmissibleAverageAccelerationSchemeOne :
    (averageAccelerationScheme (1 : ℝ)).IsAdmissible :=
  isAdmissible_averageAccelerationScheme one_pos

/-- For any $\rho_\infty \in [0, 1]$ and $\Delta t > 0$, the real Chung–Hulbert spectral scheme is
admissible. -/
theorem isAdmissible_chungHulbertScheme {rhoInf dt : ℝ} (hrho0 : 0 ≤ rhoInf) (hrho1 : rhoInf ≤ 1)
    (hdt : 0 < dt) : (chungHulbertScheme rhoInf dt).IsAdmissible := by
  have hden : 0 < rhoInf + 1 := by linarith
  have hdiff : 1 - (2 * rhoInf - 1) / (rhoInf + 1) + rhoInf / (rhoInf + 1) =
      2 / (rhoInf + 1) := by field_simp [hden.ne']; ring
  refine ⟨?_, ?_, hdt, ?_, ?_⟩
  · simp only [chungHulbertScheme_beta, hdiff]; positivity
  · simp only [chungHulbertScheme_gamma]
    have hgamma : 1 / 2 - (2 * rhoInf - 1) / (rhoInf + 1) + rhoInf / (rhoInf + 1) =
        (3 - rhoInf) / (2 * (rhoInf + 1)) := by field_simp [hden.ne']; ring
    rw [hgamma]; exact div_nonneg (by linarith) (by linarith)
  · simp only [chungHulbertScheme_alphaM]; rw [div_lt_iff₀ hden]; linarith
  · simp only [chungHulbertScheme_alphaF]; rw [div_le_iff₀ hden]; linarith

/-- Inertial $\alpha_m$-level combination $(1 - \alpha_m) X_{n+1} + \alpha_m X_n$. -/
def alphaMCombo {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (x_n x_n1 : E) : E := alphaCombo p.alphaM x_n x_n1

/-- Function-level unfolding of `GeneralizedAlphaScheme.alphaMCombo`. -/
lemma alphaMCombo_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.alphaMCombo (E := E) = alphaCombo p.alphaM := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.alphaMCombo`. -/
@[simp, grind =] lemma alphaMCombo_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (x_n x_n1 : E) :
    p.alphaMCombo x_n x_n1 = (1 - p.alphaM) • x_n1 + p.alphaM • x_n := rfl

/-- Force/state $\alpha_f$-level combination $(1 - \alpha_f) X_{n+1} + \alpha_f X_n$. -/
def alphaFCombo {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (x_n x_n1 : E) : E := alphaCombo p.alphaF x_n x_n1

/-- Function-level unfolding of `GeneralizedAlphaScheme.alphaFCombo`. -/
lemma alphaFCombo_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.alphaFCombo (E := E) = alphaCombo p.alphaF := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.alphaFCombo`. -/
@[simp, grind =] lemma alphaFCombo_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (x_n x_n1 : E) :
    p.alphaFCombo x_n x_n1 = (1 - p.alphaF) • x_n1 + p.alphaF • x_n := rfl

/-- Intermediate $\alpha_f$-level time point $(1 - \alpha_f) t_{n+1} + \alpha_f t_n$. -/
def alphaTime {R : Type*} [Ring R] (p : GeneralizedAlphaScheme R) (t_n t_n1 : R) : R :=
  (1 - p.alphaF) * t_n1 + p.alphaF * t_n

/-- Function-level unfolding of `GeneralizedAlphaScheme.alphaTime`. -/
lemma alphaTime_def {R : Type*} [Ring R] (p : GeneralizedAlphaScheme R) :
    p.alphaTime = fun t_n t_n1 ↦ (1 - p.alphaF) * t_n1 + p.alphaF * t_n := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.alphaTime`. -/
@[simp, grind =] lemma alphaTime_apply {R : Type*} [Ring R] (p : GeneralizedAlphaScheme R)
    (t_n t_n1 : R) : p.alphaTime t_n t_n1 = (1 - p.alphaF) * t_n1 + p.alphaF * t_n := rfl

/-- For a uniform time step $t_{n+1} = t_n + \Delta t$ over a commutative ring $R$,
$t_{n+1-\alpha_f} = t_n + (1 - \alpha_f)\Delta t$. -/
theorem alphaTime_add_dt {R : Type*} [CommRing R] (p : GeneralizedAlphaScheme R) (t_n : R) :
    p.alphaTime t_n (t_n + p.dt) = t_n + (1 - p.alphaF) * p.dt := by rw [alphaTime_apply]; ring

/-- Reduction of `alphaMCombo` to $X_{n+1}$ when `IsNewmark` holds ($\alpha_m = \alpha_f = 0$). -/
theorem IsNewmark.alphaMCombo_eq {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hp : p.IsNewmark) (x_n x_n1 : E) :
    p.alphaMCombo x_n x_n1 = x_n1 := by rw [alphaMCombo_def, hp.alphaM_eq_zero, alphaCombo_zero]

/-- Reduction of `alphaFCombo` to $X_{n+1}$ when `IsNewmark` holds ($\alpha_m = \alpha_f = 0$). -/
theorem IsNewmark.alphaFCombo_eq {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hp : p.IsNewmark) (x_n x_n1 : E) :
    p.alphaFCombo x_n x_n1 = x_n1 := by rw [alphaFCombo_def, hp.alphaF_eq_zero, alphaCombo_zero]

/-- Reduction of `alphaTime` to $t_{n+1}$ when `IsNewmark` holds ($\alpha_m = \alpha_f = 0$). -/
theorem IsNewmark.alphaTime_eq {R : Type*} [Ring R] {p : GeneralizedAlphaScheme R}
    (hp : p.IsNewmark) (t_n t_n1 : R) : p.alphaTime t_n t_n1 = t_n1 := by
  simp [alphaTime_apply, hp.alphaF_eq_zero]

/-- Newmark displacement kinematic update
$U_n + \Delta t\,V_n + \frac{\Delta t^2}{2}((1 - 2\beta) A_n + 2\beta A_{n+1})$. -/
def displUpdate {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_n v_n a_n a_n1 : E) : E :=
  u_n + p.dt • v_n + (p.dt ^ 2 / 2) • ((1 - 2 * p.beta) • a_n + (2 * p.beta) • a_n1)

/-- Function-level unfolding of `GeneralizedAlphaScheme.displUpdate`. -/
lemma displUpdate_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.displUpdate (E := E) = fun u_n v_n a_n a_n1 ↦
      u_n + p.dt • v_n + (p.dt ^ 2 / 2) • ((1 - 2 * p.beta) • a_n + (2 * p.beta) • a_n1) := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.displUpdate`. -/
@[simp, grind =] lemma displUpdate_apply {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_n v_n a_n a_n1 : E) : p.displUpdate u_n v_n a_n a_n1 =
      u_n + p.dt • v_n + (p.dt ^ 2 / 2) • ((1 - 2 * p.beta) • a_n + (2 * p.beta) • a_n1) := rfl

/-- Newmark velocity kinematic update $V_n + \Delta t((1 - \gamma) A_n + \gamma A_{n+1})$. -/
def velUpdate {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (v_n a_n a_n1 : E) : E :=
  v_n + p.dt • ((1 - p.gamma) • a_n + p.gamma • a_n1)

/-- Function-level unfolding of `GeneralizedAlphaScheme.velUpdate`. -/
lemma velUpdate_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.velUpdate (E := E) = fun v_n a_n a_n1 ↦
      v_n + p.dt • ((1 - p.gamma) • a_n + p.gamma • a_n1) := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.velUpdate`. -/
@[simp, grind =] lemma velUpdate_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (v_n a_n a_n1 : E) :
    p.velUpdate v_n a_n a_n1 = v_n + p.dt • ((1 - p.gamma) • a_n + p.gamma • a_n1) := rfl

/-- Newmark displacement predictor $U_n + \Delta t\,V_n + \frac{\Delta t^2}{2}(1 - 2\beta) A_n$. -/
def displPred {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_n v_n a_n : E) : E :=
  u_n + p.dt • v_n + (p.dt ^ 2 / 2 * (1 - 2 * p.beta)) • a_n

/-- Function-level unfolding of `GeneralizedAlphaScheme.displPred`. -/
lemma displPred_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.displPred (E := E) = fun u_n v_n a_n ↦
      u_n + p.dt • v_n + (p.dt ^ 2 / 2 * (1 - 2 * p.beta)) • a_n := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.displPred`. -/
@[simp, grind =] lemma displPred_apply {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_n v_n a_n : E) :
    p.displPred u_n v_n a_n = u_n + p.dt • v_n + (p.dt ^ 2 / 2 * (1 - 2 * p.beta)) • a_n := rfl

/-- Newmark velocity predictor: $\tilde{V}_{n+1} = V_n + \Delta t(1 - \gamma) A_n$. -/
def velPred {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (v_n a_n : E) : E := v_n + (p.dt * (1 - p.gamma)) • a_n

/-- Function-level unfolding of `GeneralizedAlphaScheme.velPred`. -/
lemma velPred_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.velPred (E := E) = fun v_n a_n ↦
      v_n + (p.dt * (1 - p.gamma)) • a_n := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.velPred`. -/
@[simp, grind =] lemma velPred_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (v_n a_n : E) :
    p.velPred v_n a_n = v_n + (p.dt * (1 - p.gamma)) • a_n := rfl

/-- Newmark displacement corrector $\tilde{U}_{n+1} + \beta \Delta t^2 A_{n+1}$. -/
def displCorr {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_pred a_n1 : E) : E := u_pred + (p.beta * p.dt ^ 2) • a_n1

/-- Function-level unfolding of `GeneralizedAlphaScheme.displCorr`. -/
lemma displCorr_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.displCorr (E := E) = fun u_pred a_n1 ↦
      u_pred + (p.beta * p.dt ^ 2) • a_n1 := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.displCorr`. -/
@[simp, grind =] lemma displCorr_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_pred a_n1 : E) :
    p.displCorr u_pred a_n1 = u_pred + (p.beta * p.dt ^ 2) • a_n1 := rfl

/-- Newmark velocity corrector $\tilde{V}_{n+1} + \gamma \Delta t A_{n+1}$. -/
def velCorr {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (v_pred a_n1 : E) : E := v_pred + (p.gamma * p.dt) • a_n1

/-- Function-level unfolding of `GeneralizedAlphaScheme.velCorr`. -/
lemma velCorr_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.velCorr (E := E) = fun v_pred a_n1 ↦
      v_pred + (p.gamma * p.dt) • a_n1 := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.velCorr`. -/
@[simp, grind =] lemma velCorr_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (v_pred a_n1 : E) :
    p.velCorr v_pred a_n1 = v_pred + (p.gamma * p.dt) • a_n1 := rfl

/-- Over a field $R$ with $2 \ne 0$, `displUpdate` factors as `displCorr` applied to `displPred`. -/
theorem displUpdate_eq_displCorr_displPred {R E : Type*} [Field R] [NeZero (2 : R)]
    [AddCommGroup E] [Module R E] (p : GeneralizedAlphaScheme R) (u_n v_n a_n a_n1 : E) :
    p.displUpdate u_n v_n a_n a_n1 = p.displCorr (p.displPred u_n v_n a_n) a_n1 := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hcoeff : p.dt ^ 2 / 2 * (2 * p.beta) = p.beta * p.dt ^ 2 := by field_simp [h2]
  rw [displUpdate_apply, displCorr_apply, displPred_apply, smul_add, smul_smul, smul_smul, hcoeff]
  abel

/-- Over a commutative ring $R$, `velUpdate` factors as `velCorr` applied to `velPred`. -/
theorem velUpdate_eq_velCorr_velPred {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (v_n a_n a_n1 : E) :
    p.velUpdate v_n a_n a_n1 = p.velCorr (p.velPred v_n a_n) a_n1 := by
  rw [velUpdate_apply, velCorr_apply, velPred_apply, smul_add, smul_smul, smul_smul,
    mul_comm p.dt p.gamma, add_assoc]

/-- Inverse displacement-to-acceleration map
$A_{\mathrm{displ}}(\tilde{U}_{n+1}, U_{n+1}) = (\beta \Delta t^2)^{-1}(U_{n+1} - \tilde{U}_{n+1})$.
-/
def displToAccel {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_pred u_n1 : E) : E :=
  (1 / (p.beta * p.dt ^ 2)) • (u_n1 - u_pred)

/-- Function-level unfolding of `GeneralizedAlphaScheme.displToAccel`. -/
lemma displToAccel_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.displToAccel (E := E) = fun u_pred u_n1 ↦
      (1 / (p.beta * p.dt ^ 2)) • (u_n1 - u_pred) := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.displToAccel`. -/
@[simp, grind =] lemma displToAccel_apply {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_pred u_n1 : E) :
    p.displToAccel u_pred u_n1 = (1 / (p.beta * p.dt ^ 2)) • (u_n1 - u_pred) := rfl

/-- Inverse displacement-to-velocity map
$V_{\mathrm{displ}}(\tilde{U}_{n+1}, \tilde{V}_{n+1}, U_{n+1}) = \tilde{V}_{n+1} +
\frac{\gamma}{\beta \Delta t}(U_{n+1} - \tilde{U}_{n+1})$. -/
def displToVel {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_pred v_pred u_n1 : E) : E :=
  v_pred + (p.gamma / (p.beta * p.dt)) • (u_n1 - u_pred)

/-- Function-level unfolding of `GeneralizedAlphaScheme.displToVel`. -/
lemma displToVel_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) : p.displToVel (E := E) = fun u_pred v_pred u_n1 ↦
      v_pred + (p.gamma / (p.beta * p.dt)) • (u_n1 - u_pred) := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.displToVel`. -/
@[simp, grind =] lemma displToVel_apply {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_pred v_pred u_n1 : E) :
    p.displToVel u_pred v_pred u_n1 = v_pred + (p.gamma / (p.beta * p.dt)) • (u_n1 - u_pred) := rfl

/-- **Displacement-acceleration corrector inversion**: when $\beta \ne 0$ and $\Delta t \ne 0$,
$U_{n+1} = \tilde{U}_{n+1} + \beta \Delta t^2 A_{n+1}$ holds if and only if
$A_{n+1} = \frac{1}{\beta \Delta t^2}(U_{n+1} - \tilde{U}_{n+1})$. -/
theorem displCorr_iff_displToAccel {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0) (u_pred u_n1 a_n1 : E) :
    u_n1 = p.displCorr u_pred a_n1 ↔ a_n1 = p.displToAccel u_pred u_n1 := by
  have hprod : p.beta * p.dt ^ 2 ≠ 0 := mul_ne_zero hbeta (pow_ne_zero 2 hdt)
  rw [displCorr_apply, displToAccel_apply, ← sub_eq_iff_eq_add']
  constructor <;> intro h
  · rw [h, smul_smul, one_div_mul_cancel hprod, one_smul]
  · rw [h, smul_smul, mul_one_div_cancel hprod, one_smul]

/-- Applying `displToAccel` to `displCorr u_pred a_n1` recovers $A_{n+1}$ when $\beta \ne 0$ and
$\Delta t \ne 0$. -/
theorem displToAccel_displCorr {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0) (u_pred a_n1 : E) :
    p.displToAccel u_pred (p.displCorr u_pred a_n1) = a_n1 :=
  ((p.displCorr_iff_displToAccel hbeta hdt u_pred (p.displCorr u_pred a_n1) a_n1).mp rfl).symm

/-- Applying `displCorr` to `displToAccel u_pred u_n1` recovers $U_{n+1}$ when $\beta \ne 0$ and
$\Delta t \ne 0$. -/
theorem displCorr_displToAccel {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0) (u_pred u_n1 : E) :
    p.displCorr u_pred (p.displToAccel u_pred u_n1) = u_n1 :=
  ((p.displCorr_iff_displToAccel hbeta hdt u_pred u_n1 (p.displToAccel u_pred u_n1)).mpr rfl).symm

/-- Evaluating `displToVel` on `displCorr u_pred a_n1` gives `velCorr v_pred a_n1` when
$\beta \ne 0$ and $\Delta t \ne 0$. -/
theorem displToVel_displCorr {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0)
    (u_pred v_pred a_n1 : E) :
    p.displToVel u_pred v_pred (p.displCorr u_pred a_n1) = p.velCorr v_pred a_n1 := by
  have hcoeff : p.gamma / (p.beta * p.dt) * (p.beta * p.dt ^ 2) = p.gamma * p.dt := by
    field_simp [hbeta, hdt]
  rw [displToVel_apply, displCorr_apply, add_sub_cancel_left, smul_smul, hcoeff, velCorr_apply]

/-- Evaluating `velCorr` on `displToAccel u_pred u_n1` gives `displToVel u_pred v_pred u_n1` when
$\beta \ne 0$ and $\Delta t \ne 0$. -/
theorem velCorr_displToAccel {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0)
    (u_pred v_pred u_n1 : E) :
    p.velCorr v_pred (p.displToAccel u_pred u_n1) = p.displToVel u_pred v_pred u_n1 := by
  rw [← p.displToVel_displCorr hbeta hdt u_pred v_pred (p.displToAccel u_pred u_n1),
    p.displCorr_displToAccel hbeta hdt]

/-- Joint predictor-corrector equivalence when $\beta \ne 0$ and $\Delta t \ne 0$:
$(U_{n+1}, V_{n+1}) = (U_{\mathrm{corr}}, V_{\mathrm{corr}}) \iff
(A_{n+1}, V_{n+1}) = (A_{\mathrm{displ}}, V_{\mathrm{displ}})$. -/
theorem displCorr_and_velCorr_iff {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0)
    (u_pred v_pred u_n1 v_n1 a_n1 : E) :
    (u_n1 = p.displCorr u_pred a_n1 ∧ v_n1 = p.velCorr v_pred a_n1) ↔
      (a_n1 = p.displToAccel u_pred u_n1 ∧ v_n1 = p.displToVel u_pred v_pred u_n1) := by
  rw [p.displCorr_iff_displToAccel hbeta hdt]
  exact and_congr_right fun ha ↦ by rw [ha, p.velCorr_displToAccel hbeta hdt]

/-- Expansion of `alphaFCombo` under `displCorr`:
$U_{n+1-\alpha_f} = (1 - \alpha_f)\beta \Delta t^2 A_{n+1} +
((1 - \alpha_f)\tilde{U}_{n+1} + \alpha_f U_n)$. -/
theorem alphaFCombo_displCorr {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_n u_pred a_n1 : E) :
    p.alphaFCombo u_n (p.displCorr u_pred a_n1) =
      ((1 - p.alphaF) * p.beta * p.dt ^ 2) • a_n1 + p.alphaFCombo u_n u_pred := by
  rw [alphaFCombo_apply, displCorr_apply, alphaFCombo_apply, smul_add, smul_smul, mul_assoc]
  abel

/-- Expansion of `alphaFCombo` under `velCorr`:
$V_{n+1-\alpha_f} = (1 - \alpha_f)\gamma \Delta t A_{n+1} +
((1 - \alpha_f)\tilde{V}_{n+1} + \alpha_f V_n)$. -/
theorem alphaFCombo_velCorr {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (v_n v_pred a_n1 : E) :
    p.alphaFCombo v_n (p.velCorr v_pred a_n1) =
      ((1 - p.alphaF) * p.gamma * p.dt) • a_n1 + p.alphaFCombo v_n v_pred := by
  rw [alphaFCombo_apply, velCorr_apply, alphaFCombo_apply, smul_add, smul_smul, mul_assoc]
  abel

end GeneralizedAlphaScheme
end ParametersAndKinematics

section EffectiveMassAndSystems

namespace GeneralizedAlphaScheme

/-- The displacement-form effective mass matrix
$\overline{\mathbf{M}} = \frac{1 - \alpha_m}{\beta \Delta t^2}\mathbf{M} +
\frac{\gamma(1 - \alpha_f)}{\beta \Delta t}\mathbf{C} + (1 - \alpha_f)\mathbf{K}$. -/
def effectiveMassMatrix {ι R : Type*} [Field R] (p : GeneralizedAlphaScheme R)
    (M C K : Matrix ι ι R) : Matrix ι ι R :=
  ((1 - p.alphaM) / (p.beta * p.dt ^ 2)) • M +
    (p.gamma * (1 - p.alphaF) / (p.beta * p.dt)) • C + (1 - p.alphaF) • K

/-- Function-level unfolding of `GeneralizedAlphaScheme.effectiveMassMatrix`. -/
lemma effectiveMassMatrix_def {ι R : Type*} [Field R] (p : GeneralizedAlphaScheme R) :
    p.effectiveMassMatrix (ι := ι) = fun M C K ↦
      ((1 - p.alphaM) / (p.beta * p.dt ^ 2)) • M +
        (p.gamma * (1 - p.alphaF) / (p.beta * p.dt)) • C + (1 - p.alphaF) • K := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.effectiveMassMatrix`. -/
@[simp, grind =] lemma effectiveMassMatrix_apply {ι R : Type*} [Field R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) :
    p.effectiveMassMatrix M C K =
      ((1 - p.alphaM) / (p.beta * p.dt ^ 2)) • M +
        (p.gamma * (1 - p.alphaF) / (p.beta * p.dt)) • C + (1 - p.alphaF) • K := rfl

/-- The acceleration-form effective matrix
$\mathbf{M}^* = (1 - \alpha_m)\mathbf{M} + \gamma \Delta t(1 - \alpha_f)\mathbf{C} +
\beta \Delta t^2(1 - \alpha_f)\mathbf{K}$. -/
def accelEffectiveMatrix {ι R : Type*} [CommRing R] (p : GeneralizedAlphaScheme R)
    (M C K : Matrix ι ι R) : Matrix ι ι R :=
  (1 - p.alphaM) • M + (p.gamma * p.dt * (1 - p.alphaF)) • C +
    (p.beta * p.dt ^ 2 * (1 - p.alphaF)) • K

/-- Function-level unfolding of `GeneralizedAlphaScheme.accelEffectiveMatrix`. -/
lemma accelEffectiveMatrix_def {ι R : Type*} [CommRing R] (p : GeneralizedAlphaScheme R) :
    p.accelEffectiveMatrix (ι := ι) = fun M C K ↦
      (1 - p.alphaM) • M + (p.gamma * p.dt * (1 - p.alphaF)) • C +
        (p.beta * p.dt ^ 2 * (1 - p.alphaF)) • K := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.accelEffectiveMatrix`. -/
@[simp, grind =] lemma accelEffectiveMatrix_apply {ι R : Type*} [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) :
    p.accelEffectiveMatrix M C K =
      (1 - p.alphaM) • M + (p.gamma * p.dt * (1 - p.alphaF)) • C +
        (p.beta * p.dt ^ 2 * (1 - p.alphaF)) • K := rfl

/-- **Scaling identity between effective operators**: when $\beta \ne 0$ and $\Delta t \ne 0$,
$\mathbf{M}^* = (\beta \Delta t^2)\,\overline{\mathbf{M}}$. -/
theorem accelEffectiveMatrix_eq_smul_effectiveMassMatrix {ι R : Type*} [Field R]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0) (M C K : Matrix ι ι R) :
    p.accelEffectiveMatrix M C K = (p.beta * p.dt ^ 2) • p.effectiveMassMatrix M C K := by
  have hc1 : p.beta * p.dt ^ 2 * ((1 - p.alphaM) / (p.beta * p.dt ^ 2)) = 1 - p.alphaM := by
    field_simp [hbeta, hdt]
  have hc2 : p.beta * p.dt ^ 2 * (p.gamma * (1 - p.alphaF) / (p.beta * p.dt)) =
      p.gamma * p.dt * (1 - p.alphaF) := by field_simp [hbeta, hdt]
  rw [effectiveMassMatrix_apply, accelEffectiveMatrix_apply, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, hc1, hc2]

/-- Inverse scaling identity $\overline{\mathbf{M}} = (\beta \Delta t^2)^{-1}\,\mathbf{M}^*$ when
$\beta \ne 0$ and $\Delta t \ne 0$. -/
theorem effectiveMassMatrix_eq_inv_smul {ι R : Type*} [Field R]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0) (M C K : Matrix ι ι R) :
    p.effectiveMassMatrix M C K = (p.beta * p.dt ^ 2)⁻¹ • p.accelEffectiveMatrix M C K := by
  have hprod : p.beta * p.dt ^ 2 ≠ 0 := mul_ne_zero hbeta (pow_ne_zero 2 hdt)
  rw [p.accelEffectiveMatrix_eq_smul_effectiveMassMatrix hbeta hdt, inv_smul_smul₀ hprod]

/-- Reduction of `effectiveMassMatrix` to the classical Newmark effective matrix when
$\alpha_m = \alpha_f = 0$. -/
theorem IsNewmark.effectiveMassMatrix_eq {ι R : Type*} [Field R] {p : GeneralizedAlphaScheme R}
    (hp : p.IsNewmark) (M C K : Matrix ι ι R) :
    p.effectiveMassMatrix M C K =
      (1 / (p.beta * p.dt ^ 2)) • M + (p.gamma / (p.beta * p.dt)) • C + K := by
  rw [effectiveMassMatrix_apply, hp.alphaM_eq_zero, hp.alphaF_eq_zero, sub_zero, mul_one, one_smul]

/-- Reduction of `accelEffectiveMatrix` to the classical Newmark acceleration effective matrix
$\mathbf{M} + \gamma \Delta t \mathbf{C} + \beta \Delta t^2 \mathbf{K}$ when
$\alpha_m = \alpha_f = 0$. -/
theorem IsNewmark.accelEffectiveMatrix_eq {ι R : Type*} [CommRing R] {p : GeneralizedAlphaScheme R}
    (hp : p.IsNewmark) (M C K : Matrix ι ι R) :
    p.accelEffectiveMatrix M C K =
      M + (p.gamma * p.dt) • C + (p.beta * p.dt ^ 2) • K := by
  rw [accelEffectiveMatrix_apply, hp.alphaM_eq_zero, hp.alphaF_eq_zero, sub_zero, mul_one, mul_one,
    one_smul]

/-- Symmetry preservation for `effectiveMassMatrix`. -/
theorem isSymm_effectiveMassMatrix {ι R : Type*} [Field R] (p : GeneralizedAlphaScheme R)
    {M C K : Matrix ι ι R} (hM : M.IsSymm) (hC : C.IsSymm) (hK : K.IsSymm) :
    (p.effectiveMassMatrix M C K).IsSymm :=
  ((hM.smul _).add (hC.smul _)).add (hK.smul _)

/-- Symmetry preservation for `accelEffectiveMatrix`. -/
theorem isSymm_accelEffectiveMatrix {ι R : Type*} [CommRing R] (p : GeneralizedAlphaScheme R)
    {M C K : Matrix ι ι R} (hM : M.IsSymm) (hC : C.IsSymm) (hK : K.IsSymm) :
    (p.accelEffectiveMatrix M C K).IsSymm :=
  ((hM.smul _).add (hC.smul _)).add (hK.smul _)

/-- Quadratic-form expansion of `effectiveMassMatrix`. -/
theorem dotProduct_mulVec_effectiveMassMatrix {ι R : Type*} [Fintype ι] [Field R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) (v : ι → R) :
    v ⬝ᵥ (p.effectiveMassMatrix M C K *ᵥ v) =
      ((1 - p.alphaM) / (p.beta * p.dt ^ 2)) * (v ⬝ᵥ (M *ᵥ v)) +
        (p.gamma * (1 - p.alphaF) / (p.beta * p.dt)) * (v ⬝ᵥ (C *ᵥ v)) +
        (1 - p.alphaF) * (v ⬝ᵥ (K *ᵥ v)) := by
  simp [effectiveMassMatrix_apply, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- Quadratic-form expansion of `accelEffectiveMatrix`. -/
theorem dotProduct_mulVec_accelEffectiveMatrix {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) (v : ι → R) :
    v ⬝ᵥ (p.accelEffectiveMatrix M C K *ᵥ v) =
      (1 - p.alphaM) * (v ⬝ᵥ (M *ᵥ v)) +
        (p.gamma * p.dt * (1 - p.alphaF)) * (v ⬝ᵥ (C *ᵥ v)) +
        (p.beta * p.dt ^ 2 * (1 - p.alphaF)) * (v ⬝ᵥ (K *ᵥ v)) := by
  simp [accelEffectiveMatrix_apply, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- Coercivity lower bound $\frac{1 - \alpha_m}{\beta \Delta t^2}\,v \cdot (\mathbf{M} v) \le
v \cdot (\overline{\mathbf{M}} v)$ when $p$ is admissible and $\mathbf{C}, \mathbf{K}$ are PSD. -/
theorem le_dotProduct_mulVec_effectiveMassMatrix {ι : Type*} [Fintype ι]
    {p : GeneralizedAlphaScheme ℝ} (hp : p.IsAdmissible) (M : Matrix ι ι ℝ) {C K : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hK : K.PosSemidef) (v : ι → ℝ) :
    ((1 - p.alphaM) / (p.beta * p.dt ^ 2)) * (v ⬝ᵥ (M *ᵥ v)) ≤
      v ⬝ᵥ (p.effectiveMassMatrix M C K *ᵥ v) := by
  rw [p.dotProduct_mulVec_effectiveMassMatrix]
  have hC_nonneg : 0 ≤ v ⬝ᵥ (C *ᵥ v) := hC.dotProduct_mulVec_nonneg v
  have hK_nonneg : 0 ≤ v ⬝ᵥ (K *ᵥ v) := hK.dotProduct_mulVec_nonneg v
  have hc2 : 0 ≤ p.gamma * (1 - p.alphaF) / (p.beta * p.dt) :=
    div_nonneg (mul_nonneg hp.gamma_nonneg hp.one_sub_alphaF_nonneg)
      (mul_pos hp.beta_pos hp.dt_pos).le
  have hc3 : 0 ≤ 1 - p.alphaF := hp.one_sub_alphaF_nonneg
  nlinarith

/-- Coercivity lower bound $(1 - \alpha_m)\,v \cdot (\mathbf{M} v) \le v \cdot (\mathbf{M}^* v)$
when $p$ is admissible and $\mathbf{C}, \mathbf{K}$ are PSD over $\mathbb{R}$. -/
theorem le_dotProduct_mulVec_accelEffectiveMatrix {ι : Type*} [Fintype ι]
    {p : GeneralizedAlphaScheme ℝ} (hp : p.IsAdmissible) (M : Matrix ι ι ℝ) {C K : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hK : K.PosSemidef) (v : ι → ℝ) :
    (1 - p.alphaM) * (v ⬝ᵥ (M *ᵥ v)) ≤ v ⬝ᵥ (p.accelEffectiveMatrix M C K *ᵥ v) := by
  have hprod : 0 < p.beta * p.dt ^ 2 := mul_pos hp.beta_pos (sq_pos_of_pos hp.dt_pos)
  rw [p.accelEffectiveMatrix_eq_smul_effectiveMassMatrix hp.beta_ne_zero hp.dt_ne_zero,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left
    (p.le_dotProduct_mulVec_effectiveMassMatrix hp M hC hK v) hprod.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hprod.ne'] at h

/-- When $p$ is admissible, $\mathbf{M}$ is positive definite, and $\mathbf{C}, \mathbf{K}$ are
positive semidefinite over $\mathbb{R}$, $\overline{\mathbf{M}}$ is positive definite. -/
theorem posDef_effectiveMassMatrix {ι : Type*} {p : GeneralizedAlphaScheme ℝ}
    (hp : p.IsAdmissible) {M C K : Matrix ι ι ℝ} (hM : M.PosDef) (hC : C.PosSemidef)
    (hK : K.PosSemidef) : (p.effectiveMassMatrix M C K).PosDef := by
  rw [effectiveMassMatrix_apply]
  have hc1 : 0 < (1 - p.alphaM) / (p.beta * p.dt ^ 2) :=
    div_pos hp.one_sub_alphaM_pos (mul_pos hp.beta_pos (sq_pos_of_pos hp.dt_pos))
  have hc2 : 0 ≤ p.gamma * (1 - p.alphaF) / (p.beta * p.dt) :=
    div_nonneg (mul_nonneg hp.gamma_nonneg hp.one_sub_alphaF_nonneg)
      (mul_pos hp.beta_pos hp.dt_pos).le
  exact ((hM.smul hc1).add_posSemidef (hC.smul hc2)).add_posSemidef
    (hK.smul hp.one_sub_alphaF_nonneg)

/-- When $p$ is admissible, $\mathbf{M}$ is positive definite, and $\mathbf{C}, \mathbf{K}$ are
positive semidefinite over $\mathbb{R}$, $\mathbf{M}^*$ is positive definite. -/
theorem posDef_accelEffectiveMatrix {ι : Type*} {p : GeneralizedAlphaScheme ℝ}
    (hp : p.IsAdmissible) {M C K : Matrix ι ι ℝ} (hM : M.PosDef) (hC : C.PosSemidef)
    (hK : K.PosSemidef) : (p.accelEffectiveMatrix M C K).PosDef := by
  rw [p.accelEffectiveMatrix_eq_smul_effectiveMassMatrix hp.beta_ne_zero hp.dt_ne_zero]
  exact (p.posDef_effectiveMassMatrix hp hM hC hK).smul
    (mul_pos hp.beta_pos (sq_pos_of_pos hp.dt_pos))

/-- Strict positivity $\det \overline{\mathbf{M}} > 0$ under admissible parameters and SPD/PSD
system matrices over $\mathbb{R}$. -/
theorem det_effectiveMassMatrix_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : GeneralizedAlphaScheme ℝ} (hp : p.IsAdmissible) {M C K : Matrix ι ι ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef) :
    0 < (p.effectiveMassMatrix M C K).det := (p.posDef_effectiveMassMatrix hp hM hC hK).det_pos

/-- Strict positivity $\det \mathbf{M}^* > 0$ under admissible parameters and SPD/PSD system
matrices over $\mathbb{R}$. -/
theorem det_accelEffectiveMatrix_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : GeneralizedAlphaScheme ℝ} (hp : p.IsAdmissible) {M C K : Matrix ι ι ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef) :
    0 < (p.accelEffectiveMatrix M C K).det := (p.posDef_accelEffectiveMatrix hp hM hC hK).det_pos

/-- Invertibility (`IsUnit`) of $\overline{\mathbf{M}}$ under admissible parameters and SPD/PSD
system matrices over $\mathbb{R}$. -/
theorem isUnit_effectiveMassMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : GeneralizedAlphaScheme ℝ} (hp : p.IsAdmissible) {M C K : Matrix ι ι ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef) :
    IsUnit (p.effectiveMassMatrix M C K) := (p.posDef_effectiveMassMatrix hp hM hC hK).isUnit

/-- Invertibility (`IsUnit`) of $\mathbf{M}^*$ under admissible parameters and SPD/PSD system
matrices over $\mathbb{R}$. -/
theorem isUnit_accelEffectiveMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : GeneralizedAlphaScheme ℝ} (hp : p.IsAdmissible) {M C K : Matrix ι ι ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef) :
    IsUnit (p.accelEffectiveMatrix M C K) := (p.posDef_accelEffectiveMatrix hp hM hC hK).isUnit

/-- Left-hand side of the generalized-$\alpha$ momentum equation:
$\mathcal{L}_p(U_n, V_n, A_n, U_{n+1}, V_{n+1}, A_{n+1}) =
\mathbf{M} A_{n+1-\alpha_m} + \mathbf{C} V_{n+1-\alpha_f} + \mathbf{K} U_{n+1-\alpha_f}$. -/
def generalizedAlphaLHS {ι R : Type*} [Fintype ι] [CommRing R] (p : GeneralizedAlphaScheme R)
    (M C K : Matrix ι ι R) (u_n v_n a_n u_n1 v_n1 a_n1 : ι → R) : ι → R :=
  M *ᵥ p.alphaMCombo a_n a_n1 + C *ᵥ p.alphaFCombo v_n v_n1 + K *ᵥ p.alphaFCombo u_n u_n1

/-- Function-level unfolding of `GeneralizedAlphaScheme.generalizedAlphaLHS`. -/
lemma generalizedAlphaLHS_def {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) :
    p.generalizedAlphaLHS M C K = fun u_n v_n a_n u_n1 v_n1 a_n1 ↦
      M *ᵥ p.alphaMCombo a_n a_n1 + C *ᵥ p.alphaFCombo v_n v_n1 + K *ᵥ p.alphaFCombo u_n u_n1 :=
  rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.generalizedAlphaLHS`. -/
@[simp, grind =] lemma generalizedAlphaLHS_apply {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) (u_n v_n a_n u_n1 v_n1 a_n1 : ι → R) :
    p.generalizedAlphaLHS M C K u_n v_n a_n u_n1 v_n1 a_n1 =
      M *ᵥ p.alphaMCombo a_n a_n1 + C *ᵥ p.alphaFCombo v_n v_n1 + K *ᵥ p.alphaFCombo u_n u_n1 :=
  rfl

/-- Right-hand side vector $\mathbf{F}^*_{n+1}$ for the acceleration-form linear system
$\mathbf{M}^* A_{n+1} = \mathbf{F}^*_{n+1}$:
$\mathbf{F}^*_{n+1} = \mathbf{F}_{n+1-\alpha_f} - \alpha_m \mathbf{M} A_n -
\mathbf{C}\bigl((1 - \alpha_f)\tilde{V}_{n+1} + \alpha_f V_n\bigr) -
\mathbf{K}\bigl((1 - \alpha_f)\tilde{U}_{n+1} + \alpha_f U_n\bigr)$. -/
def accelEffectiveRHS {ι R : Type*} [Fintype ι] [CommRing R] (p : GeneralizedAlphaScheme R)
    (M C K : Matrix ι ι R) (u_n v_n a_n u_pred v_pred f_alpha : ι → R) : ι → R :=
  f_alpha - p.alphaM • (M *ᵥ a_n) - C *ᵥ p.alphaFCombo v_n v_pred -
    K *ᵥ p.alphaFCombo u_n u_pred

/-- Function-level unfolding of `GeneralizedAlphaScheme.accelEffectiveRHS`. -/
lemma accelEffectiveRHS_def {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) :
    p.accelEffectiveRHS M C K = fun u_n v_n a_n u_pred v_pred f_alpha ↦
      f_alpha - p.alphaM • (M *ᵥ a_n) - C *ᵥ p.alphaFCombo v_n v_pred -
        K *ᵥ p.alphaFCombo u_n u_pred := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.accelEffectiveRHS`. -/
@[simp, grind =] lemma accelEffectiveRHS_apply {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R)
    (u_n v_n a_n u_pred v_pred f_alpha : ι → R) :
    p.accelEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha =
      f_alpha - p.alphaM • (M *ᵥ a_n) - C *ᵥ p.alphaFCombo v_n v_pred -
        K *ᵥ p.alphaFCombo u_n u_pred := rfl

/-- Right-hand side vector $\overline{\mathbf{F}}_{n+1}$ for the displacement-form linear system
$\overline{\mathbf{M}} U_{n+1} = \overline{\mathbf{F}}_{n+1}$:
$\overline{\mathbf{F}}_{n+1} = \mathbf{F}_{n+1-\alpha_f} +
\mathbf{M}\!\left(\frac{1 - \alpha_m}{\beta \Delta t^2}\tilde{U}_{n+1} - \alpha_m A_n\right) +
\mathbf{C}\!\left(\frac{\gamma(1 - \alpha_f)}{\beta \Delta t}\tilde{U}_{n+1} -
(1 - \alpha_f)\tilde{V}_{n+1} - \alpha_f V_n\right) - \alpha_f \mathbf{K} U_n$. -/
def displEffectiveRHS {ι R : Type*} [Fintype ι] [Field R] (p : GeneralizedAlphaScheme R)
    (M C K : Matrix ι ι R) (u_n v_n a_n u_pred v_pred f_alpha : ι → R) : ι → R :=
  f_alpha +
    M *ᵥ (((1 - p.alphaM) / (p.beta * p.dt ^ 2)) • u_pred - p.alphaM • a_n) +
    C *ᵥ ((p.gamma * (1 - p.alphaF) / (p.beta * p.dt)) • u_pred -
      (1 - p.alphaF) • v_pred - p.alphaF • v_n) -
    p.alphaF • (K *ᵥ u_n)

/-- Function-level unfolding of `GeneralizedAlphaScheme.displEffectiveRHS`. -/
lemma displEffectiveRHS_def {ι R : Type*} [Fintype ι] [Field R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) :
    p.displEffectiveRHS M C K = fun u_n v_n a_n u_pred v_pred f_alpha ↦
      f_alpha +
        M *ᵥ (((1 - p.alphaM) / (p.beta * p.dt ^ 2)) • u_pred - p.alphaM • a_n) +
        C *ᵥ ((p.gamma * (1 - p.alphaF) / (p.beta * p.dt)) • u_pred -
          (1 - p.alphaF) • v_pred - p.alphaF • v_n) -
        p.alphaF • (K *ᵥ u_n) := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.displEffectiveRHS`. -/
@[simp, grind =] lemma displEffectiveRHS_apply {ι R : Type*} [Fintype ι] [Field R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R)
    (u_n v_n a_n u_pred v_pred f_alpha : ι → R) :
    p.displEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha =
      f_alpha +
        M *ᵥ (((1 - p.alphaM) / (p.beta * p.dt ^ 2)) • u_pred - p.alphaM • a_n) +
        C *ᵥ ((p.gamma * (1 - p.alphaF) / (p.beta * p.dt)) • u_pred -
          (1 - p.alphaF) • v_pred - p.alphaF • v_n) -
        p.alphaF • (K *ᵥ u_n) := rfl

/-- **Exact relation between `displEffectiveRHS` and `accelEffectiveRHS`**:
$\overline{\mathbf{F}}_{n+1} = \mathbf{F}^*_{n+1} + \overline{\mathbf{M}}\tilde{U}_{n+1}$. -/
theorem displEffectiveRHS_eq_accelEffectiveRHS_add {ι R : Type*} [Fintype ι] [Field R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R)
    (u_n v_n a_n u_pred v_pred f_alpha : ι → R) :
    p.displEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha =
      p.accelEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha +
        p.effectiveMassMatrix M C K *ᵥ u_pred := by
  simp only [displEffectiveRHS_apply, accelEffectiveRHS_apply, effectiveMassMatrix_apply,
    alphaFCombo_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul]
  abel

/-- **Predictor-corrector decomposition of `generalizedAlphaLHS`**: substituting the displacement
and velocity correctors separates the unknown $A_{n+1}$ via $\mathbf{M}^* A_{n+1}$. -/
theorem generalizedAlphaLHS_displCorr_velCorr {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R)
    (u_n v_n a_n u_pred v_pred a_n1 : ι → R) :
    p.generalizedAlphaLHS M C K u_n v_n a_n
      (p.displCorr u_pred a_n1) (p.velCorr v_pred a_n1) a_n1 =
      p.accelEffectiveMatrix M C K *ᵥ a_n1 + p.alphaM • (M *ᵥ a_n) +
        C *ᵥ p.alphaFCombo v_n v_pred + K *ᵥ p.alphaFCombo u_n u_pred := by
  rw [generalizedAlphaLHS_apply, p.alphaFCombo_displCorr, p.alphaFCombo_velCorr,
    alphaMCombo_apply, accelEffectiveMatrix_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hc2 : (1 - p.alphaF) * p.gamma * p.dt = p.gamma * p.dt * (1 - p.alphaF) := by ring
  have hc3 : (1 - p.alphaF) * p.beta * p.dt ^ 2 = p.beta * p.dt ^ 2 * (1 - p.alphaF) := by ring
  rw [hc2, hc3]
  abel

/-- Residual identity for the acceleration-form system:
$\mathbf{M}^* A_{n+1} - \mathbf{F}^*_{n+1} =
\mathbf{M} A_{n+1-\alpha_m} + \mathbf{C} V_{n+1-\alpha_f} + \mathbf{K} U_{n+1-\alpha_f} -
\mathbf{F}_{n+1-\alpha_f}$. -/
theorem accelEffectiveMatrix_mulVec_sub_rhs {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R)
    (u_n v_n a_n u_pred v_pred a_n1 f_alpha : ι → R) :
    p.accelEffectiveMatrix M C K *ᵥ a_n1 -
      p.accelEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha =
      p.generalizedAlphaLHS M C K u_n v_n a_n
        (p.displCorr u_pred a_n1) (p.velCorr v_pred a_n1) a_n1 - f_alpha := by
  rw [p.generalizedAlphaLHS_displCorr_velCorr, accelEffectiveRHS_apply]
  abel

/-- **Equivalence of the acceleration-form linear system and generalized-$\alpha$ momentum balance**
(including an optional nonlinear or boundary force perturbation $N^\kappa$):
$\mathbf{M}^* A_{n+1} = \mathbf{F}^*_{n+1} + N^\kappa$ holds if and only if
$\mathbf{M} A_{n+1-\alpha_m} + \mathbf{C} V_{n+1-\alpha_f} + \mathbf{K} U_{n+1-\alpha_f} =
\mathbf{F}_{n+1-\alpha_f} + N^\kappa$. -/
theorem accelEffectiveMatrix_mulVec_eq_add_iff {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R)
    (u_n v_n a_n u_pred v_pred a_n1 f_alpha n_force : ι → R) :
    p.accelEffectiveMatrix M C K *ᵥ a_n1 =
      p.accelEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha + n_force ↔
      p.generalizedAlphaLHS M C K u_n v_n a_n
        (p.displCorr u_pred a_n1) (p.velCorr v_pred a_n1) a_n1 = f_alpha + n_force := by
  rw [← sub_eq_iff_eq_add', ← sub_eq_iff_eq_add' (b := f_alpha),
    p.accelEffectiveMatrix_mulVec_sub_rhs]

/-- Residual identity for the displacement-form system: when $\beta \ne 0$ and $\Delta t \ne 0$,
$\overline{\mathbf{M}}\,U_{\mathrm{corr}}(\tilde{U}_{n+1}, A_{n+1}) - \overline{\mathbf{F}}_{n+1} =
\mathbf{M}^* A_{n+1} - \mathbf{F}^*_{n+1}$. -/
theorem effectiveMassMatrix_displCorr_sub_rhs {ι R : Type*} [Fintype ι] [Field R]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0)
    (M C K : Matrix ι ι R) (u_n v_n a_n u_pred v_pred a_n1 f_alpha : ι → R) :
    p.effectiveMassMatrix M C K *ᵥ p.displCorr u_pred a_n1 -
      p.displEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha =
      p.accelEffectiveMatrix M C K *ᵥ a_n1 -
        p.accelEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha := by
  rw [displCorr_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
    p.displEffectiveRHS_eq_accelEffectiveRHS_add,
    p.accelEffectiveMatrix_eq_smul_effectiveMassMatrix hbeta hdt, Matrix.smul_mulVec]
  abel

/-- When $\beta \ne 0$ and $\Delta t \ne 0$, under the displacement corrector,
$\overline{\mathbf{M}} U_{n+1} = \overline{\mathbf{F}}_{n+1}$ holds if and only if
$\mathbf{M}^* A_{n+1} = \mathbf{F}^*_{n+1}$. -/
theorem effectiveMassMatrix_displCorr_eq_rhs_iff {ι R : Type*} [Fintype ι] [Field R]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0)
    (M C K : Matrix ι ι R) (u_n v_n a_n u_pred v_pred a_n1 f_alpha : ι → R) :
    p.effectiveMassMatrix M C K *ᵥ p.displCorr u_pred a_n1 =
      p.displEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha ↔
      p.accelEffectiveMatrix M C K *ᵥ a_n1 =
        p.accelEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha := by
  rw [← sub_eq_zero, p.effectiveMassMatrix_displCorr_sub_rhs hbeta hdt, sub_eq_zero]

/-- When $\beta \ne 0$ and $\Delta t \ne 0$, under the Newmark correctors,
$\overline{\mathbf{M}} U_{n+1} = \overline{\mathbf{F}}_{n+1}$ holds if and only if
$\mathbf{M} A_{n+1-\alpha_m} + \mathbf{C} V_{n+1-\alpha_f} + \mathbf{K} U_{n+1-\alpha_f} =
\mathbf{F}_{n+1-\alpha_f}$. -/
theorem effectiveMassMatrix_displCorr_eq_lhs_iff {ι R : Type*} [Fintype ι] [Field R]
    {p : GeneralizedAlphaScheme R} (hbeta : p.beta ≠ 0) (hdt : p.dt ≠ 0)
    (M C K : Matrix ι ι R) (u_n v_n a_n u_pred v_pred a_n1 f_alpha : ι → R) :
    p.effectiveMassMatrix M C K *ᵥ p.displCorr u_pred a_n1 =
      p.displEffectiveRHS M C K u_n v_n a_n u_pred v_pred f_alpha ↔
      p.generalizedAlphaLHS M C K u_n v_n a_n
        (p.displCorr u_pred a_n1) (p.velCorr v_pred a_n1) a_n1 = f_alpha := by
  rw [p.effectiveMassMatrix_displCorr_eq_rhs_iff hbeta hdt]
  simpa using p.accelEffectiveMatrix_mulVec_eq_add_iff M C K u_n v_n a_n u_pred v_pred a_n1
    f_alpha 0

/-- Non-vacuity witness for `GeneralizedAlphaScheme.IsNewmark` over a field. -/
theorem exists_isNewmark :
    ∃ (R : Type) (_ : Field R) (p : GeneralizedAlphaScheme R), p.IsNewmark :=
  ⟨ℚ, inferInstance, averageAccelerationScheme 1, ⟨rfl, rfl⟩⟩

/-- Non-tautology witness for `GeneralizedAlphaScheme.IsNewmark` over a field. -/
theorem exists_not_isNewmark :
    ∃ (R : Type) (_ : Field R) (p : GeneralizedAlphaScheme R), ¬ p.IsNewmark := by
  refine ⟨ℚ, inferInstance, chungHulbertScheme (0 : ℚ) 1, ?_⟩
  simp [isNewmark_iff]

/-- Non-vacuity witness for `GeneralizedAlphaScheme.IsSecondOrder` over a field. -/
theorem exists_isSecondOrder :
    ∃ (R : Type) (_ : Field R) (p : GeneralizedAlphaScheme R), p.IsSecondOrder :=
  ⟨ℚ, inferInstance, chungHulbertScheme (1 / 2 : ℚ) 1, rfl⟩

/-- Non-tautology witness for `GeneralizedAlphaScheme.IsSecondOrder` over a field. -/
theorem exists_not_isSecondOrder :
    ∃ (R : Type) (_ : Field R) (p : GeneralizedAlphaScheme R), ¬ p.IsSecondOrder := by
  refine ⟨ℚ, inferInstance, newmarkScheme (1 / 4 : ℚ) 1 1, ?_⟩
  simp [isSecondOrder_iff]

/-- Non-vacuity witness for `GeneralizedAlphaScheme.IsAdmissible` over $\mathbb{R}$. -/
theorem exists_isAdmissible : ∃ (p : GeneralizedAlphaScheme ℝ), p.IsAdmissible :=
  ⟨chungHulbertScheme (1 / 2) 1,
    isAdmissible_chungHulbertScheme (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-tautology witness for `GeneralizedAlphaScheme.IsAdmissible` over $\mathbb{R}$. -/
theorem exists_not_isAdmissible : ∃ (p : GeneralizedAlphaScheme ℝ), ¬ p.IsAdmissible := by
  refine ⟨newmarkScheme 0 (1 / 2) 1, ?_⟩
  simp [isAdmissible_iff]

end GeneralizedAlphaScheme
end EffectiveMassAndSystems
