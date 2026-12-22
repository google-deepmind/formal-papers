module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.MarkovianBSDEDiffusion.MartingaleEquation
public import PaperLib.Probability.MarkovianBSDEDiffusion.SemilinearPDE
public import TauCeti.Probability.Finance.BlackScholes.Hedge

import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.ContinuousAE

/-!
# Space-Time Dynkin Martingales and the Nonlinear Pardoux–Peng Feynman–Kac Bridge

Couples the semilinear backward parabolic PDE (`SemilinearPDE`) to the filtered backward martingale
equation (`MartingaleEquation`) along one-dimensional diffusions (`MartingaleProblem`) and
physical-measure Black–Scholes delta hedging (`TauCeti.Probability.Finance.BlackScholes.Hedge`).

## Main declarations

* `ProbabilityTheory.spaceTimeItoGenerator`, `ProbabilityTheory.spaceTimeDynkinProcess`,
  `ProbabilityTheory.SolvesSpaceTimeDynkinOn`, `ProbabilityTheory.bsdeMarkovValue`,
  `ProbabilityTheory.bsdeMarkovControl`, `ProbabilityTheory.bsdePathwiseCoupledDriver`,
  `ProbabilityTheory.SolvesSpaceTimeDynkinOn.isBSDEMartingaleSolution`,
  `ProbabilityTheory.SolvesSpaceTimeDynkinOn.condExp_bsde_ae_eq`,
  `ProbabilityTheory.spaceTimeItoGenerator_sq_sub_two_mul`,
  `ProbabilityTheory.SolvesSpaceTimeDynkinOn.integral_sub_sq_add_two_mul_eq_control_sq`,
  `ProbabilityTheory.SolvesSpaceTimeDynkinOn.integral_sq_sub_eq_control_sq`,
  `ProbabilityTheory.SolvesSpaceTimeDynkinOn.integral_sub_sq_eq_control_sq`,
  `ProbabilityTheory.bsdeSemilinearResidual_eq_zero_on_Ico_of_ae_eq_zero_along_family`,
  `ProbabilityTheory.blackScholesHedgingDriver`,
  `ProbabilityTheory.solvesBSDESemilinearAt_blackScholesHedgingDriver_iff`,
  `ProbabilityTheory.solvesBSDESemilinearAt_blackScholesHedgingDriver_iff_hedgeDrift`,
  `ProbabilityTheory.solvesBSDESemilinearAt_callPrice`,
  `ProbabilityTheory.solvesBSDESemilinearAt_putPrice`.
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Space-time Itô generator, Dynkin process, and space-time martingale problem -/

section SpaceTimeGenerator

/-- Space-time Itô generator $\mathcal{G}_{b, \sigma}(u)(t, x) = \partial_t u(t, x) +
(\mathcal{A}_{b(t, \cdot), \sigma(t, \cdot)} u(t, \cdot))(x)$. -/
noncomputable def spaceTimeItoGenerator (b σ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ u s x) t + itoGenerator (b t) (σ t) (u t) x

/-- Definitional equality for `spaceTimeItoGenerator`. -/
lemma spaceTimeItoGenerator_def (b σ u : ℝ → ℝ → ℝ) : spaceTimeItoGenerator b σ u =
    fun t x ↦ deriv (fun s ↦ u s x) t + itoGenerator (b t) (σ t) (u t) x := rfl

/-- Pointwise evaluation of `spaceTimeItoGenerator` at $(t, x)$. -/
@[simp, grind =] lemma spaceTimeItoGenerator_apply (b σ u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceTimeItoGenerator b σ u t x =
      deriv (fun s ↦ u s x) t + itoGenerator (b t) (σ t) (u t) x := rfl

/-- The space-time Itô generator vanishes on the zero profile. -/
@[simp] lemma spaceTimeItoGenerator_zero_right (b σ : ℝ → ℝ → ℝ) :
    spaceTimeItoGenerator b σ 0 = 0 := by
  ext t x; simp [spaceTimeItoGenerator_apply, deriv_const t (0 : ℝ)]

/-- Space-time constants have identically zero space-time Itô generator. -/
@[simp] theorem spaceTimeItoGenerator_const (b σ : ℝ → ℝ → ℝ) (c : ℝ) :
    spaceTimeItoGenerator b σ (fun _ _ ↦ c) = 0 := by
  ext t x; simp [spaceTimeItoGenerator_apply, deriv_const]

/-- Sign invariance of `ProbabilityTheory.spaceTimeItoGenerator` under negating $\sigma$. -/
@[simp] theorem spaceTimeItoGenerator_neg_vol (b σ u : ℝ → ℝ → ℝ) :
    spaceTimeItoGenerator b (-σ) u = spaceTimeItoGenerator b σ u := by
  ext t x; simp [spaceTimeItoGenerator_apply]

/-- Scalar homogeneity of `ProbabilityTheory.spaceTimeItoGenerator` in the profile argument. -/
theorem spaceTimeItoGenerator_const_mul (b σ : ℝ → ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceTimeItoGenerator b σ (fun s y ↦ c * u s y) t x = c * spaceTimeItoGenerator b σ u t x := by
  rw [spaceTimeItoGenerator_apply, spaceTimeItoGenerator_apply, deriv_const_mul_field,
    itoGenerator_const_mul]; ring

/-- Scalar multiplication homogeneity of `spaceTimeItoGenerator` in the profile argument. -/
lemma spaceTimeItoGenerator_smul (b σ : ℝ → ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceTimeItoGenerator b σ (c • u) t x = c * spaceTimeItoGenerator b σ u t x :=
  spaceTimeItoGenerator_const_mul b σ c u t x

/-- Negation linearity of `spaceTimeItoGenerator` in the profile argument. -/
@[simp] theorem spaceTimeItoGenerator_neg (b σ u : ℝ → ℝ → ℝ) :
    spaceTimeItoGenerator b σ (-u) = -spaceTimeItoGenerator b σ u := by
  ext t x; have h := spaceTimeItoGenerator_smul b σ (-1) u t x; rwa [neg_one_smul, neg_one_mul] at h

/-- Local $C^{1, 2}$ additivity of `ProbabilityTheory.spaceTimeItoGenerator` at $(t, x)$. -/
theorem spaceTimeItoGenerator_add (b σ : ℝ → ℝ → ℝ) {u₁ u₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht₁ : DifferentiableAt ℝ (fun s ↦ u₁ s x) t) (ht₂ : DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (hx₁ : ContDiffAt ℝ 2 (u₁ t) x) (hx₂ : ContDiffAt ℝ 2 (u₂ t) x) :
    spaceTimeItoGenerator b σ (u₁ + u₂) t x =
      spaceTimeItoGenerator b σ u₁ t x + spaceTimeItoGenerator b σ u₂ t x := by
  have hx₁_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u₁ t) y :=
    (hx₁.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hx₂_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u₂ t) y :=
    (hx₂.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hxx₁ := (hx₁.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hxx₂ := (hx₂.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdx_ev : deriv ((u₁ + u₂) t) =ᶠ[𝓝 x] fun y ↦ deriv (u₁ t) y + deriv (u₂ t) y := by
    filter_upwards [hx₁_ev, hx₂_ev] with y hy₁ hy₂; exact deriv_fun_add hy₁ hy₂
  have hdxx := (EventuallyEq.hasDerivAt_iff hdx_ev).mpr (hxx₁.hasDerivAt.add hxx₂.hasDerivAt)
  have hdt : deriv (fun s ↦ (u₁ + u₂) s x) t =
      deriv (fun s ↦ u₁ s x) t + deriv (fun s ↦ u₂ s x) t := deriv_fun_add ht₁ ht₂
  rw [spaceTimeItoGenerator_apply, spaceTimeItoGenerator_apply, spaceTimeItoGenerator_apply,
    itoGenerator_apply, itoGenerator_apply, itoGenerator_apply, hdt, hdx_ev.self_of_nhds,
    hdxx.deriv]; ring

/-- Local $C^{1, 2}$ subtraction linearity of `ProbabilityTheory.spaceTimeItoGenerator` at
$(t, x)$. -/
theorem spaceTimeItoGenerator_sub (b σ : ℝ → ℝ → ℝ) {u₁ u₂ : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht₁ : DifferentiableAt ℝ (fun s ↦ u₁ s x) t) (ht₂ : DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (hx₁ : ContDiffAt ℝ 2 (u₁ t) x) (hx₂ : ContDiffAt ℝ 2 (u₂ t) x) :
    spaceTimeItoGenerator b σ (u₁ - u₂) t x =
      spaceTimeItoGenerator b σ u₁ t x - spaceTimeItoGenerator b σ u₂ t x := by
  rw [sub_eq_add_neg, spaceTimeItoGenerator_add b σ ht₁ ht₂.neg hx₁ hx₂.neg,
    spaceTimeItoGenerator_neg, Pi.neg_apply, Pi.neg_apply, sub_eq_add_neg]

/-- Time-independent observable reduction to `itoGenerator (b t) (σ t) f x`. -/
theorem spaceTimeItoGenerator_timeIndependent (b σ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t x : ℝ) :
    spaceTimeItoGenerator b σ (fun _ y ↦ f y) t x = itoGenerator (b t) (σ t) f x := by
  simp [spaceTimeItoGenerator_apply, deriv_const]

/-- Autonomous generator reduction $\mathcal{G}_{b_0, \sigma_0}(f)(t, x) =
(\mathcal{A}_{b_0, \sigma_0} f)(x)$. -/
theorem spaceTimeItoGenerator_autonomous (b₀ σ₀ f : ℝ → ℝ) (t x : ℝ) :
    spaceTimeItoGenerator (fun _ ↦ b₀) (fun _ ↦ σ₀) (fun _ y ↦ f y) t x = itoGenerator b₀ σ₀ f x :=
  spaceTimeItoGenerator_timeIndependent (fun _ ↦ b₀) (fun _ ↦ σ₀) f t x

/-- Exact decomposition of `ProbabilityTheory.bsdeSemilinearResidual` into
`ProbabilityTheory.spaceTimeItoGenerator` plus the Markovian driver. -/
theorem bsdeSemilinearResidual_eq_spaceTimeItoGenerator_add (b σ : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : bsdeSemilinearResidual b σ g u t x =
      spaceTimeItoGenerator b σ u t x + g t x (u t x) (bsdeVolGrad σ u t x) := by
  rw [bsdeSemilinearResidual_apply, spaceTimeItoGenerator_apply]

end SpaceTimeGenerator
section SpaceTimeDynkin
variable {Ω : Type*}

/-- Space-time Dynkin compensated process $M^{b, \sigma, X, u}_t(\omega) = u(t, X_t(\omega)) -
u(0, X_0(\omega)) - \int_0^t \mathcal{G}_{b, \sigma}(u)(s, X_s(\omega))\,\mathrm{d}s$. -/
noncomputable def spaceTimeDynkinProcess (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (u : ℝ → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  u (t : ℝ) (X t ω) - u 0 (X 0 ω) -
    ∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)

/-- Definitional equality for `spaceTimeDynkinProcess`. -/
lemma spaceTimeDynkinProcess_def (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (u : ℝ → ℝ → ℝ) :
    spaceTimeDynkinProcess b σ X u = fun (t : ℝ≥0) (ω : Ω) ↦ u (t : ℝ) (X t ω) - u 0 (X 0 ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) := rfl

/-- Pointwise evaluation of `spaceTimeDynkinProcess` at $(t, \omega)$. -/
@[simp, grind =] lemma spaceTimeDynkinProcess_apply (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (u : ℝ → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    spaceTimeDynkinProcess b σ X u t ω = u (t : ℝ) (X t ω) - u 0 (X 0 ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) := rfl

/-- At time $t = 0$, the space-time Dynkin process vanishes identically. -/
lemma spaceTimeDynkinProcess_zero (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (u : ℝ → ℝ → ℝ) (ω : Ω) : spaceTimeDynkinProcess b σ X u 0 ω = 0 := by
  simp [spaceTimeDynkinProcess_apply]

/-- The space-time Dynkin process vanishes for the zero profile. -/
@[simp] lemma spaceTimeDynkinProcess_zero_right (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    spaceTimeDynkinProcess b σ X 0 = 0 := by ext t ω; simp [spaceTimeDynkinProcess_apply]

/-- The space-time Dynkin process vanishes for any space-time constant profile. -/
@[simp] lemma spaceTimeDynkinProcess_const (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (c : ℝ) :
    spaceTimeDynkinProcess b σ X (fun _ _ ↦ c) = 0 := by
  ext t ω; simp [spaceTimeDynkinProcess_apply]

/-- Pathwise increment identity for `ProbabilityTheory.spaceTimeDynkinProcess` over $[r, t]$. -/
theorem spaceTimeDynkinProcess_sub (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (u : ℝ → ℝ → ℝ)
    {r t : ℝ≥0} {ω : Ω} (hr : IntervalIntegrable
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) volume 0 (r : ℝ))
    (hrt : IntervalIntegrable
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) volume (r : ℝ) (t : ℝ)) :
    spaceTimeDynkinProcess b σ X u t ω - spaceTimeDynkinProcess b σ X u r ω =
      u (t : ℝ) (X t ω) - u (r : ℝ) (X r ω) -
        ∫ s in (r : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) := by
  rw [spaceTimeDynkinProcess_apply, spaceTimeDynkinProcess_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hr hrt]; ring

/-- Scalar homogeneity of `ProbabilityTheory.spaceTimeDynkinProcess` in the profile argument. -/
theorem spaceTimeDynkinProcess_const_mul (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (c : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    spaceTimeDynkinProcess b σ X (fun s y ↦ c * u s y) t ω =
      c * spaceTimeDynkinProcess b σ X u t ω := by
  rw [spaceTimeDynkinProcess_apply, spaceTimeDynkinProcess_apply]
  simp_rw [spaceTimeItoGenerator_const_mul, intervalIntegral.integral_const_mul]; ring

/-- Scalar multiplication homogeneity of `spaceTimeDynkinProcess` in the profile argument. -/
lemma spaceTimeDynkinProcess_smul (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (c : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    spaceTimeDynkinProcess b σ X (c • u) t ω = c * spaceTimeDynkinProcess b σ X u t ω :=
  spaceTimeDynkinProcess_const_mul b σ X c u t ω

/-- Negation linearity of `spaceTimeDynkinProcess` in the profile argument. -/
@[simp] theorem spaceTimeDynkinProcess_neg (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (u : ℝ → ℝ → ℝ) : spaceTimeDynkinProcess b σ X (-u) = -spaceTimeDynkinProcess b σ X u := by
  ext t ω; have h := spaceTimeDynkinProcess_smul b σ X (-1) u t ω
  rwa [neg_one_smul, neg_one_mul] at h

/-- Exact autonomous coincidence with `ProbabilityTheory.dynkinProcess`. -/
@[simp] theorem spaceTimeDynkinProcess_autonomous (b₀ σ₀ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) :
    spaceTimeDynkinProcess (fun _ ↦ b₀) (fun _ ↦ σ₀) X (fun _ x ↦ f x) =
      dynkinProcess (itoGenerator b₀ σ₀) X f := by
  ext t ω; simp [spaceTimeDynkinProcess_apply, dynkinProcess_apply, deriv_const]

variable {mΩ : MeasurableSpace Ω}

/-- Space-time Dynkin martingale relation for $u$ along $X$ on $[0, T]$ under $(\mathcal{F}, P)$:
(i) $t \mapsto u(t, X_t)$ is strongly $\mathcal{F}$-adapted and $L^1(P)$ on $[0, T]$;
(ii) $s \mapsto \mathcal{G}_{b, \sigma}(u)(s, X_s)$ is $P$-a.e. interval-integrable on $[0, t]$
with $L^1(P)$ integral for all $t \le T$; and
(iii) $t \mapsto M^{b, \sigma, X, u}_{\min(t, T)}$ is an $\mathcal{F}$-martingale under $P$. -/
def SolvesSpaceTimeDynkinOn (b σ : ℝ → ℝ → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (StronglyAdapted ℱ (fun t ω ↦ u (t : ℝ) (X t ω)) ∧
      ∀ t ≤ T, Integrable (fun ω ↦ u (t : ℝ) (X t ω)) P) ∧ (∀ t ≤ T, (∀ᵐ ω ∂P, IntervalIntegrable
        (fun s : ℝ ↦ spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) volume 0 (t : ℝ)) ∧
      Integrable (fun ω ↦
        ∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) P) ∧
    Martingale (fun t ω ↦ spaceTimeDynkinProcess b σ X u (min t T) ω) ℱ P

/-- Explicit definitional equivalence for `SolvesSpaceTimeDynkinOn`. -/
lemma solvesSpaceTimeDynkinOn_def (b σ : ℝ → ℝ → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (u : ℝ → ℝ → ℝ) :
    SolvesSpaceTimeDynkinOn b σ ℱ P T X u ↔ (StronglyAdapted ℱ (fun t ω ↦ u (t : ℝ) (X t ω)) ∧
      ∀ t ≤ T, Integrable (fun ω ↦ u (t : ℝ) (X t ω)) P) ∧ (∀ t ≤ T, (∀ᵐ ω ∂P, IntervalIntegrable
          (fun s : ℝ ↦ spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) volume 0 (t : ℝ)) ∧
        Integrable (fun ω ↦
          ∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) P) ∧
      Martingale (fun t ω ↦ spaceTimeDynkinProcess b σ X u (min t T) ω) ℱ P := Iff.rfl

/-- Simp characterization of `SolvesSpaceTimeDynkinOn`. -/
@[simp, grind =] lemma solvesSpaceTimeDynkinOn_iff {b σ : ℝ → ℝ → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {u : ℝ → ℝ → ℝ} :
    SolvesSpaceTimeDynkinOn b σ ℱ P T X u ↔ (StronglyAdapted ℱ (fun t ω ↦ u (t : ℝ) (X t ω)) ∧
      ∀ t ≤ T, Integrable (fun ω ↦ u (t : ℝ) (X t ω)) P) ∧ (∀ t ≤ T, (∀ᵐ ω ∂P, IntervalIntegrable
          (fun s : ℝ ↦ spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) volume 0 (t : ℝ)) ∧
        Integrable (fun ω ↦
          ∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) P) ∧
      Martingale (fun t ω ↦ spaceTimeDynkinProcess b σ X u (min t T) ω) ℱ P := Iff.rfl

/-- Every process satisfies `SolvesSpaceTimeDynkinOn` for the zero observable. -/
theorem solvesSpaceTimeDynkinOn_zero (b σ : ℝ → ℝ → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) : SolvesSpaceTimeDynkinOn b σ ℱ P T X 0 :=
  ⟨⟨stronglyAdapted_zero ℝ ℱ, fun _ _ ↦ integrable_zero _ _ _⟩, fun _ _ ↦ by
    simp only [spaceTimeItoGenerator_zero_right, Pi.zero_apply, intervalIntegral.integral_zero]
    exact ⟨.of_forall fun _ ↦ IntervalIntegrable.zero, integrable_zero _ _ _⟩, by
    simp only [spaceTimeDynkinProcess_zero_right, Pi.zero_apply]; exact martingale_zero ℝ ℱ P⟩

/-- On a finite measure space, every process satisfies `SolvesSpaceTimeDynkinOn` for constants. -/
theorem solvesSpaceTimeDynkinOn_const (b σ : ℝ → ℝ → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (c : ℝ) :
    SolvesSpaceTimeDynkinOn b σ ℱ P T X (fun _ _ ↦ c) :=
  ⟨⟨fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ integrable_const c⟩, fun _ _ ↦ by
    simp only [spaceTimeItoGenerator_const, Pi.zero_apply, intervalIntegral.integral_zero]
    exact ⟨.of_forall fun _ ↦ IntervalIntegrable.zero, integrable_zero _ _ _⟩, by
    simp only [spaceTimeDynkinProcess_const, Pi.zero_apply]; exact martingale_zero ℝ ℱ P⟩

end SpaceTimeDynkin
private lemma ae_restrict_uIoc_mem_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ s ∂(volume.restrict (uIoc a b)), s ∈ Ioo a b := by
  rw [uIoc_of_le hab, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)] with _ hs hm using hs.mpr hm

private lemma ae_restrict_Icc_mem_Ioo (a b : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Icc a b)), s ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [Ioo_ae_eq_Icc (μ := volume) (a := a) (b := b)] with _ hs hm using hs.mpr hm
namespace SolvesSpaceTimeDynkinOn
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b σ : ℝ → ℝ → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {u u₁ u₂ : ℝ → ℝ → ℝ}

/-- The composed process $t \mapsto u(t, X_t)$ is strongly $\mathcal{F}$-adapted. -/
lemma stronglyAdapted (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) :
    StronglyAdapted ℱ (fun t ω ↦ u (t : ℝ) (X t ω)) := h.1.1

/-- Strong $\mathcal{F}_t$-measurability of $\omega \mapsto u(t, X_t(\omega))$. -/
lemma stronglyMeasurable (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun ω ↦ u (t : ℝ) (X t ω)) := h.1.1 t

/-- For each $t \le T$, $\omega \mapsto u(t, X_t(\omega))$ is $P$-integrable. -/
lemma integrable_eval (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦ u (t : ℝ) (X t ω)) P := h.1.2 t ht

/-- Pathwise $P$-a.e. interval-integrability of $\mathcal{G}_{b, \sigma}(u)(s, X_s)$ on $[0, t]$. -/
lemma ae_intervalIntegrable (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, IntervalIntegrable
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) volume 0 (t : ℝ) :=
  (h.2.1 t ht).1

/-- Pathwise $P$-a.e. `IntegrableOn` regularity of $\mathcal{G}_{b, \sigma}(u)(s, X_s)$ on
$[0, t]$. -/
lemma ae_integrableOn_Icc (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) (Icc 0 (t : ℝ)) volume :=
  (h.ae_intervalIntegrable ht).mono fun _ hω ↦
    (intervalIntegrable_zero_coe_iff_integrableOn_Icc _ t).mp hω

/-- Pathwise $P$-a.e. interval-integrability of $\mathcal{G}_{b, \sigma}(u)(s, X_s)$ on
$[r, t]$ for $r \le t \le T$. -/
lemma ae_intervalIntegrable_of_le_of_le (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u)
    {r t : ℝ≥0} (hrt : r ≤ t) (htT : t ≤ T) : ∀ᵐ ω ∂P, IntervalIntegrable
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) volume (r : ℝ) (t : ℝ) :=
  (h.ae_integrableOn_Icc htT).mono fun _ hω ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_le_coe.mpr hrt)).mpr
      (hω.mono_set (Icc_subset_Icc_left r.coe_nonneg))

/-- $L^1(P)$ integrability of the time-integrated generator over $[0, t]$ for $t \le T$. -/
lemma integrable_generator_integral (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u)
    {t : ℝ≥0} (ht : t ≤ T) : Integrable (fun ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) P :=
  (h.2.1 t ht).2

/-- $L^1(P)$ integrability of the time-integrated generator over $[r, t]$ for $r \le t \le T$. -/
lemma integrable_generator_integral_of_le_of_le (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u)
    {r t : ℝ≥0} (hrt : r ≤ t) (htT : t ≤ T) : Integrable (fun ω ↦
      ∫ s in (r : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) P := by
  refine ((h.integrable_generator_integral htT).sub
    (h.integrable_generator_integral (hrt.trans htT))).congr ?_
  filter_upwards [h.ae_intervalIntegrable (hrt.trans htT),
    h.ae_intervalIntegrable_of_le_of_le hrt htT] with _ h₁ h₂
  simp only [Pi.sub_apply]; rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]; ring

/-- The stopped space-time Dynkin process $t \mapsto M^{b, \sigma, X, u}_{\min(t, T)}$ is an
$\mathcal{F}$-martingale under $P$. -/
lemma martingale (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) :
    Martingale (fun t ω ↦ spaceTimeDynkinProcess b σ X u (min t T) ω) ℱ P := h.2.2

/-- Mean-zero property of `spaceTimeDynkinProcess` on $[0, T]$ under a finite measure. -/
theorem integral_spaceTimeDynkinProcess_eq_zero [IsFiniteMeasure P]
    (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, spaceTimeDynkinProcess b σ X u t ω ∂P = 0 := by
  have heq := h.martingale.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  rw [min_eq_left zero_le, min_eq_left ht] at heq
  simpa only [Measure.restrict_univ, spaceTimeDynkinProcess_zero, integral_zero] using heq.symm

/-- Space-time Dynkin expectation identity on a finite measure space for $t \le T$. -/
theorem integral_eval_sub_eq [IsFiniteMeasure P]
    (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, u (t : ℝ) (X t ω) ∂P) - (∫ ω, u 0 (X 0 ω) ∂P) = ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ),
        spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) ∂P := by
  have hM0 := h.integral_spaceTimeDynkinProcess_eq_zero ht
  have hut := h.integrable_eval ht; have hu0 := h.integrable_eval (zero_le (a := T))
  have hsub : ∫ ω, spaceTimeDynkinProcess b σ X u t ω ∂P =
      ((∫ ω, u (t : ℝ) (X t ω) ∂P) - (∫ ω, u 0 (X 0 ω) ∂P)) -
        ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) ∂P :=
    (integral_sub (hut.sub hu0) (h.integrable_generator_integral ht)).trans
      (congrArg (· - _) (integral_sub hut hu0))
  linarith

/-- Horizon monotonicity under a $\sigma$-finite filtration for $r \le T$. -/
theorem restrict_horizon [SigmaFiniteFiltration P ℱ]
    (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) {r : ℝ≥0} (hr : r ≤ T) :
    SolvesSpaceTimeDynkinOn b σ ℱ P r X u := by
  refine ⟨⟨h.stronglyAdapted, fun t ht ↦ h.integrable_eval (ht.trans hr)⟩,
    fun t ht ↦ ⟨h.ae_intervalIntegrable (ht.trans hr),
      h.integrable_generator_integral (ht.trans hr)⟩, ?_⟩
  have hmin : ∀ t : ℝ≥0, min (min r t) T = min t r :=
    fun t ↦ by rw [min_comm r t, min_eq_left ((min_le_right t r).trans hr)]
  simpa only [hmin] using h.martingale.const_min r

/-- Scalar multiplication closure for `ProbabilityTheory.SolvesSpaceTimeDynkinOn`. -/
theorem const_mul (c : ℝ) (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) :
    SolvesSpaceTimeDynkinOn b σ ℱ P T X (fun t x ↦ c * u t x) := by
  refine ⟨⟨fun t ↦ (h.stronglyMeasurable t).const_mul c,
      fun t ht ↦ (h.integrable_eval ht).const_mul c⟩,
    fun t ht ↦ ⟨(h.ae_intervalIntegrable ht).mono fun _ hω ↦ by
        simpa only [spaceTimeItoGenerator_const_mul] using hω.const_mul c,
      by simpa only [spaceTimeItoGenerator_const_mul, intervalIntegral.integral_const_mul] using
        (h.integrable_generator_integral ht).const_mul c⟩, ?_⟩
  simpa only [Pi.smul_def, smul_eq_mul, spaceTimeDynkinProcess_const_mul] using h.martingale.smul c

/-- Scalar-action closure for `SolvesSpaceTimeDynkinOn`. -/
lemma smul (c : ℝ) (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) :
    SolvesSpaceTimeDynkinOn b σ ℱ P T X (c • u) := h.const_mul c

/-- Negation closure for `ProbabilityTheory.SolvesSpaceTimeDynkinOn`. -/
theorem neg (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) :
    SolvesSpaceTimeDynkinOn b σ ℱ P T X (-u) := by simpa only [neg_one_smul] using h.smul (-1)

/-- Addition closure for locally $C^{1, 2}$ profiles with pathwise interval-integrable generator
trajectories on $[0, T]$. -/
theorem add (h₁ : SolvesSpaceTimeDynkinOn b σ ℱ P T X u₁)
    (h₂ : SolvesSpaceTimeDynkinOn b σ ℱ P T X u₂) (hi₁ : ∀ t ≤ T, ∀ ω, IntervalIntegrable
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u₁ s (X (Real.toNNReal s) ω)) volume 0 (t : ℝ))
    (hi₂ : ∀ t ≤ T, ∀ ω, IntervalIntegrable
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u₂ s (X (Real.toNNReal s) ω)) volume 0 (t : ℝ))
    (ht₁ : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun r ↦ u₁ r x) s)
    (ht₂ : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun r ↦ u₂ r x) s)
    (hx₁ : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (u₁ s) x)
    (hx₂ : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (u₂ s) x) :
    SolvesSpaceTimeDynkinOn b σ ℱ P T X (u₁ + u₂) := by
  have hae : ∀ {t : ℝ≥0}, t ≤ T → ∀ ω : Ω,
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ (u₁ + u₂) s (X (Real.toNNReal s) ω))
        =ᵐ[volume.restrict (uIoc 0 (t : ℝ))]
      fun s : ℝ ↦ spaceTimeItoGenerator b σ u₁ s (X (Real.toNNReal s) ω) +
        spaceTimeItoGenerator b σ u₂ s (X (Real.toNNReal s) ω) := fun {t} ht ω ↦
    (ae_restrict_uIoc_mem_Ioo t.coe_nonneg).mono fun s hs ↦ by
      have hsT : s ∈ Ioo (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩
      exact spaceTimeItoGenerator_add b σ (ht₁ hsT _) (ht₂ hsT _) (hx₁ hsT _) (hx₂ hsT _)
  have hint_eq : ∀ {t : ℝ≥0} (ht : t ≤ T) (ω : Ω),
      (∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ (u₁ + u₂) s (X (Real.toNNReal s) ω)) =
        (∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u₁ s (X (Real.toNNReal s) ω)) +
          ∫ s in (0 : ℝ)..(t : ℝ), spaceTimeItoGenerator b σ u₂ s (X (Real.toNNReal s) ω) :=
    fun {t} ht ω ↦ (intervalIntegral.integral_congr_ae_restrict (hae ht ω)).trans
      (intervalIntegral.integral_add (hi₁ t ht ω) (hi₂ t ht ω))
  refine ⟨⟨h₁.stronglyAdapted.add h₂.stronglyAdapted,
      fun t ht ↦ (h₁.integrable_eval ht).add (h₂.integrable_eval ht)⟩,
    fun t ht ↦ ⟨.of_forall fun ω ↦ ((hi₁ t ht ω).add (hi₂ t ht ω)).congr_ae (hae ht ω).symm,
      ((h₁.integrable_generator_integral ht).add
        (h₂.integrable_generator_integral ht)).congr (.of_forall fun ω ↦ (hint_eq ht ω).symm)⟩, ?_⟩
  rw [show (fun t ω ↦ spaceTimeDynkinProcess b σ X (u₁ + u₂) (min t T) ω) =
      (fun t ω ↦ spaceTimeDynkinProcess b σ X u₁ (min t T) ω) +
        fun t ω ↦ spaceTimeDynkinProcess b σ X u₂ (min t T) ω from funext₂ fun t ω ↦ by
      simp only [Pi.add_apply, spaceTimeDynkinProcess_apply, hint_eq (min_le_right t T) ω]; ring]
  exact h₁.martingale.add h₂.martingale

/-- Subtraction closure for `ProbabilityTheory.SolvesSpaceTimeDynkinOn`. -/
theorem sub (h₁ : SolvesSpaceTimeDynkinOn b σ ℱ P T X u₁)
    (h₂ : SolvesSpaceTimeDynkinOn b σ ℱ P T X u₂) (hi₁ : ∀ t ≤ T, ∀ ω, IntervalIntegrable
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u₁ s (X (Real.toNNReal s) ω)) volume 0 (t : ℝ))
    (hi₂ : ∀ t ≤ T, ∀ ω, IntervalIntegrable
      (fun s : ℝ ↦ spaceTimeItoGenerator b σ u₂ s (X (Real.toNNReal s) ω)) volume 0 (t : ℝ))
    (ht₁ : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun r ↦ u₁ r x) s)
    (ht₂ : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun r ↦ u₂ r x) s)
    (hx₁ : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (u₁ s) x)
    (hx₂ : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (u₂ s) x) :
    SolvesSpaceTimeDynkinOn b σ ℱ P T X (u₁ - u₂) := by
  rw [sub_eq_add_neg]
  refine h₁.add h₂.neg hi₁ (fun t ht ω ↦ ?_)
    ht₁ (fun _ hs x ↦ (ht₂ hs x).neg) hx₁ (fun _ hs x ↦ (hx₂ hs x).neg)
  simp only [spaceTimeItoGenerator_neg]; exact (hi₂ t ht ω).neg

end SolvesSpaceTimeDynkinOn
section SpaceTimeBridgesAndWitnesses
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Bridge from the autonomous Stroock–Varadhan martingale problem `IsMartingaleProblemSolution`. -/
theorem IsMartingaleProblemSolution.solvesSpaceTimeDynkinOn {b₀ σ₀ : ℝ → ℝ} {𝒟 : Set (ℝ → ℝ)}
    [SigmaFiniteFiltration P ℱ] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsMartingaleProblemSolution (itoGenerator b₀ σ₀) 𝒟 ℱ X P)
    (T : ℝ≥0) {f : ℝ → ℝ} (hf : f ∈ 𝒟) (hadp : StronglyAdapted ℱ (fun t ω ↦ f (X t ω)))
    (hint : ∀ t ≤ T, Integrable (fun ω ↦ f (X t ω)) P) :
    SolvesSpaceTimeDynkinOn (fun _ ↦ b₀) (fun _ ↦ σ₀) ℱ P T X (fun _ x ↦ f x) :=
  ⟨⟨hadp, hint⟩, fun t ht ↦ by
    simpa only [spaceTimeItoGenerator_timeIndependent] using
      ⟨hX.intervalIntegrable hf t, hX.integrable_intervalIntegral hf (hint t ht) (hint 0 zero_le)⟩,
    by simpa only [spaceTimeDynkinProcess_autonomous, min_comm T] using
      (hX.martingale_dynkinProcess hf).const_min T⟩

/-- Space-time heat-polynomial Brownian realization for $(t, x) \mapsto x^2 - t$ on $[0, T]$. -/
theorem solvesSpaceTimeDynkinOn_preBrownian_sq_sub_time {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) :
    SolvesSpaceTimeDynkinOn 0 (fun _ _ ↦ 1) ℱ P T W (fun t x ↦ x ^ 2 - t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hgen : ∀ s y : ℝ, spaceTimeItoGenerator 0 (fun _ _ ↦ 1) (fun t x ↦ x ^ 2 - t) s y = 0 := by
    intro s y
    have hdt : deriv (fun r : ℝ ↦ y ^ 2 - r) s = -1 := by
      simpa only [zero_sub] using
        (HasDerivAt.fun_sub (hasDerivAt_const s (y ^ 2)) (hasDerivAt_id' s)).deriv
    have hito := itoGenerator_sub 0 (fun _ ↦ 1) (f := fun z : ℝ ↦ z ^ 2) (g := fun _ ↦ s)
      (by fun_prop) contDiff_const y
    change itoGenerator 0 (fun _ ↦ 1) (fun z ↦ z ^ 2 - s) y = _ at hito
    rw [spaceTimeItoGenerator_apply, Pi.zero_apply, hdt, hito, itoGenerator_sq, itoGenerator_const]
    simp
  have hM_sq := hW.martingale_sq_sub
  refine ⟨⟨hM_sq.stronglyAdapted, fun t _ ↦ hM_sq.integrable t⟩, fun _ _ ↦ ?_, ?_⟩
  · simp only [hgen, intervalIntegral.integral_zero]
    exact ⟨.of_forall fun _ ↦ IntervalIntegrable.zero, integrable_zero _ _ _⟩
  · have hM_stop : Martingale (fun t ω ↦ W (min t T) ω ^ 2 - ((min t T : ℝ≥0) : ℝ)) ℱ P := by
      simpa only [min_comm T] using hM_sq.const_min T
    have hM0 := martingale_const_fun ℱ P ((hW.adapted 0).pow_const 2).stronglyMeasurable
      (hW.memLp_eval 0 (p := 2) (by simp)).integrable_sq
    rw [show (fun t ω ↦ spaceTimeDynkinProcess 0 (fun _ _ ↦ 1) W
        (fun r x ↦ x ^ 2 - r) (min t T) ω) =
      (fun t ω ↦ W (min t T) ω ^ 2 - ((min t T : ℝ≥0) : ℝ)) - fun _ ω ↦ W 0 ω ^ 2 from
      funext₂ fun t ω ↦ by
        rw [spaceTimeDynkinProcess_apply, Pi.sub_apply, Pi.sub_apply]
        simp only [hgen, intervalIntegral.integral_zero, sub_zero]]
    exact hM_stop.sub hM0

/-- Constant-coefficient affine space-time wave realization along $X_t = x_0 + b_0 t + \sigma_0
W_t$ for any real pre-Brownian motion $W$ relative to $\mathcal{F}$. -/
theorem solvesSpaceTimeDynkinOn_affine_preBrownian_affine {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (x₀ b₀ σ₀ c₀ c₁ c₂ : ℝ) :
    SolvesSpaceTimeDynkinOn (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) ℱ P T
      (fun t ω ↦ x₀ + b₀ * (t : ℝ) + σ₀ * W t ω) (fun t x ↦ c₀ + c₁ * x + c₂ * t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hgen : ∀ s y : ℝ, spaceTimeItoGenerator (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀)
      (fun t x ↦ c₀ + c₁ * x + c₂ * t) s y = c₂ + b₀ * c₁ := fun s y ↦ by
    have hdt : deriv (fun r : ℝ ↦ c₀ + c₁ * y + c₂ * r) s = c₂ := by
      simpa only [mul_one, zero_add] using (HasDerivAt.fun_add (hasDerivAt_const s (c₀ + c₁ * y))
          ((hasDerivAt_id' s).const_mul c₂)).deriv
    have haff : (fun z : ℝ ↦ c₀ + c₁ * z + c₂ * s) = fun z ↦ c₁ * z + (c₀ + c₂ * s) :=
      funext fun _ ↦ by ring
    rw [spaceTimeItoGenerator_apply, hdt, itoGenerator_eq_diffusionGenerator, haff,
      diffusionGenerator_affine]; ring
  have hadp : StronglyAdapted ℱ (fun t ω ↦
      c₀ + c₁ * (x₀ + b₀ * (t : ℝ) + σ₀ * W t ω) + c₂ * (t : ℝ)) := fun t ↦
    (stronglyMeasurable_const.add ((stronglyMeasurable_const.add
      ((hW.adapted t).stronglyMeasurable.const_mul σ₀)).const_mul c₁)).add stronglyMeasurable_const
  have hint : ∀ t : ℝ≥0, Integrable (fun ω ↦
      c₀ + c₁ * (x₀ + b₀ * (t : ℝ) + σ₀ * W t ω) + c₂ * (t : ℝ)) P := fun t ↦ by
    rw [show (fun ω ↦ c₀ + c₁ * (x₀ + b₀ * (t : ℝ) + σ₀ * W t ω) + c₂ * (t : ℝ)) =
      fun ω ↦ (c₀ + c₁ * x₀ + (c₁ * b₀ + c₂) * (t : ℝ)) + (c₁ * σ₀) * W t ω from
      funext fun _ ↦ by ring]
    exact (integrable_const _).add ((hW.integrable_eval t).const_mul _)
  refine ⟨⟨hadp, fun t _ ↦ hint t⟩, fun _ _ ↦ ?_, ?_⟩
  · simp only [hgen, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact ⟨.of_forall fun _ ↦ intervalIntegrable_const, integrable_const _⟩
  · have hM_stop : Martingale (fun t ω ↦ W (min t T) ω) ℱ P := by
      simpa only [min_comm T] using hW.martingale.const_min T
    have hM0 := martingale_const_fun ℱ P (hW.adapted 0).stronglyMeasurable (hW.integrable_eval 0)
    rw [show (fun t ω ↦ spaceTimeDynkinProcess (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀)
        (fun r ω' ↦ x₀ + b₀ * (r : ℝ) + σ₀ * W r ω') (fun r x ↦ c₀ + c₁ * x + c₂ * r)
        (min t T) ω) = (c₁ * σ₀) • ((fun t ω ↦ W (min t T) ω) - fun _ ω ↦ W 0 ω) from
      funext₂ fun t ω ↦ by
        rw [spaceTimeDynkinProcess_apply]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hgen,
          intervalIntegral.integral_const, sub_zero, NNReal.coe_zero]; ring]
    exact (hM_stop.sub hM0).smul (c₁ * σ₀)

/-- Separating non-example: no real pre-Brownian motion $W$ relative to $\mathcal{F}$ satisfies the
zero-volatility space-time Dynkin relation for $(t, x) \mapsto x^2$ on $[0, 1]$. -/
theorem not_solvesSpaceTimeDynkinOn_preBrownian_sq_zero_vol {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) :
    ¬ SolvesSpaceTimeDynkinOn 0 0 ℱ P 1 W (fun _ x ↦ x ^ 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; intro hsol
  have hdyn := hsol.integral_eval_sub_eq (le_rfl : (1 : ℝ≥0) ≤ 1)
  simp only [spaceTimeItoGenerator_timeIndependent, itoGenerator_zero_zero, Pi.zero_apply,
    intervalIntegral.integral_zero, integral_zero] at hdyn
  have hsq := hW.martingale_sq_sub.setIntegral_eq (zero_le (a := (1 : ℝ≥0))) MeasurableSet.univ
  have hW1_sq := (hW.memLp_eval 1 (p := 2) (by simp)).integrable_sq
  simp only [Measure.restrict_univ, NNReal.coe_zero, sub_zero, NNReal.coe_one,
    integral_sub hW1_sq (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul] at hsq
  linarith

end SpaceTimeBridgesAndWitnesses

/-- Concrete `[Nontrivial]` witness on $(\mathbb{R}, \mathcal{N}(0, 1))$: $X_t(\omega) = \omega + t$
satisfies `SolvesSpaceTimeDynkinOn` for $(t, x) \mapsto x$ under $(1, 0)$ while failing $(0, 1)$. -/
theorem exists_solvesSpaceTimeDynkinOn_gaussianReal :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ)) (X : ℝ≥0 → ℝ → ℝ),
      (∀ t, Function.Injective (X t)) ∧
      SolvesSpaceTimeDynkinOn (fun _ _ ↦ 1) 0 ℱ (gaussianReal 0 1) 1 X (fun _ x ↦ x) ∧
      ¬ SolvesSpaceTimeDynkinOn 0 (fun _ _ ↦ 1) ℱ (gaussianReal 0 1) 1 X (fun _ x ↦ x) := by
  let mR : MeasurableSpace ℝ := inferInstance
  let ℱ : Filtration ℝ≥0 mR := ⟨fun _ ↦ mR, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let X : ℝ≥0 → ℝ → ℝ := fun t ω ↦ ω + (t : ℝ)
  have hid_int : Integrable (fun ω : ℝ ↦ ω) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  refine ⟨ℱ, X, fun _ _ _ h ↦ by dsimp only [X] at h; linarith, ?_, ?_⟩
  · have hgen : ∀ s y : ℝ, spaceTimeItoGenerator (fun _ _ ↦ 1) 0 (fun _ x ↦ x) s y = 1 :=
      fun _ y ↦ (spaceTimeItoGenerator_timeIndependent _ _ _ _ _).trans
        (itoGenerator_id (fun _ ↦ 1) 0 y)
    refine ⟨⟨fun _ ↦ (measurable_id.add measurable_const).stronglyMeasurable,
        fun t _ ↦ hid_int.add (integrable_const (t : ℝ))⟩, fun _ _ ↦ ?_, ?_⟩
    · simp only [hgen, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      exact ⟨.of_forall fun _ ↦ intervalIntegrable_const, integrable_const _⟩
    · rw [show (fun t ω ↦ spaceTimeDynkinProcess (fun _ _ ↦ 1) 0 X (fun _ x ↦ x) (min t 1) ω) =
        0 from funext₂ fun t ω ↦ by
          rw [spaceTimeDynkinProcess_apply, Pi.zero_apply, Pi.zero_apply]
          simp only [hgen, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, X,
            NNReal.coe_zero, add_zero]; ring]
      exact martingale_zero ℝ ℱ (gaussianReal 0 1)
  · intro hbad; have h0 := hbad.integral_eval_sub_eq (le_rfl : (1 : ℝ≥0) ≤ 1)
    have hgen0 : ∀ s y : ℝ, spaceTimeItoGenerator 0 (fun _ _ ↦ 1) (fun _ x ↦ x) s y = 0 :=
      fun _ _ ↦ by rw [spaceTimeItoGenerator_timeIndependent]; simp
    simp only [hgen0, intervalIntegral.integral_zero, integral_zero, X, NNReal.coe_one,
      NNReal.coe_zero, add_zero] at h0
    rw [integral_add hid_int (integrable_const (1 : ℝ)), integral_const, probReal_univ,
      one_smul] at h0; linarith

/-! ### Direct nonlinear Pardoux–Peng Feynman–Kac BSDE representation -/

section NonlinearFeynmanKacRepresentation
variable {Ω : Type*}

/-- Stopped Markov BSDE value process $Y^u_t(\omega) = u(\min(t, T), X_{\min(t, T)}(\omega))$. -/
def bsdeMarkovValue (T : ℝ≥0) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  u ((min t T : ℝ≥0) : ℝ) (X (min t T) ω)

/-- Definitional equality for `bsdeMarkovValue`. -/
lemma bsdeMarkovValue_def (T : ℝ≥0) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    bsdeMarkovValue T u X = fun t ω ↦ u ((min t T : ℝ≥0) : ℝ) (X (min t T) ω) := rfl

/-- Pointwise evaluation of `bsdeMarkovValue` at $(t, \omega)$. -/
@[simp, grind =] lemma bsdeMarkovValue_apply (T : ℝ≥0) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : bsdeMarkovValue T u X t ω = u ((min t T : ℝ≥0) : ℝ) (X (min t T) ω) := rfl

/-- For $t \le T$, `bsdeMarkovValue` evaluates directly to $u(t, X_t(\omega))$. -/
lemma bsdeMarkovValue_of_le {T t : ℝ≥0} (ht : t ≤ T) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bsdeMarkovValue T u X t ω = u (t : ℝ) (X t ω) := by rw [bsdeMarkovValue_apply, min_eq_left ht]

/-- At maturity $t = T$, `bsdeMarkovValue` evaluates to $u(T, X_T(\omega))$. -/
lemma bsdeMarkovValue_at_horizon (T : ℝ≥0) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bsdeMarkovValue T u X T ω = u (T : ℝ) (X T ω) := by simp [bsdeMarkovValue_apply]

/-- Stopped Markov BSDE volatility-gradient control process
$Z^u_t(\omega) = \mathcal{Z}_\sigma(u)(\min(t, T), X_{\min(t, T)}(\omega))$. -/
noncomputable def bsdeMarkovControl (σ : ℝ → ℝ → ℝ) (T : ℝ≥0) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := bsdeVolGrad σ u ((min t T : ℝ≥0) : ℝ) (X (min t T) ω)

/-- Definitional equality for `bsdeMarkovControl`. -/
lemma bsdeMarkovControl_def (σ : ℝ → ℝ → ℝ) (T : ℝ≥0) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    bsdeMarkovControl σ T u X =
      fun t ω ↦ bsdeVolGrad σ u ((min t T : ℝ≥0) : ℝ) (X (min t T) ω) := rfl

/-- Pointwise evaluation of `bsdeMarkovControl` at $(t, \omega)$. -/
@[simp, grind =] lemma bsdeMarkovControl_apply (σ : ℝ → ℝ → ℝ) (T : ℝ≥0) (u : ℝ → ℝ → ℝ)
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : bsdeMarkovControl σ T u X t ω =
      bsdeVolGrad σ u ((min t T : ℝ≥0) : ℝ) (X (min t T) ω) := rfl

/-- For $t \le T$, `bsdeMarkovControl` evaluates to $\mathcal{Z}_\sigma(u)(t, X_t(\omega))$. -/
lemma bsdeMarkovControl_of_le (σ : ℝ → ℝ → ℝ) {T t : ℝ≥0} (ht : t ≤ T) (u : ℝ → ℝ → ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bsdeMarkovControl σ T u X t ω = bsdeVolGrad σ u (t : ℝ) (X t ω) := by
  rw [bsdeMarkovControl_apply, min_eq_left ht]

/-- At maturity $t = T$, `bsdeMarkovControl` evaluates to
$\mathcal{Z}_\sigma(u)(T, X_T(\omega))$. -/
lemma bsdeMarkovControl_at_horizon (σ : ℝ → ℝ → ℝ) (T : ℝ≥0) (u : ℝ → ℝ → ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bsdeMarkovControl σ T u X T ω = bsdeVolGrad σ u (T : ℝ) (X T ω) := by
  simp [bsdeMarkovControl_apply]

/-- Pathwise-coupled Markovian BSDE driver
$\hat{g}_u(s, \omega, y) = g(s, X_s(\omega), y, Z^u_s(\omega))$. -/
noncomputable def bsdePathwiseCoupledDriver (σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (T : ℝ≥0)
    (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ :=
  g (s : ℝ) (X s ω) y (bsdeMarkovControl σ T u X s ω)

/-- Definitional equality for `bsdePathwiseCoupledDriver`. -/
lemma bsdePathwiseCoupledDriver_def (σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (T : ℝ≥0)
    (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) : bsdePathwiseCoupledDriver σ g T u X =
      fun (s : ℝ≥0) (ω : Ω) (y : ℝ) ↦ g (s : ℝ) (X s ω) y (bsdeMarkovControl σ T u X s ω) := rfl

/-- Pointwise evaluation of `bsdePathwiseCoupledDriver` at $(s, \omega, y)$. -/
@[simp, grind =] lemma bsdePathwiseCoupledDriver_apply (σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (T : ℝ≥0) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    bsdePathwiseCoupledDriver σ g T u X s ω y =
      g (s : ℝ) (X s ω) y (bsdeMarkovControl σ T u X s ω) := rfl

/-- Evaluation of `bsdePathwiseCoupledDriver` along `bsdeMarkovValue` for $s \le T$. -/
lemma bsdePathwiseCoupledDriver_eval_of_le (σ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) {T s : ℝ≥0}
    (hs : s ≤ T) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bsdePathwiseCoupledDriver σ g T u X s ω (bsdeMarkovValue T u X s ω) =
      g (s : ℝ) (X s ω) (u (s : ℝ) (X s ω)) (bsdeVolGrad σ u (s : ℝ) (X s ω)) := by
  rw [bsdePathwiseCoupledDriver_apply, bsdeMarkovValue_of_le hs, bsdeMarkovControl_of_le σ hs]

end NonlinearFeynmanKacRepresentation
namespace SolvesSpaceTimeDynkinOn
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b σ : ℝ → ℝ → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {u : ℝ → ℝ → ℝ}

/-- Without any auxiliary hypotheses, `bsdeMarkovValue T u X` inherits strong
$\mathcal{F}$-adaptedness from `SolvesSpaceTimeDynkinOn`. -/
theorem stronglyAdapted_bsdeMarkovValue (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) :
    StronglyAdapted ℱ (bsdeMarkovValue T u X) :=
  fun t ↦ (h.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T))

/-- **Direct nonlinear Pardoux–Peng Feynman–Kac BSDE representation** (trajectory-a.e. form). -/
theorem isBSDEMartingaleSolution {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ}
    (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u)
    (hT_eq : (fun ω ↦ u (T : ℝ) (X T ω)) =ᵐ[P] fun ω ↦ Φ (X T ω))
    (hres : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc 0 (T : ℝ))),
      bsdeSemilinearResidual b σ g u s (X (Real.toNNReal s) ω) = 0) :
    IsBSDEMartingaleSolution ℱ P T (fun ω ↦ Φ (X T ω))
      (bsdePathwiseCoupledDriver σ g T u X) (bsdeMarkovValue T u X)
      (fun t ω ↦ spaceTimeDynkinProcess b σ X u (min t T) ω) := by
  rw [isBSDEMartingaleSolution_iff]
  refine ⟨⟨h.stronglyAdapted_bsdeMarkovValue, fun t ht ↦ ?_⟩, h.martingale, fun t ht ↦ ?_⟩
  · rw [show bsdeMarkovValue T u X t = fun ω ↦ u (t : ℝ) (X t ω) from
      funext fun ω ↦ bsdeMarkovValue_of_le ht u X ω]; exact h.integrable_eval ht
  · have ht_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
    have hsub_set : uIoc (t : ℝ) (T : ℝ) ⊆ Icc 0 (T : ℝ) :=
      uIoc_of_le ht_coe ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_left t.coe_nonneg)
    have hae_drv : ∀ᵐ ω ∂P, (fun s : ℝ ↦ bsdePathwiseCoupledDriver σ g T u X (Real.toNNReal s) ω
            (bsdeMarkovValue T u X (Real.toNNReal s) ω)) =ᵐ[volume.restrict (uIoc (t : ℝ) (T : ℝ))]
        fun s : ℝ ↦ -spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) := by
      filter_upwards [hres] with ω hω
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_set hω,
        ae_restrict_mem measurableSet_uIoc] with s hs_res hs_mem
      rw [uIoc_of_le ht_coe] at hs_mem
      rw [bsdePathwiseCoupledDriver_eval_of_le σ g (Real.toNNReal_le_iff_le_coe.mpr hs_mem.2) u X ω,
        Real.coe_toNNReal s (t.coe_nonneg.trans hs_mem.1.le)]
      rw [bsdeSemilinearResidual_eq_spaceTimeItoGenerator_add] at hs_res; linarith
    have hint_eq :
        (fun ω ↦ ∫ s in (t : ℝ)..(T : ℝ), bsdePathwiseCoupledDriver σ g T u X (Real.toNNReal s) ω
            (bsdeMarkovValue T u X (Real.toNNReal s) ω)) =ᵐ[P]
          fun ω ↦ -∫ s in (t : ℝ)..(T : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) :=
      hae_drv.mono fun _ hω ↦
        (intervalIntegral.integral_congr_ae_restrict hω).trans intervalIntegral.integral_neg
    refine ⟨(h.ae_intervalIntegrable_of_le_of_le ht le_rfl).and hae_drv |>.mono
      fun _ ⟨hi, heq⟩ ↦ hi.neg.congr_ae heq.symm,
      (h.integrable_generator_integral_of_le_of_le ht le_rfl).neg.congr hint_eq.symm, ?_⟩
    filter_upwards [hT_eq, h.ae_intervalIntegrable ht,
      h.ae_intervalIntegrable_of_le_of_le ht le_rfl, hint_eq] with ω hTω hi0t hitT hIω
    have hinc := spaceTimeDynkinProcess_sub b σ X u hi0t hitT
    have hIω' : (∫ s in (t : ℝ)..(T : ℝ), bsdePathwiseCoupledDriver σ g T u X (Real.toNNReal s) ω
        (bsdeMarkovValue T u X (Real.toNNReal s) ω)) =
        -∫ s in (t : ℝ)..(T : ℝ), spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) := hIω
    rw [bsdeMarkovValue_of_le ht, min_self, min_eq_left ht, hIω', ← hTω]; linarith

/-- **Direct nonlinear Pardoux–Peng Feynman–Kac BSDE representation for classical PDE solutions**
`IsClassicalBSDESolution b σ g Φ (T : ℝ) u`. -/
theorem isBSDEMartingaleSolution_of_isClassicalBSDESolution {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    {Φ : ℝ → ℝ} (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u)
    (hu : IsClassicalBSDESolution b σ g Φ (T : ℝ) u) :
    IsBSDEMartingaleSolution ℱ P T (fun ω ↦ Φ (X T ω))
      (bsdePathwiseCoupledDriver σ g T u X) (bsdeMarkovValue T u X)
      (fun t ω ↦ spaceTimeDynkinProcess b σ X u (min t T) ω) :=
  h.isBSDEMartingaleSolution (.of_forall fun ω ↦ hu.terminal_eq (X T ω))
    (.of_forall fun _ ↦ (ae_restrict_Icc_mem_Ioo 0 (T : ℝ)).mono
      fun _ hs ↦ hu.residual_eq_zero hs _)

/-- **Nonlinear Feynman–Kac conditional expectation formula** (trajectory-a.e. form). -/
theorem condExp_bsde_ae_eq [SigmaFiniteFiltration P ℱ] {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ}
    (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u)
    (hT_eq : (fun ω ↦ u (T : ℝ) (X T ω)) =ᵐ[P] fun ω ↦ Φ (X T ω))
    (hres : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc 0 (T : ℝ))),
      bsdeSemilinearResidual b σ g u s (X (Real.toNNReal s) ω) = 0) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ u (t : ℝ) (X t ω)) =ᵐ[P] P[fun ω ↦ Φ (X T ω) +
      ∫ s in (t : ℝ)..(T : ℝ), g s (X (Real.toNNReal s) ω) (u s (X (Real.toNNReal s) ω))
        (bsdeVolGrad σ u s (X (Real.toNNReal s) ω)) | ℱ t] := by
  have hcond := (h.isBSDEMartingaleSolution hT_eq hres).condExp_ae_eq ht
  have ht_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
  have hrhs_eq : (fun ω ↦ Φ (X T ω) + ∫ s in (t : ℝ)..(T : ℝ),
        bsdePathwiseCoupledDriver σ g T u X (Real.toNNReal s) ω
          (bsdeMarkovValue T u X (Real.toNNReal s) ω)) =
      fun ω ↦ Φ (X T ω) + ∫ s in (t : ℝ)..(T : ℝ),
        g s (X (Real.toNNReal s) ω) (u s (X (Real.toNNReal s) ω))
          (bsdeVolGrad σ u s (X (Real.toNNReal s) ω)) := funext fun ω ↦
    congrArg (Φ (X T ω) + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht_coe] at hs
      rw [bsdePathwiseCoupledDriver_eval_of_le σ g (Real.toNNReal_le_iff_le_coe.mpr hs.2) u X ω,
        Real.coe_toNNReal s (t.coe_nonneg.trans hs.1)])
  rwa [show bsdeMarkovValue T u X t = fun ω ↦ u (t : ℝ) (X t ω) from
    funext fun ω ↦ bsdeMarkovValue_of_le ht u X ω, hrhs_eq] at hcond

/-- **Nonlinear Feynman–Kac conditional expectation formula for classical PDE solutions**
`IsClassicalBSDESolution b σ g Φ (T : ℝ) u`. -/
theorem condExp_bsde_ae_eq_of_isClassicalBSDESolution [SigmaFiniteFiltration P ℱ]
    {g : ℝ → ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} (h : SolvesSpaceTimeDynkinOn b σ ℱ P T X u)
    (hu : IsClassicalBSDESolution b σ g Φ (T : ℝ) u) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ u (t : ℝ) (X t ω)) =ᵐ[P] P[fun ω ↦ Φ (X T ω) +
      ∫ s in (t : ℝ)..(T : ℝ), g s (X (Real.toNNReal s) ω) (u s (X (Real.toNNReal s) ω))
        (bsdeVolGrad σ u s (X (Real.toNNReal s) ω)) | ℱ t] :=
  h.condExp_bsde_ae_eq (.of_forall fun ω ↦ hu.terminal_eq (X T ω))
    (.of_forall fun _ ↦ (ae_restrict_Icc_mem_Ioo 0 (T : ℝ)).mono
      fun _ hs ↦ hu.residual_eq_zero hs _) ht

end SolvesSpaceTimeDynkinOn

/-! ### Quadratic-variation energy and orthogonality identities for $Z^u$ -/

section QuadraticVariationEnergy

/-- Deterministic space-time Leibniz / carré du champ identity
$\mathcal{G}_{b, \sigma}(u^2)(s, x) - 2 u(s, x)\,\mathcal{G}_{b, \sigma}(u)(s, x) =
\mathcal{Z}_\sigma(u)(s, x)^2$. -/
theorem spaceTimeItoGenerator_sq_sub_two_mul (b σ u : ℝ → ℝ → ℝ) {s x : ℝ}
    (hx : ContDiffAt ℝ 2 (u s) x) (hs : DifferentiableAt ℝ (fun r ↦ u r x) s) :
    spaceTimeItoGenerator b σ (u ^ 2) s x - 2 * u s x * spaceTimeItoGenerator b σ u s x =
      bsdeVolGrad σ u s x ^ 2 := by
  have hx_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u s) y :=
    (hx.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hxx := (hx.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdt : HasDerivAt (fun r ↦ (u ^ 2) r x) (2 * u s x * deriv (fun r ↦ u r x) s) s := by
    change HasDerivAt (fun r ↦ u r x ^ 2) _ s
    simpa only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using hs.hasDerivAt.fun_pow 2
  have hdx_ev : deriv ((u ^ 2) s) =ᶠ[𝓝 x] fun y ↦ 2 * u s y * deriv (u s) y := by
    filter_upwards [hx_ev] with y hy; change deriv (fun z ↦ u s z ^ 2) y = 2 * u s y * deriv (u s) y
    simpa only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using (hy.hasDerivAt.fun_pow 2).deriv
  have hdxx := (EventuallyEq.hasDerivAt_iff hdx_ev).mpr
    ((hx_ev.self_of_nhds.hasDerivAt.const_mul 2).mul hxx.hasDerivAt)
  rw [spaceTimeItoGenerator_apply, spaceTimeItoGenerator_apply, itoGenerator_apply,
    itoGenerator_apply, bsdeVolGrad_apply, hdt.deriv, hdx_ev.self_of_nhds, hdxx.deriv]; ring

/-- Trajectory carré du champ identity on $(0, T)$ yielding $(Z^u_s(\omega))^2$. -/
theorem spaceTimeItoGenerator_sq_sub_two_mul_along_trajectory {Ω : Type*}
    (b σ u : ℝ → ℝ → ℝ) {T : ℝ≥0} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (T : ℝ)) (hx : ContDiffAt ℝ 2 (u s) (X (Real.toNNReal s) ω))
    (ht : DifferentiableAt ℝ (fun r ↦ u r (X (Real.toNNReal s) ω)) s) :
    spaceTimeItoGenerator b σ (u ^ 2) s (X (Real.toNNReal s) ω) - 2 * u s (X (Real.toNNReal s) ω) *
          spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) =
      bsdeMarkovControl σ T u X (Real.toNNReal s) ω ^ 2 := by
  rw [bsdeMarkovControl_of_le σ (Real.toNNReal_le_iff_le_coe.mpr hs.2.le),
    Real.coe_toNNReal s hs.1.le]
  exact spaceTimeItoGenerator_sq_sub_two_mul b σ u hx ht

private lemma integrable_cross_and_sub_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    (hf_sq : Integrable (fun ω ↦ f ω ^ 2) P) (hg_sq : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ f ω * (g ω - f ω)) P ∧ Integrable (fun ω ↦ (g ω - f ω) ^ 2) P := by
  have hprod : Integrable (fun ω ↦ f ω * g ω) P := by
    refine ((hf_sq.add hg_sq).const_mul (1 / 2 : ℝ)).mono' (hf_meas.mul hg_meas)
      (.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total 0 (f ω * g ω) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (f ω - g ω)]
    · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (f ω + g ω)]
  refine ⟨?_, ?_⟩
  · rw [show (fun ω ↦ f ω * (g ω - f ω)) = fun ω ↦ f ω * g ω - f ω ^ 2 from funext fun _ ↦ by ring]
    exact hprod.sub hf_sq
  · rw [show (fun ω ↦ (g ω - f ω) ^ 2) = fun ω ↦ (g ω ^ 2 + f ω ^ 2) - 2 * (f ω * g ω) from
      funext fun _ ↦ by ring]
    exact (hg_sq.add hf_sq).sub (hprod.const_mul 2)

namespace SolvesSpaceTimeDynkinOn
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {b σ : ℝ → ℝ → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {u : ℝ → ℝ → ℝ}

/-- **Second-moment difference energy identity for $Z^u$** (without requiring $Z^u \in
L^2([0, t] \times \Omega)$ or $0 < T$): $\int u(t, X_t)^2\,\mathrm{d}P - \int u(0, X_0)^2\,
\mathrm{d}P = \int (\int_0^t (Z^u_s)^2\,\mathrm{d}s)\,\mathrm{d}P$. -/
theorem integral_sq_sub_eq_control_sq [IsFiniteMeasure P]
    (hu2 : SolvesSpaceTimeDynkinOn b σ ℱ P T X (u ^ 2))
    (hx : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (u s) x)
    (ht_diff : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun r ↦ u r x) s)
    (hGu : ∀ᵐ ω ∂P, ∀ s ∈ Ioo (0 : ℝ) (T : ℝ),
      spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) = 0) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, u (t : ℝ) (X t ω) ^ 2 ∂P) - (∫ ω, u 0 (X 0 ω) ^ 2 ∂P) =
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), bsdeMarkovControl σ T u X (Real.toNNReal s) ω ^ 2) ∂P := by
  have hd := hu2.integral_eval_sub_eq ht; simp only [Pi.pow_apply] at hd; rw [hd]
  refine integral_congr_ae (hGu.mono fun ω hω ↦ intervalIntegral.integral_congr_ae_restrict ?_)
  filter_upwards [ae_restrict_uIoc_mem_Ioo t.coe_nonneg] with s hs
  have hs_Ioo : s ∈ Ioo (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩
  have hcarre := spaceTimeItoGenerator_sq_sub_two_mul_along_trajectory b σ u X ω hs_Ioo
    (hx hs_Ioo _) (ht_diff hs_Ioo _)
  rw [hω s hs_Ioo, mul_zero, sub_zero] at hcarre; exact hcarre

/-- **Expanded quadratic-variation energy identity for $Z^u$** (without requiring $Z^u \in
L^2([0, t] \times \Omega)$ or $0 < T$): $\int (u_t - u_0)^2\,\mathrm{d}P + 2\int u_0(u_t - u_0)\,
\mathrm{d}P = \int (\int_0^t (Z^u_s)^2\,\mathrm{d}s)\,\mathrm{d}P$. -/
theorem integral_sub_sq_add_two_mul_eq_control_sq [IsFiniteMeasure P]
    (hu : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) (hu2 : SolvesSpaceTimeDynkinOn b σ ℱ P T X (u ^ 2))
    (hx : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (u s) x)
    (ht_diff : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun r ↦ u r x) s)
    (hGu : ∀ᵐ ω ∂P, ∀ s ∈ Ioo (0 : ℝ) (T : ℝ),
      spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) = 0) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, (u (t : ℝ) (X t ω) - u 0 (X 0 ω)) ^ 2 ∂P) +
        2 * (∫ ω, u 0 (X 0 ω) * (u (t : ℝ) (X t ω) - u 0 (X 0 ω)) ∂P) =
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), bsdeMarkovControl σ T u X (Real.toNNReal s) ω ^ 2) ∂P := by
  have hsq_t : Integrable (fun ω ↦ u (t : ℝ) (X t ω) ^ 2) P := hu2.integrable_eval ht
  have hsq_0 : Integrable (fun ω ↦ u 0 (X 0 ω) ^ 2) P := hu2.integrable_eval zero_le
  obtain ⟨hcross, hsub_sq⟩ := integrable_cross_and_sub_sq (f := fun ω ↦ u 0 (X 0 ω))
    (g := fun ω ↦ u (t : ℝ) (X t ω)) ((hu.stronglyMeasurable 0).mono (ℱ.le 0)).aestronglyMeasurable
    ((hu.stronglyMeasurable t).mono (ℱ.le t)).aestronglyMeasurable hsq_0 hsq_t
  have halg : (∫ ω, (u (t : ℝ) (X t ω) - u 0 (X 0 ω)) ^ 2 ∂P) +
        2 * (∫ ω, u 0 (X 0 ω) * (u (t : ℝ) (X t ω) - u 0 (X 0 ω)) ∂P) =
      (∫ ω, u (t : ℝ) (X t ω) ^ 2 ∂P) - ∫ ω, u 0 (X 0 ω) ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_add hsub_sq (hcross.const_mul 2),
      ← integral_sub hsq_t hsq_0]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  rw [halg]; exact hu2.integral_sq_sub_eq_control_sq hx ht_diff hGu ht

/-- **Martingale-increment variance / orthogonality energy identity for $Z^u$** (without requiring
$Z^u \in L^2([0, t] \times \Omega)$ or $0 < T$): $\int (u(t, X_t) - u(0, X_0))^2\,\mathrm{d}P =
\int (\int_0^t (Z^u_s)^2\,\mathrm{d}s)\,\mathrm{d}P$. -/
theorem integral_sub_sq_eq_control_sq [IsFiniteMeasure P]
    (hu : SolvesSpaceTimeDynkinOn b σ ℱ P T X u) (hu2 : SolvesSpaceTimeDynkinOn b σ ℱ P T X (u ^ 2))
    (hx : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (u s) x)
    (ht_diff : ∀ ⦃s⦄, s ∈ Ioo (0 : ℝ) (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun r ↦ u r x) s)
    (hGu : ∀ᵐ ω ∂P, ∀ s ∈ Ioo (0 : ℝ) (T : ℝ),
      spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω) = 0) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, (u (t : ℝ) (X t ω) - u 0 (X 0 ω)) ^ 2 ∂P) =
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), bsdeMarkovControl σ T u X (Real.toNNReal s) ω ^ 2) ∂P := by
  let U₀ : Ω → ℝ := fun ω ↦ u ((0 : ℝ≥0) : ℝ) (X 0 ω)
  let U_t : Ω → ℝ := fun ω ↦ u (t : ℝ) (X t ω)
  have hcross_int : Integrable (U₀ * (U_t - U₀)) P :=
    (integrable_cross_and_sub_sq ((hu.stronglyMeasurable 0).mono (ℱ.le 0)).aestronglyMeasurable
      ((hu.stronglyMeasurable t).mono (ℱ.le t)).aestronglyMeasurable
      (hu2.integrable_eval zero_le) (hu2.integrable_eval ht)).1
  have hdiff_ae : U_t - U₀ =ᵐ[P] fun ω ↦ spaceTimeDynkinProcess b σ X u (min t T) ω := by
    filter_upwards [hGu] with ω hω
    have hI0 : (∫ s in (0 : ℝ)..(t : ℝ),
        spaceTimeItoGenerator b σ u s (X (Real.toNNReal s) ω)) = 0 :=
      (intervalIntegral.integral_congr_ae_restrict
        ((ae_restrict_uIoc_mem_Ioo t.coe_nonneg).mono fun s hs ↦
          hω s ⟨hs.1, hs.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩)).trans
        intervalIntegral.integral_zero
    simp only [Pi.sub_apply, U_t, U₀, NNReal.coe_zero, min_eq_left ht,
      spaceTimeDynkinProcess_apply, hI0, sub_zero]
  have hcond_diff : P[U_t - U₀ | ℱ 0] =ᵐ[P] 0 := by
    filter_upwards [condExp_congr_ae (m := ℱ 0) hdiff_ae,
      hu.martingale.condExp_ae_eq (zero_le (a := t))] with ω h₁ h₂
    rw [h₁, h₂, min_eq_left zero_le, spaceTimeDynkinProcess_zero]; rfl
  have hcond_cross : P[U₀ * (U_t - U₀) | ℱ 0] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hu.stronglyMeasurable 0) hcross_int
      ((hu.integrable_eval ht).sub (hu.integrable_eval zero_le)), hcond_diff] with ω h₁ h₂
    rw [h₁, Pi.mul_apply, h₂, Pi.zero_apply, mul_zero]
  have hcross_zero : ∫ ω, u 0 (X 0 ω) * (u (t : ℝ) (X t ω) - u 0 (X 0 ω)) ∂P = 0 := by
    change ∫ ω, (U₀ * (U_t - U₀)) ω ∂P = 0
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae hcond_cross]; simp
  have hexp := hu.integral_sub_sq_add_two_mul_eq_control_sq hu2 hx ht_diff hGu ht
  rwa [hcross_zero, mul_zero, add_zero] at hexp

end SolvesSpaceTimeDynkinOn
end QuadraticVariationEnergy

/-! ### Converse trajectory-to-PDE principle and Black–Scholes delta-hedging equivalence -/

section ConverseTrajectoryAndBlackScholes

/-- **Single-start converse trajectory-to-PDE lemma**: on any `SFinite` nonzero measure space, if
$\mathcal{R}_{b, \sigma, g}(u)$ is continuous on $[t_0, T) \times \mathbb{R}$ ($t_0 < T$) and
vanishes $(\mathrm{Leb}_{[t_0, T)} \otimes P)$-a.e. along a $P$-a.s. continuous process $X$ on
$[t_0, T)$ started at $X_{t_0} = x_0$ $P$-a.e., then $\mathcal{R}_{b, \sigma, g}(u)(t_0, x_0) =
0$. -/
theorem bsdeSemilinearResidual_eq_zero_of_ae_eq_zero_along_process
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] [NeZero P]
    {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t₀ T x₀ : ℝ} {X : ℝ → Ω → ℝ} (ht₀ : t₀ < T)
    (hcont : ContinuousOn (Function.uncurry (bsdeSemilinearResidual b σ g u)) (Ico t₀ T ×ˢ univ))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ X s ω) (Ico t₀ T)) (hX_start : ∀ᵐ ω ∂P, X t₀ ω = x₀)
    (hX_res : ∀ᵐ p ∂(volume.restrict (Ico t₀ T)).prod P,
      bsdeSemilinearResidual b σ g u p.1 (X p.1 p.2) = 0) :
    bsdeSemilinearResidual b σ g u t₀ x₀ = 0 :=
  TauCeti.eq_of_ae_eq_along_process (P := P) (D := univ ×ˢ Ico t₀ T)
    (F := Function.uncurry (bsdeSemilinearResidual b σ g u) ∘ Prod.swap) (G := fun _ ↦ (0 : ℝ)) ht₀
    (hcont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩) continuousOn_const hX_cont
    (.of_forall fun _ _ ht ↦ ⟨trivial, ht⟩) hX_start hX_res

/-- **Converse trajectory-to-PDE principle on $[0, T) \times \mathbb{R}$**: if
$\mathcal{R}_{b, \sigma, g}(u)$ is continuous on $[0, T) \times \mathbb{R}$ and vanishes
$(\mathrm{Leb}_{[t_0, T)} \otimes P)$-a.e. along a $P$-a.s. continuous process on $[t_0, T)$ started
at $x_0$ for every $(t_0, x_0) \in [0, T) \times \mathbb{R}$, then
$\mathcal{R}_{b, \sigma, g}(u) = 0$ everywhere on $[0, T) \times \mathbb{R}$. -/
theorem bsdeSemilinearResidual_eq_zero_on_Ico_of_ae_eq_zero_along_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] [NeZero P]
    {b σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn (Function.uncurry (bsdeSemilinearResidual b σ g u)) (Ico 0 T ×ˢ univ))
    (hX : ∀ t₀ ∈ Ico 0 T, ∀ x₀ : ℝ, ∃ X : ℝ → Ω → ℝ,
      (∀ᵐ ω ∂P, ContinuousOn (fun s ↦ X s ω) (Ico t₀ T)) ∧ (∀ᵐ ω ∂P, X t₀ ω = x₀) ∧
      (∀ᵐ p ∂(volume.restrict (Ico t₀ T)).prod P,
        bsdeSemilinearResidual b σ g u p.1 (X p.1 p.2) = 0)) :
    ∀ ⦃t₀⦄, t₀ ∈ Ico 0 T → ∀ x₀, bsdeSemilinearResidual b σ g u t₀ x₀ = 0 := by
  intro t₀ ht₀ x₀
  obtain ⟨X, hX_cont, hX_start, hX_res⟩ := hX t₀ ht₀ x₀
  exact bsdeSemilinearResidual_eq_zero_of_ae_eq_zero_along_process P ht₀.2
    (hcont.mono (prod_mono_left (Ico_subset_Ico_left ht₀.1))) hX_cont hX_start hX_res

/-- Physical-measure Black–Scholes linear hedging BSDE driver
$g_{\mathrm{BS}}(t, s, y, z) = -r y - \frac{\mu - r}{\sigma_0} z$. -/
noncomputable def blackScholesHedgingDriver (μ σ₀ r : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ y z ↦ -r * y - ((μ - r) / σ₀) * z

/-- Definitional equality for `blackScholesHedgingDriver`. -/
lemma blackScholesHedgingDriver_def (μ σ₀ r : ℝ) :
    blackScholesHedgingDriver μ σ₀ r = fun _ _ y z ↦ -r * y - ((μ - r) / σ₀) * z := rfl

/-- Pointwise evaluation of `blackScholesHedgingDriver` at $(t, s, y, z)$. -/
@[simp, grind =] lemma blackScholesHedgingDriver_apply (μ σ₀ r t s y z : ℝ) :
    blackScholesHedgingDriver μ σ₀ r t s y z = -r * y - ((μ - r) / σ₀) * z := rfl

/-- Under risk-neutral spot drift $\mu = r$, `blackScholesHedgingDriver` reduces to $-r y$. -/
theorem blackScholesHedgingDriver_self_rate (r σ₀ t s y z : ℝ) :
    blackScholesHedgingDriver r σ₀ r t s y z = -r * y := by simp [blackScholesHedgingDriver_apply]

/-- Physical-drift cancellation identity for `blackScholesHedgingDriver` when $\sigma_0 \ne 0$. -/
theorem bsdeSemilinearResidual_blackScholesHedgingDriver {μ σ₀ r : ℝ} (hσ₀ : σ₀ ≠ 0)
    (V : ℝ → ℝ → ℝ) (t s : ℝ) : bsdeSemilinearResidual (fun _ x ↦ μ * x) (fun _ x ↦ σ₀ * x)
        (blackScholesHedgingDriver μ σ₀ r) V t s =
      deriv (fun u ↦ V u s) t + (1 / 2 : ℝ) * σ₀ ^ 2 * s ^ 2 * deriv (deriv (V t)) s +
        r * (s * deriv (V t) s - V t s) := by
  rw [bsdeSemilinearResidual_apply, itoGenerator_apply, blackScholesHedgingDriver_apply,
    bsdeVolGrad_apply]; field_simp; ring

/-- **Black–Scholes hedging BSDE–PDE equivalence** for $\sigma_0 \ne 0$. -/
theorem solvesBSDESemilinearAt_blackScholesHedgingDriver_iff {μ σ₀ r : ℝ} (hσ₀ : σ₀ ≠ 0)
    (V : ℝ → ℝ → ℝ) (t s : ℝ) : SolvesBSDESemilinearAt (fun _ x ↦ μ * x) (fun _ x ↦ σ₀ * x)
        (blackScholesHedgingDriver μ σ₀ r) V t s ↔
      deriv (fun u ↦ V u s) t + (1 / 2 : ℝ) * σ₀ ^ 2 * s ^ 2 * deriv (deriv (V t)) s +
        r * (s * deriv (V t) s - V t s) = 0 := by
  rw [solvesBSDESemilinearAt_iff, bsdeSemilinearResidual_blackScholesHedgingDriver hσ₀]

/-- Physical-drift invariance under `blackScholesHedgingDriver` for $\sigma_0 \ne 0$. -/
theorem solvesBSDESemilinearAt_blackScholesHedgingDriver_congr_drift {μ₁ μ₂ σ₀ r : ℝ}
    (hσ₀ : σ₀ ≠ 0) (V : ℝ → ℝ → ℝ) (t s : ℝ) :
    SolvesBSDESemilinearAt (fun _ x ↦ μ₁ * x) (fun _ x ↦ σ₀ * x)
        (blackScholesHedgingDriver μ₁ σ₀ r) V t s ↔
      SolvesBSDESemilinearAt (fun _ x ↦ μ₂ * x) (fun _ x ↦ σ₀ * x)
        (blackScholesHedgingDriver μ₂ σ₀ r) V t s := by
  rw [solvesBSDESemilinearAt_blackScholesHedgingDriver_iff hσ₀,
    solvesBSDESemilinearAt_blackScholesHedgingDriver_iff hσ₀]

/-- Bridge to `TauCeti.BlackScholes.itoDrift_eq_hedgeDrift_iff_pde` for $\sigma_0 \ne 0$ and
$\beta \ne 0$. -/
theorem solvesBSDESemilinearAt_blackScholesHedgingDriver_iff_hedgeDrift {μ σ₀ r β : ℝ}
    (hσ₀ : σ₀ ≠ 0) (hβ : β ≠ 0) (V : ℝ → ℝ → ℝ) (t s : ℝ) :
    SolvesBSDESemilinearAt (fun _ x ↦ μ * x) (fun _ x ↦ σ₀ * x)
        (blackScholesHedgingDriver μ σ₀ r) V t s ↔
      spaceTimeItoGenerator (fun _ x ↦ μ * x) (fun _ x ↦ σ₀ * x) V t s =
        μ * s * deriv (V t) s + r * β * TauCeti.BlackScholes.hedgeBondHolding (V t) s β := by
  rw [solvesBSDESemilinearAt_blackScholesHedgingDriver_iff hσ₀, spaceTimeItoGenerator_apply,
    itoGenerator_apply]
  have h := (TauCeti.BlackScholes.itoDrift_eq_hedgeDrift_iff_pde
    (fun x u ↦ V u x) μ σ₀ r s t hβ).symm
  rw [TauCeti.BlackScholes.residual_def] at h
  convert h using 2 <;> ring

/-- For every physical drift $\mu \in \mathbb{R}$, $s > 0$, $K > 0$, $\sigma_0 \ne 0$, and $t < T$,
`TauCeti.BlackScholes.callPrice` solves the physical-measure hedging BSDE PDE at $(t, s)$. -/
theorem solvesBSDESemilinearAt_callPrice (μ r : ℝ) {s σ₀ K T t : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hσ₀ : σ₀ ≠ 0) (ht : t < T) :
    SolvesBSDESemilinearAt (fun _ x ↦ μ * x) (fun _ x ↦ σ₀ * x) (blackScholesHedgingDriver μ σ₀ r)
      (fun u x ↦ TauCeti.BlackScholes.callPrice x r σ₀ K (T - u)) t s := by
  rw [solvesBSDESemilinearAt_blackScholesHedgingDriver_iff hσ₀]
  have h := TauCeti.BlackScholes.callPrice_pde (r := r) (σ := σ₀) hs hK ht.ne
  rw [TauCeti.BlackScholes.residual_def] at h
  linarith

/-- For every physical drift $\mu \in \mathbb{R}$, $s > 0$, $K > 0$, $\sigma_0 \ne 0$, and $t < T$,
`TauCeti.BlackScholes.putPrice` solves the physical-measure hedging BSDE PDE at $(t, s)$. -/
theorem solvesBSDESemilinearAt_putPrice (μ r : ℝ) {s σ₀ K T t : ℝ}
    (hs : 0 < s) (hK : 0 < K) (hσ₀ : σ₀ ≠ 0) (ht : t < T) :
    SolvesBSDESemilinearAt (fun _ x ↦ μ * x) (fun _ x ↦ σ₀ * x) (blackScholesHedgingDriver μ σ₀ r)
      (fun u x ↦ TauCeti.BlackScholes.putPrice x r σ₀ K (T - u)) t s := by
  rw [solvesBSDESemilinearAt_blackScholesHedgingDriver_iff hσ₀]
  have h := TauCeti.BlackScholes.putPrice_pde (r := r) (σ := σ₀) hs hK ht.ne
  rw [TauCeti.BlackScholes.residual_def] at h
  linarith

end ConverseTrajectoryAndBlackScholes

end ProbabilityTheory
