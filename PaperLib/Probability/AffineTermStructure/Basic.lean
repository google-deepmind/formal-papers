module

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Probability.AffineTermStructure.Mechanisms
public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Mathlib.Probability.Process.LocalProperty

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Order.WithTop
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Nonnegative Càdlàg Markov Families, Discounted Bonds, and Conservative CBI Realizations

Building on `PaperLib.Probability.AffineTermStructure.Mechanisms`, this module formalizes
the probabilistic and Markov-family foundations:

1. **Nonnegative càdlàg Markov families, discounted bonds, and conservative CBI families**:
   `IsNonnegCadlagMarkovFamily`, `discountedBondProcess`, `GeneratesAffineBondMarket`,
   `IsConservativeCBIFamily`, adaptedness of discounted bond processes
   (`stronglyAdapted_discountedBondProcess`), and exponential bond martingality from Riccati
   exponents (`IsConservativeCBIFamily.martingale_discountedBondProcess_of_condExp`).
2. **Deterministic affine realizations and hypothesis-sharpness counterexamples**:
   `expIntFactor`, `detAffineTraj`, `detAffineRate`, positive base-case realizations
   (`isConservativeCBIFamily_deterministic`, `generatesAffineBondMarket_deterministic`),
   sharpness of immigration drift nonnegativity (`detAffineTraj_zero_neg_of_neg`), and sharpness of
   drift affinity via the smooth nonnegative Markov family solving $R' = -R^2$
   (`quadDetRate`, `isNonnegCadlagMarkovFamily_quadDetRate`,
   `not_generatesAffineBondMarket_quadDetRate`).

## Main declarations

* `ProbabilityTheory.IsNonnegCadlagMarkovFamily`,
  `ProbabilityTheory.discountedBondProcess`,
  `ProbabilityTheory.discountedBondProcess_at_maturity`,
  `ProbabilityTheory.GeneratesAffineBondMarket`,
  `ProbabilityTheory.IsConservativeCBIFamily`,
  `ProbabilityTheory.stronglyAdapted_discountedBondProcess`,
  `ProbabilityTheory.IsConservativeCBIFamily.martingale_discountedBondProcess_of_condExp`.
* `ProbabilityTheory.expIntFactor`, `ProbabilityTheory.detAffineTraj`,
  `ProbabilityTheory.detAffineRate`,
  `ProbabilityTheory.isConservativeCBIFamily_deterministic`,
  `ProbabilityTheory.generatesAffineBondMarket_deterministic`,
  `ProbabilityTheory.detAffineTraj_zero_neg_of_neg`,
  `ProbabilityTheory.quadDetRate`,
  `ProbabilityTheory.isNonnegCadlagMarkovFamily_quadDetRate`,
  `ProbabilityTheory.not_generatesAffineBondMarket_quadDetRate`.

## References

* Michał Barski, Rafał Łochowski, *Affine term structure models driven by independent Lévy
  processes*, arXiv:2402.07503 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Nonnegative càdlàg Markov families, discounted bonds, and conservative CBI families -/

section MarkovAndBondFamilies

/-- A filtered family $((\mathcal{F}_t)_{t \ge 0}, (P_x)_{x \in \mathbb{R}}, (R_t)_{t \ge 0})$ is a
**nonnegative càdlàg Markov family** if each $P_x$ ($x \ge 0$) is a probability measure, $R$ is
strongly adapted with càdlàg paths, $P_x$-almost surely $R_0 = x$ and $R_t \ge 0$ for all $t \ge 0$,
and the transition expectations of bounded continuous observables are measurable on $\mathbb{R}_+$
and satisfy the time-homogeneous Markov property. -/
structure IsNonnegCadlagMarkovFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Each $P_x$ ($x \ge 0$) is a probability measure. -/
  isProbabilityMeasure : ∀ ⦃x : ℝ⦄, 0 ≤ x → IsProbabilityMeasure (P x)
  /-- Strong adaptedness of $R$ to $\mathcal{F}$. -/
  stronglyAdapted : StronglyAdapted ℱ R
  /-- Sample-path càdlàg regularity of $R$. -/
  isCadlag : ∀ ω : Ω, IsCadlag (fun t : ℝ≥0 ↦ R t ω)
  /-- Initial state condition $R_0 = x$ $P_x$-almost surely for $x \ge 0$. -/
  ae_init : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ᵐ ω ∂(P x), R 0 ω = x
  /-- Pathwise nonnegativity $R_t \ge 0$ for all $t \ge 0$, $P_x$-almost surely for $x \ge 0$. -/
  ae_nonneg : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ᵐ ω ∂(P x), ∀ t : ℝ≥0, 0 ≤ R t ω
  /-- Borel measurability of $x \mapsto \int g(R_t)\,P_x(\mathrm{d}\omega)$ on $\mathbb{R}_+$. -/
  measurable_semigroup : ∀ (t : ℝ≥0) (g : ℝ →ᵇ ℝ),
    Measurable (fun x : ℝ≥0 ↦ ∫ ω, g (R t ω) ∂(P (x : ℝ)))
  /-- Time-homogeneous Markov property for bounded continuous observables. -/
  markov_condExp : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ (s t : ℝ≥0) (g : ℝ →ᵇ ℝ),
    (P x)[fun ω ↦ g (R (s + t) ω) | ℱ s] =ᵐ[P x]
      fun ω ↦ ∫ ω', g (R t ω') ∂(P (R s ω))

/-- Discounted affine zero-coupon bond process $\hat{P}^{A, B}(t, T)$ on $\mathbb{R}_{\ge 0}$,
clamped at maturity $T$ for $t > T$. -/
def discountedBondProcess {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ)
    (T t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ T then
    Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) -
      A ((T : ℝ) - (t : ℝ)) - B ((T : ℝ) - (t : ℝ)) * R t ω)
  else
    Real.exp (-(∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω) - A 0 - B 0 * R T ω)

lemma discountedBondProcess_def {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ)
    (T t : ℝ≥0) (ω : Ω) :
    discountedBondProcess R A B T t ω =
      if t ≤ T then
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) -
          A ((T : ℝ) - (t : ℝ)) - B ((T : ℝ) - (t : ℝ)) * R t ω)
      else
        Real.exp (-(∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω) - A 0 - B 0 * R T ω) := rfl

@[simp, grind =]
lemma discountedBondProcess_of_le {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ)
    {T t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    discountedBondProcess R A B T t ω =
      Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) -
        A ((T : ℝ) - (t : ℝ)) - B ((T : ℝ) - (t : ℝ)) * R t ω) := by
  simp [discountedBondProcess, ht]

@[simp, grind =]
lemma discountedBondProcess_of_gt {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ)
    {T t : ℝ≥0} (ht : T < t) (ω : Ω) :
    discountedBondProcess R A B T t ω =
      Real.exp (-(∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω) - A 0 - B 0 * R T ω) := by
  simp [discountedBondProcess, not_le.mpr ht]

lemma discountedBondProcess_eq_of_ge {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ)
    {T t : ℝ≥0} (ht : T ≤ t) (ω : Ω) :
    discountedBondProcess R A B T t ω = discountedBondProcess R A B T T ω := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · rfl
  · simp [discountedBondProcess, not_le.mpr hgt]

@[grind =]
lemma discountedBondProcess_zero {Ω : Type*} (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ)
    (T : ℝ≥0) (ω : Ω) :
    discountedBondProcess R A B T 0 ω = Real.exp (-A (T : ℝ) - B (T : ℝ) * R 0 ω) := by
  simp [discountedBondProcess]

/-- When $A(0) = 0$ and $B(0) = 0$, the discounted bond process at maturity $t = T$ equals the
reciprocal of the unit money-market account $\beta_T = \exp(\int_0^T R_s\,\mathrm{d}s)$. -/
theorem discountedBondProcess_at_maturity {Ω : Type*} (R : ℝ≥0 → Ω → ℝ)
    {A B : ℝ → ℝ} (hA0 : A 0 = 0) (hB0 : B 0 = 0) (T : ℝ≥0) (ω : Ω) :
    discountedBondProcess R A B T T ω =
      (Real.exp (∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω))⁻¹ := by
  simp [discountedBondProcess, hA0, hB0, Real.exp_neg]

/-- A nonnegative càdlàg Markov family **generates an affine bond market** if there exist $C^1$
functions $A, B : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with $A(0) = 0$ and $B(0) = 0$ such
that for every initial rate $x \ge 0$ and maturity $T \ge 0$, `discountedBondProcess R A B T` is a
local martingale under $P_x$. -/
def GeneratesAffineBondMarket {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) : Prop :=
  IsNonnegCadlagMarkovFamily ℱ P R ∧
    ∃ A B : ℝ → ℝ, ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
      A 0 = 0 ∧ B 0 = 0 ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Locally (fun M ↦ Martingale M ℱ (P x)) ℱ (discountedBondProcess R A B T) (P x)

@[simp, grind =]
lemma generatesAffineBondMarket_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} :
    GeneratesAffineBondMarket ℱ P R ↔
      IsNonnegCadlagMarkovFamily ℱ P R ∧
        ∃ A B : ℝ → ℝ, ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
          A 0 = 0 ∧ B 0 = 0 ∧
          ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
            Locally (fun M ↦ Martingale M ℱ (P x)) ℱ (discountedBondProcess R A B T) (P x) :=
  Iff.rfl

/-- A filtered family $((\mathcal{F}_t), P, R)$ is a **conservative CBI family** with admissible
parameters `params : CBIParams` if it is a nonnegative càdlàg Markov family, solves the
Stroock–Varadhan martingale problem for `(cbiGenerator params, atsTestDomain)` under each $P_x$
($x \ge 0$), and satisfies the exponential-affine Laplace-pricing semigroup identity along all
nonnegative global forward Riccati solutions. -/
structure IsConservativeCBIFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (params : CBIParams) (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (R : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Underlying nonnegative càdlàg Markov family structure. -/
  markov : IsNonnegCadlagMarkovFamily ℱ P R
  /-- Stroock–Varadhan martingale-problem realization on `atsTestDomain` for every $x \ge 0$. -/
  martingaleProblem : ∀ ⦃x : ℝ⦄, 0 ≤ x →
    IsMartingaleProblemSolution (cbiGenerator params) atsTestDomain ℱ R (P x)
  /-- Exponential-affine Laplace-pricing semigroup formula along nonnegative global Riccati ODE
  solutions on $[0, \infty)$. -/
  laplacePricing : ∀ ⦃κ : ℝ⦄, 0 ≤ κ → ∀ ⦃lam : ℝ⦄, 0 ≤ lam → ∀ σ : ℝ → ℝ,
    ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + params.branchingMechanism y) lam σ →
    (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ σ t) →
    ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ t : ℝ≥0,
      ∫ ω, Real.exp (-(κ * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ∂(P x) =
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ s)) - σ (t : ℝ) * x)

/-- Strong adaptedness of `discountedBondProcess R A B T` for any strongly adapted càdlàg process
$R$. -/
theorem stronglyAdapted_discountedBondProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {R : ℝ≥0 → Ω → ℝ}
    (hadp : StronglyAdapted ℱ R) (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ R t ω))
    (A B : ℝ → ℝ) (T : ℝ≥0) :
    StronglyAdapted ℱ (discountedBondProcess R A B T) := by
  have hprog := hadp.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hcad ω).isRightContinuous
  have hint := hprog.stronglyAdapted_timeIntegral
  intro t
  by_cases ht : t ≤ T
  · rw [show discountedBondProcess R A B T t = fun ω ↦
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) -
          A ((T : ℝ) - (t : ℝ)) - B ((T : ℝ) - (t : ℝ)) * R t ω) from
      funext (discountedBondProcess_of_le R A B ht)]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((((hint t).neg.sub stronglyMeasurable_const)).sub ((hadp t).const_mul _))
  · have hgt : T < t := not_le.mp ht
    rw [show discountedBondProcess R A B T t = fun ω ↦
        Real.exp (-(∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω) - A 0 - B 0 * R T ω) from
      funext (discountedBondProcess_of_gt R A B hgt)]
    exact Real.continuous_exp.comp_stronglyMeasurable
      (((((hint T).mono (ℱ.mono hgt.le)).neg.sub stronglyMeasurable_const)).sub
        (((hadp T).mono (ℱ.mono hgt.le)).const_mul _))

/-- If $B$ is a $C^1$ nonnegative global forward Riccati solution of $B' = 1 + \mathcal{R}_P(B)$
with $B(0) = 0$ and $A(v) = \int_0^v \mathcal{F}_P(B(u))\,\mathrm{d}u$, and the conditional
discount-Laplace Markov shift holds, then `discountedBondProcess R A B T` is a bounded true
martingale (hence a local martingale) under each $P_x$ ($x \ge 0$). -/
theorem IsConservativeCBIFamily.martingale_discountedBondProcess_of_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : IsConservativeCBIFamily params ℱ P R)
    {B : ℝ → ℝ} (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hB_ode : ODE.IsGlobalODESolutionIci (fun _ y ↦ 1 + params.branchingMechanism y) 0 B)
    (hB_nn : ∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ B v)
    (hshift : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ (s τ : ℝ≥0), s ≤ τ → ∀ ⦃lam : ℝ⦄, 0 ≤ lam →
      (P x)[fun ω ↦ Real.exp (-(∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) - lam * R τ ω) | ℱ s]
        =ᵐ[P x]
      fun ω ↦ ∫ ω', Real.exp (-(∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)), R r.toNNReal ω') -
        lam * R (τ - s) ω') ∂(P (R s ω))) :
    let A : ℝ → ℝ := fun v ↦ ∫ u in (0 : ℝ)..v, params.immigrationMechanism (B u)
    ContDiffOn ℝ 1 A (Ici 0) ∧ A 0 = 0 ∧ B 0 = 0 ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (discountedBondProcess R A B T) ℱ (P x)) ∧
      GeneratesAffineBondMarket ℱ P R := by
  intro A
  have hB0 : B 0 = 0 := hB_ode.apply_zero
  have hA0 : A 0 = 0 := by simp [A]
  have hFB_cont : ContinuousOn (fun u ↦ params.immigrationMechanism (B u)) (Ici 0) :=
    params.continuousOn_immigrationMechanism.comp hB_ode.continuousOn fun _ hu ↦ hB_nn hu
  have hA_nn : ∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ A v := fun v hv ↦
    intervalIntegral.integral_nonneg hv fun u hu ↦
      params.immigrationMechanism_nonneg (hB_nn hu.1)
  have hA_c1 : ContDiffOn ℝ 1 A (Ici 0) := by
    let g : ℝ → ℝ := fun u ↦ params.immigrationMechanism (B (max u 0))
    have hg_cont : Continuous g :=
      hFB_cont.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
    let G : ℝ → ℝ := fun v ↦ ∫ u in (0 : ℝ)..v, g u
    have hG_deriv : ∀ v, HasDerivAt G (g v) v := fun v ↦
      (hg_cont.integral_hasStrictDerivAt 0 v).hasDerivAt
    have hG_c1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
      ⟨fun v ↦ (hG_deriv v).differentiableAt,
        by rwa [show deriv G = g from funext fun v ↦ (hG_deriv v).deriv]⟩
    refine hG_c1.contDiffOn.congr fun v hv ↦ ?_
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hv] at hu
    simp [g, max_eq_left hu.1]
  have hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R A B T) ℱ (P x) := by
    intro x hx T
    let : IsProbabilityMeasure (P x) := hCBI.markov.isProbabilityMeasure hx
    set M := discountedBondProcess R A B T with hM_def
    have hadp_M : StronglyAdapted ℱ M :=
      stronglyAdapted_discountedBondProcess hCBI.markov.stronglyAdapted hCBI.markov.isCadlag A B T
    have hprog_R := hCBI.markov.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hCBI.markov.isCadlag ω).isRightContinuous
    have hadp_I := hprog_R.stronglyAdapted_timeIntegral
    have hM_bdd : ∀ u : ℝ≥0, ∀ᵐ ω ∂(P x), ‖M u ω‖ ≤ 1 := fun u ↦ by
      filter_upwards [hCBI.markov.ae_nonneg hx] with ω hω
      by_cases hu : u ≤ T
      · have hsub : 0 ≤ (T : ℝ) - (u : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu)
        have hI : 0 ≤ ∫ s in (0 : ℝ)..(u : ℝ), R s.toNNReal ω :=
          intervalIntegral.integral_nonneg u.coe_nonneg fun s _ ↦ hω s.toNNReal
        have h1 := hA_nn hsub
        have h2 := mul_nonneg (hB_nn hsub) (hω u)
        simp only [hM_def, discountedBondProcess_of_le R A B hu,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by linarith)
      · have hgt : T < u := not_le.mp hu
        have hI : 0 ≤ ∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω :=
          intervalIntegral.integral_nonneg T.coe_nonneg fun s _ ↦ hω s.toNNReal
        simp only [hM_def, discountedBondProcess_of_gt R A B hgt, hA0, hB0, zero_mul, sub_zero,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by linarith)
    have hint_M : ∀ u : ℝ≥0, Integrable (M u) (P x) := fun u ↦
      Integrable.of_bound ((hadp_M u).mono (ℱ.le u)).aestronglyMeasurable 1 (hM_bdd u)
    refine ⟨hadp_M, fun {s t} hst ↦ ?_⟩
    by_cases hsT : T ≤ s
    · have heq : M t = M s := funext fun ω ↦
        (discountedBondProcess_eq_of_ge R A B (hsT.trans hst) ω).trans
          (discountedBondProcess_eq_of_ge R A B hsT ω).symm
      rw [heq]
      exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) (hadp_M s) (hint_M s))
    · have hs_lt : s < T := not_le.mp hsT
      let τ : ℝ≥0 := min t T
      have hsτ : s ≤ τ := le_min hst hs_lt.le
      have hτT : τ ≤ T := min_le_right t T
      have hMt : M t = M τ := funext fun ω ↦ by
        rcases le_or_gt t T with htT | htT
        · simp [τ, min_eq_left htT]
        · simp only [τ, min_eq_right htT.le, hM_def]
          exact discountedBondProcess_eq_of_ge R A B htT.le ω
      rw [hMt]
      let Z : Ω → ℝ := fun ω ↦
        Real.exp (-(∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω) - A ((T : ℝ) - (τ : ℝ)))
      let Y : Ω → ℝ := fun ω ↦
        Real.exp (-(∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) -
          B ((T : ℝ) - (τ : ℝ)) * R τ ω)
      have hZY : M τ = Z * Y := funext fun ω ↦ by
        let xPath : SkorokhodSpace ℝ := ⟨fun u ↦ R u ω, hCBI.markov.isCadlag ω⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (SkorokhodSpace.intervalIntegrable xPath 0 (s : ℝ))
          (SkorokhodSpace.intervalIntegrable xPath (s : ℝ) (τ : ℝ))
        dsimp only [Z, Y, Pi.mul_apply]
        rw [hM_def, discountedBondProcess_of_le R A B hτT, ← Real.exp_add]
        congr 1; dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj; linarith
      have hZ_sm : StronglyMeasurable[ℱ s] Z :=
        Real.continuous_exp.comp_stronglyMeasurable ((hadp_I s).neg.sub stronglyMeasurable_const)
      have hY_sm : StronglyMeasurable[ℱ τ] Y := by
        have hdiff : ∀ ω, (∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) =
            (∫ r in (0 : ℝ)..(τ : ℝ), R r.toNNReal ω) -
              ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω := fun ω ↦ by
          let xPath : SkorokhodSpace ℝ := ⟨fun u ↦ R u ω, hCBI.markov.isCadlag ω⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (SkorokhodSpace.intervalIntegrable xPath 0 (s : ℝ))
            (SkorokhodSpace.intervalIntegrable xPath (s : ℝ) (τ : ℝ))
          dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj; linarith
        simp_rw [Y, hdiff]
        exact Real.continuous_exp.comp_stronglyMeasurable
          ((((hadp_I τ).sub ((hadp_I s).mono (ℱ.mono hsτ))).neg).sub
            ((hCBI.markov.stronglyAdapted τ).const_mul _))
      have hTτ_nn : 0 ≤ (T : ℝ) - (τ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτT)
      have hY_int : Integrable Y (P x) := by
        refine Integrable.of_bound (hY_sm.mono (ℱ.le τ)).aestronglyMeasurable 1 ?_
        filter_upwards [hCBI.markov.ae_nonneg hx] with ω hω
        have hI : 0 ≤ ∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω :=
          intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hsτ) fun r _ ↦ hω r.toNNReal
        have h2 := mul_nonneg (hB_nn hTτ_nn) (hω τ)
        dsimp only [Y]
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hpull : (P x)[M τ | ℱ s] =ᵐ[P x] Z * (P x)[Y | ℱ s] := by
        rw [hZY]
        exact condExp_mul_of_stronglyMeasurable_left hZ_sm (hZY ▸ hint_M τ) hY_int
      let u₀ : ℝ := (T : ℝ) - (τ : ℝ)
      let σ : ℝ → ℝ := fun r ↦ B (r + u₀)
      have hσ_ode : ODE.IsGlobalODESolutionIci
          (fun _ y ↦ 1 + params.branchingMechanism y) (B u₀) σ := by
        refine ⟨hB_ode.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          (fun r (hr : 0 ≤ r) ↦ show 0 ≤ r + u₀ by linarith), by simp [σ],
          fun r (hr : 0 ≤ r) ↦ ?_⟩
        have hadd : HasDerivWithinAt (fun z : ℝ ↦ z + u₀) 1 (Ici 0) r :=
          ((hasDerivAt_id' r).add_const u₀).hasDerivWithinAt
        have hB_at : HasDerivWithinAt B (1 + params.branchingMechanism (B (r + u₀)))
            (Ici 0) (r + u₀) := hB_ode.hasDerivWithinAt (show 0 ≤ r + u₀ by linarith)
        have hcomp := hB_at.comp r hadd (fun z (hz : 0 ≤ z) ↦ show 0 ≤ z + u₀ by linarith)
        exact (hcomp.congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
      have hσ_nn : ∀ ⦃r : ℝ⦄, 0 ≤ r → 0 ≤ σ r := fun r hr ↦ hB_nn (by linarith)
      filter_upwards [hpull, hshift hx s τ hsτ (hB_nn hTτ_nn), hCBI.markov.ae_nonneg hx] with
        ω hp hsh hω
      rw [hp, Pi.mul_apply, hsh]
      have hlap := hCBI.laplacePricing zero_le_one (hB_nn hTτ_nn) σ hσ_ode hσ_nn (hω s) (τ - s)
      have hcoe_sub : ((τ - s : ℝ≥0) : ℝ) = (τ : ℝ) - (s : ℝ) := NNReal.coe_sub hsτ
      simp only [one_mul, hcoe_sub] at hlap
      rw [hlap]
      have hσ_end : σ ((τ : ℝ) - (s : ℝ)) = B ((T : ℝ) - (s : ℝ)) := by
        dsimp only [σ, u₀]; congr 1; ring
      have hint_shift : ∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)), params.immigrationMechanism (σ r) =
          A ((T : ℝ) - (s : ℝ)) - A ((T : ℝ) - (τ : ℝ)) := by
        dsimp only [σ]
        rw [intervalIntegral.integral_comp_add_right fun z ↦ params.immigrationMechanism (B z)]
        have htop : (τ : ℝ) - (s : ℝ) + u₀ = (T : ℝ) - (s : ℝ) := by dsimp only [u₀]; ring
        rw [zero_add, htop]
        have hi1 : IntervalIntegrable (fun z ↦ params.immigrationMechanism (B z)) volume 0 u₀ :=
          (hFB_cont.mono (by rw [uIcc_of_le hTτ_nn]; exact Icc_subset_Ici_self)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun z ↦ params.immigrationMechanism (B z))
            volume u₀ ((T : ℝ) - (s : ℝ)) :=
          (hFB_cont.mono (by
            rw [uIcc_of_le (show u₀ ≤ (T : ℝ) - (s : ℝ) by
              dsimp only [u₀]; linarith [NNReal.coe_le_coe.mpr hsτ])]
            exact fun z hz ↦ le_trans hTτ_nn hz.1)).intervalIntegrable
        have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        dsimp only [A, u₀] at hadj ⊢; linarith
      dsimp only [Z]
      rw [hM_def, hσ_end, hint_shift, discountedBondProcess_of_le R A B hs_lt.le, ← Real.exp_add]
      congr 1; ring
  exact ⟨hA_c1, hA0, hB0, hmart, hCBI.markov, A, B, hA_c1, hB_c1, hA0, hB0,
    fun x hx T ↦ Locally.of_prop (hmart hx T)⟩

end MarkovAndBondFamilies

/-! ### Deterministic affine realizations and sharpness counterexamples -/

section DeterministicAndCounterexamples

/-- Exponential-integral factor $E_a(t) = \int_0^t e^{a u}\,\mathrm{d}u$ (equal to $t$ when $a = 0$
and $(e^{a t} - 1)/a$ when $a \ne 0$). -/
def expIntFactor (a t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, Real.exp (a * u)

lemma expIntFactor_def (a t : ℝ) : expIntFactor a t = ∫ u in (0 : ℝ)..t, Real.exp (a * u) := rfl

@[simp, grind =]
lemma expIntFactor_zero_right (a : ℝ) : expIntFactor a 0 = 0 := by simp [expIntFactor]

@[simp, grind =]
lemma expIntFactor_zero_left (t : ℝ) : expIntFactor 0 t = t := by simp [expIntFactor]

lemma hasDerivAt_expIntFactor (a t : ℝ) :
    HasDerivAt (expIntFactor a) (Real.exp (a * t)) t :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).integral_hasStrictDerivAt
    0 t).hasDerivAt

lemma continuous_expIntFactor (a : ℝ) : Continuous (expIntFactor a) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_expIntFactor a t).differentiableAt

lemma contDiff_one_expIntFactor (a : ℝ) : ContDiff ℝ 1 (expIntFactor a) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_expIntFactor a t).differentiableAt, by
    rw [show deriv (expIntFactor a) = fun t ↦ Real.exp (a * t) from
      funext fun t ↦ (hasDerivAt_expIntFactor a t).deriv]
    fun_prop⟩

lemma mul_expIntFactor (a t : ℝ) : a * expIntFactor a t = Real.exp (a * t) - 1 := by
  rw [expIntFactor_def, ← intervalIntegral.integral_const_mul]
  have hd : ∀ u ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun z : ℝ ↦ Real.exp (a * z)) (a * Real.exp (a * u)) u := fun u _ ↦
    (((hasDerivAt_id' u).const_mul a).exp).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ ↦ a * Real.exp (a * u)) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z : ℝ ↦ Real.exp (a * z)) hd hint,
    mul_zero, Real.exp_zero]

lemma expIntFactor_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ expIntFactor a t :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le

lemma expIntFactor_pos (a : ℝ) {t : ℝ} (ht : 0 < t) : 0 < expIntFactor a t :=
  intervalIntegral.integral_pos ht
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, left_mem_Icc.mpr ht.le, Real.exp_pos _⟩

lemma expIntFactor_add (a s t : ℝ) :
    expIntFactor a (s + t) = expIntFactor a s + Real.exp (a * s) * expIntFactor a t := by
  have hc : Continuous (fun u : ℝ ↦ Real.exp (a * u)) := by fun_prop
  rw [expIntFactor_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (s + t))]
  congr 1
  have hsh : ∫ x in (0 : ℝ)..t, Real.exp (a * (x + s)) =
      ∫ x in (0 : ℝ) + s..t + s, Real.exp (a * x) :=
    intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ Real.exp (a * u)) s
  rw [zero_add, add_comm t s] at hsh
  rw [← hsh, expIntFactor_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Deterministic affine trajectory $r_{a, b}(t, x) = e^{a t} x + b\,E_a(t)$ solving
$\partial_t r_{a, b} = a r_{a, b} + b$ with $r_{a, b}(0, x) = x$. -/
def detAffineTraj (a b t x : ℝ) : ℝ := Real.exp (a * t) * x + b * expIntFactor a t

lemma detAffineTraj_def (a b t x : ℝ) :
    detAffineTraj a b t x = Real.exp (a * t) * x + b * expIntFactor a t := rfl

@[simp, grind =]
lemma detAffineTraj_zero (a b x : ℝ) : detAffineTraj a b 0 x = x := by simp [detAffineTraj]

lemma detAffineTraj_add (a b s t x : ℝ) :
    detAffineTraj a b (s + t) x = detAffineTraj a b t (detAffineTraj a b s x) := by
  rw [add_comm s t, detAffineTraj_def, expIntFactor_add a t s, detAffineTraj_def, detAffineTraj_def,
    mul_add, Real.exp_add]
  ring

lemma hasDerivAt_detAffineTraj (a b t x : ℝ) :
    HasDerivAt (fun s ↦ detAffineTraj a b s x) (a * detAffineTraj a b t x + b) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) * x) (a * Real.exp (a * t) * x) t :=
    ((((hasDerivAt_id' t).const_mul a).exp).mul_const x).congr_deriv (by ring)
  have h2 := (hasDerivAt_expIntFactor a t).const_mul b
  refine (h1.add h2).congr_deriv ?_
  rw [detAffineTraj_def]
  linear_combination -b * mul_expIntFactor a t

/-- Deterministic affine short-rate process $R_t^{(a, b)}(\omega) = r_{a, b}(t, \omega)$ on
$\Omega = \mathbb{R}$. -/
def detAffineRate (a b : ℝ) (t : ℝ≥0) (ω : ℝ) : ℝ := detAffineTraj a b (t : ℝ) ω

@[simp, grind =]
lemma detAffineRate_apply (a b : ℝ) (t : ℝ≥0) (ω : ℝ) :
    detAffineRate a b t ω = detAffineTraj a b (t : ℝ) ω := rfl

/-- Sharpness of $\tilde{b} \ge 0$: whenever $b < 0$ and $t > 0$, the deterministic trajectory
started at $x = 0$ satisfies $r_{a, b}(t, 0) < 0$. -/
theorem detAffineTraj_zero_neg_of_neg (a : ℝ) {b : ℝ} (hb : b < 0) {t : ℝ} (ht : 0 < t) :
    detAffineTraj a b t 0 < 0 := by
  rw [detAffineTraj_def, mul_zero, zero_add]
  exact mul_neg_of_neg_of_pos hb (expIntFactor_pos a ht)

private abbrev topFiltrationReal : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) := ⊤

private lemma of_ae_dirac {x : ℝ} {p : ℝ → Prop} (h : ∀ᵐ ω ∂Measure.dirac x, p ω) : p x := by
  by_contra hx
  have h0 : Measure.dirac x {ω | ¬ p ω} = 0 := h
  have h1 : (1 : ℝ≥0∞) ≤ Measure.dirac x {ω | ¬ p ω} := by
    rw [← Measure.dirac_apply_of_mem (mem_singleton x)]
    exact measure_mono (singleton_subset_iff.mpr hx)
  rw [h0] at h1
  exact not_le_of_gt zero_lt_one h1

private lemma isNonnegCadlagMarkovFamily_of_autonomousFlow {R : ℝ≥0 → ℝ → ℝ}
    (hcont_t : ∀ ω : ℝ, Continuous (fun t : ℝ≥0 ↦ R t ω))
    (hmeas_x : ∀ t : ℝ≥0, Measurable (R t))
    (hinit : ∀ ⦃x : ℝ⦄, 0 ≤ x → R 0 x = x)
    (hnn : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ t : ℝ≥0, 0 ≤ R t x)
    (hflow : ∀ (s t : ℝ≥0) (ω : ℝ), R (s + t) ω = R t (R s ω)) :
    IsNonnegCadlagMarkovFamily topFiltrationReal Measure.dirac R where
  isProbabilityMeasure _ _ := Measure.dirac.isProbabilityMeasure
  stronglyAdapted t := (hmeas_x t).stronglyMeasurable
  isCadlag ω := (hcont_t ω).isCadlag
  ae_init x hx :=
    (ae_dirac_iff (measurableSet_eq_fun (hmeas_x 0) measurable_const)).mpr (hinit hx)
  ae_nonneg x hx :=
    Filter.mem_of_superset ((ae_dirac_iff measurableSet_Ici).mpr hx) fun _ hω t ↦ hnn hω t
  measurable_semigroup t g := by
    have heq : (fun x : ℝ≥0 ↦ ∫ ω, g (R t ω) ∂Measure.dirac (x : ℝ)) =
        fun x : ℝ≥0 ↦ g (R t (x : ℝ)) := funext fun x ↦
      integral_dirac (fun ω ↦ g (R t ω)) (x : ℝ)
    rw [heq]
    exact g.continuous.measurable.comp ((hmeas_x t).comp NNReal.continuous_coe.measurable)
  markov_condExp x _ s t g := by
    let : IsProbabilityMeasure (Measure.dirac x) := Measure.dirac.isProbabilityMeasure
    have hfin_trim : IsFiniteMeasure ((Measure.dirac x).trim (topFiltrationReal.le s)) :=
      inferInstance
    let : SigmaFinite ((Measure.dirac x).trim (topFiltrationReal.le s)) := hfin_trim.toSigmaFinite
    have hsm : StronglyMeasurable[topFiltrationReal s] (fun ω : ℝ ↦ g (R (s + t) ω)) :=
      (g.continuous.measurable.comp (hmeas_x (s + t))).stronglyMeasurable
    have hint : Integrable (fun ω : ℝ ↦ g (R (s + t) ω)) (Measure.dirac x) :=
      Integrable.of_bound hsm.aestronglyMeasurable ‖g‖
        (ae_of_all _ fun ω ↦ g.norm_coe_le_norm (R (s + t) ω))
    refine (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (topFiltrationReal.le s) hsm
      hint)).trans (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [integral_dirac (fun ω' ↦ g (R t ω')) (R s ω), hflow s t ω]

/-- Positive base-case witness: for every $a \in \mathbb{R}$ and $b \ge 0$, the deterministic
affine family `detAffineRate a b` under `Measure.dirac` is a conservative CBI family with
parameters `CBIParams.deterministic a b hb`. -/
theorem isConservativeCBIFamily_deterministic (a b : ℝ) (hb : 0 ≤ b) :
    IsConservativeCBIFamily (CBIParams.deterministic a b hb)
      (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      Measure.dirac (detAffineRate a b) where
  markov := isNonnegCadlagMarkovFamily_of_autonomousFlow
    (fun ω ↦ by
      simp only [detAffineRate_apply, detAffineTraj_def]
      exact ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        continuous_const).add
        (continuous_const.mul ((continuous_expIntFactor a).comp NNReal.continuous_coe)))
    (fun t ↦ by
      have hlin : Measurable
          (fun ω : ℝ ↦ Real.exp (a * (t : ℝ)) * ω + b * expIntFactor a (t : ℝ)) :=
        (measurable_const.mul measurable_id).add measurable_const
      exact hlin)
    (fun x _ ↦ by simp [detAffineRate_apply])
    (fun x hx t ↦ by
      simp only [detAffineRate_apply, detAffineTraj_def]
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le hx)
        (mul_nonneg hb (expIntFactor_nonneg a t.coe_nonneg)))
    (fun s t ω ↦ by simp [detAffineRate_apply, detAffineTraj_add])
  martingaleProblem x _ f hf := by
    have hf2 : ContDiff ℝ 2 f := contDiff_two_of_mem_atsTestDomain hf
    have hf1 : ContDiff ℝ 1 f := hf2.of_le one_le_two
    have hdf : Differentiable ℝ f := hf1.differentiable one_ne_zero
    have hcont_r : ∀ ω : ℝ, Continuous (fun s : ℝ ↦ detAffineTraj a b s ω) := fun ω ↦ by
      simp only [detAffineTraj_def]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).add (continuous_const.mul (continuous_expIntFactor a))
    have hL_cont : ∀ ω : ℝ, Continuous (fun s : ℝ ↦
        cbiGenerator (CBIParams.deterministic a b hb) f (detAffineTraj a b s ω)) := fun ω ↦ by
      simp only [cbiGenerator_deterministic]
      exact ((continuous_const.mul (hcont_r ω)).add continuous_const).mul
        ((hf1.continuous_deriv le_rfl).comp (hcont_r ω))
    have hdynk_zero :
        dynkinProcess (cbiGenerator (CBIParams.deterministic a b hb))
          (detAffineRate a b) f = 0 := by
      ext t ω
      rw [Pi.zero_apply, Pi.zero_apply, dynkinProcess_apply]
      have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ),
          cbiGenerator (CBIParams.deterministic a b hb) f (detAffineRate a b s.toNNReal ω) =
          ∫ s in (0 : ℝ)..(t : ℝ),
            cbiGenerator (CBIParams.deterministic a b hb) f (detAffineTraj a b s ω) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le t.coe_nonneg] at hs
        simp [Real.coe_toNNReal s hs.1]
      rw [hint_eq]
      have hftc : ∫ s in (0 : ℝ)..(t : ℝ),
          cbiGenerator (CBIParams.deterministic a b hb) f (detAffineTraj a b s ω) =
          f (detAffineTraj a b (t : ℝ) ω) - f (detAffineTraj a b 0 ω) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ f (detAffineTraj a b s ω)) (fun s _ ↦ ?_)
          ((hL_cont ω).intervalIntegrable 0 (t : ℝ))
        rw [cbiGenerator_deterministic]
        have hc := (hdf (detAffineTraj a b s ω)).hasDerivAt.comp s
          (hasDerivAt_detAffineTraj a b s ω)
        exact hc.congr_deriv (by ring)
      rw [hftc, detAffineRate_apply, detAffineRate_apply, NNReal.coe_zero]; ring
    refine ⟨fun t ↦ ae_of_all _ fun ω ↦ ?_, ?_⟩
    · refine ((hL_cont ω).intervalIntegrable 0 (t : ℝ)).congr fun s hs ↦ ?_
      rw [uIoc_of_le t.coe_nonneg] at hs
      simp [Real.coe_toNNReal s hs.1.le]
    · rw [hdynk_zero]
      exact MeasureTheory.martingale_zero (E := ℝ) topFiltrationReal (Measure.dirac x)
  laplacePricing κ _ lam _ σ hσ _ x _ t := by
    rw [integral_dirac]
    simp only [CBIParams.branchingMechanism_deterministic] at hσ
    simp only [CBIParams.immigrationMechanism_deterministic]
    have hcont_r : Continuous (fun s : ℝ ↦ detAffineTraj a b s x) := by
      simp only [detAffineTraj_def]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).add (continuous_const.mul (continuous_expIntFactor a))
    have hint_r : ∫ s in (0 : ℝ)..(t : ℝ), detAffineRate a b s.toNNReal x =
        ∫ s in (0 : ℝ)..(t : ℝ), detAffineTraj a b s x := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      simp [Real.coe_toNNReal s hs.1]
    rw [hint_r]
    let T : ℝ := (t : ℝ)
    let H : ℝ → ℝ := fun s ↦
      σ (T - s) * detAffineTraj a b s x +
        κ * (∫ u in (0 : ℝ)..s, detAffineTraj a b u x) +
        ∫ u in (0 : ℝ)..(T - s), b * σ u
    have hσ_cont_Icc : ContinuousOn (fun s : ℝ ↦ σ (T - s)) (Icc 0 T) :=
      hσ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ sub_nonneg.mpr hs.2
    have hH_cont : ContinuousOn H (Icc 0 T) := by
      have hc1 : ContinuousOn (fun s ↦ σ (T - s) * detAffineTraj a b s x) (Icc 0 T) :=
        hσ_cont_Icc.mul hcont_r.continuousOn
      have hc2 : ContinuousOn (fun s ↦ κ * ∫ u in (0 : ℝ)..s, detAffineTraj a b u x) (Icc 0 T) :=
        (continuous_const.mul (intervalIntegral.continuous_primitive
          (fun u v ↦ hcont_r.intervalIntegrable u v) 0)).continuousOn
      have hc3 : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..(T - s), b * σ u) (Icc 0 T) := by
        let gσ : ℝ → ℝ := fun u ↦ b * σ (max u 0)
        have hgσ : Continuous gσ := continuous_const.mul
          (hσ.continuousOn.comp_continuous (continuous_id.max continuous_const)
            fun u ↦ le_max_right u 0)
        have hprim : Continuous (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(T - s), gσ u) :=
          (intervalIntegral.continuous_primitive (fun u v ↦ hgσ.intervalIntegrable u v) 0).comp
            (continuous_const.sub continuous_id)
        refine hprim.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le (sub_nonneg.mpr hs.2)] at hu
        simp [gσ, max_eq_left hu.1]
      exact (hc1.add hc2).add hc3
    have hH_deriv : ∀ s ∈ Ico (0 : ℝ) T, HasDerivWithinAt H 0 (Ici s) s := fun s hs ↦ by
      have hTs_pos : 0 < T - s := sub_pos.mpr hs.2
      have hsub : HasDerivAt (fun z : ℝ ↦ T - z) (-1) s :=
        (hasDerivAt_id' s).const_sub T
      have hd_σ : HasDerivAt (fun z : ℝ ↦ σ (T - z)) (-(κ + a * σ (T - s))) s :=
        ((hσ.hasDerivAt hTs_pos).comp s hsub).congr_deriv (by ring)
      have hd1 := hd_σ.mul (hasDerivAt_detAffineTraj a b s x)
      have hd2 := ((hcont_r.integral_hasStrictDerivAt 0 s).hasDerivAt).const_mul κ
      let gσ : ℝ → ℝ := fun u ↦ b * σ (max u 0)
      have hgσ : Continuous gσ := continuous_const.mul
        (hσ.continuousOn.comp_continuous (continuous_id.max continuous_const)
          fun u ↦ le_max_right u 0)
      have hd3_ext : HasDerivAt (fun z : ℝ ↦ ∫ u in (0 : ℝ)..(T - z), gσ u)
          (-(b * σ (T - s))) s := by
        have hp := (hgσ.integral_hasStrictDerivAt 0 (T - s)).hasDerivAt.comp s hsub
        refine hp.congr_deriv ?_
        simp [gσ, max_eq_left hTs_pos.le]
      have hd3 : HasDerivAt (fun z : ℝ ↦ ∫ u in (0 : ℝ)..(T - z), b * σ u)
          (-(b * σ (T - s))) s := by
        refine hd3_ext.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hs.2] with z (hz : z < T)
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le (sub_pos.mpr hz).le] at hu
        simp [gσ, max_eq_left hu.1]
      exact (((hd1.add hd2).add hd3).congr_deriv (by ring)).hasDerivWithinAt
    have h0T : H T = H 0 :=
      constant_of_has_deriv_right_zero hH_cont hH_deriv T (right_mem_Icc.mpr t.coe_nonneg)
    dsimp only [H] at h0T
    rw [sub_self, hσ.apply_zero, sub_zero, intervalIntegral.integral_same, add_zero,
      detAffineTraj_zero, intervalIntegral.integral_same, mul_zero, add_zero] at h0T
    dsimp only [detAffineRate_apply, T] at h0T ⊢
    congr 1; linarith

/-- Positive base-case witness: for every $a \in \mathbb{R}$ and $b \ge 0$, `detAffineRate a b`
generates an affine bond market under `Measure.dirac`. -/
theorem generatesAffineBondMarket_deterministic (a b : ℝ) (hb : 0 ≤ b) :
    GeneratesAffineBondMarket (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      Measure.dirac (detAffineRate a b) := by
  have hCBI := isConservativeCBIFamily_deterministic a b hb
  have hB_ode : ODE.IsGlobalODESolutionIci
      (fun _ y ↦ 1 + (CBIParams.deterministic a b hb).branchingMechanism y) 0 (expIntFactor a) := by
    refine ⟨(continuous_expIntFactor a).continuousOn, expIntFactor_zero_right a, fun v _ ↦ ?_⟩
    simp only [CBIParams.branchingMechanism_deterministic]
    exact ((hasDerivAt_expIntFactor a v).congr_deriv
      (by linear_combination -mul_expIntFactor a v)).hasDerivWithinAt
  refine (hCBI.martingale_discountedBondProcess_of_condExp
    (contDiff_one_expIntFactor a).contDiffOn hB_ode
    (fun _ hv ↦ expIntFactor_nonneg a hv) ?_).2.2.2.2
  intro x _ s τ hsτ lam _
  let : IsProbabilityMeasure (Measure.dirac x) := Measure.dirac.isProbabilityMeasure
  have hfin_trim : IsFiniteMeasure ((Measure.dirac x).trim (topFiltrationReal.le s)) :=
    inferInstance
  let : SigmaFinite ((Measure.dirac x).trim (topFiltrationReal.le s)) := hfin_trim.toSigmaFinite
  let f : ℝ → ℝ := fun ω ↦ Real.exp
    (-(∫ r in (s : ℝ)..(τ : ℝ), detAffineRate a b r.toNNReal ω) - lam * detAffineRate a b τ ω)
  have hcont_r : ∀ ω : ℝ, Continuous (fun u : ℝ ↦ detAffineTraj a b u ω) := fun ω ↦ by
    simp only [detAffineTraj_def]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).add (continuous_const.mul (continuous_expIntFactor a))
  have hf_sm : StronglyMeasurable[topFiltrationReal s] f := by
    have hprog := hCBI.markov.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hCBI.markov.isCadlag ω).isRightContinuous
    have hadp_I := hprog.stronglyAdapted_timeIntegral
    have hsm_τ : StronglyMeasurable[topFiltrationReal τ] f := by
      have hdiff : ∀ ω, (∫ r in (s : ℝ)..(τ : ℝ), detAffineRate a b r.toNNReal ω) =
          (∫ r in (0 : ℝ)..(τ : ℝ), detAffineRate a b r.toNNReal ω) -
            ∫ r in (0 : ℝ)..(s : ℝ), detAffineRate a b r.toNNReal ω := fun ω ↦ by
        have hc_comp : Continuous (fun r : ℝ ↦ detAffineRate a b r.toNNReal ω) :=
          (hcont_r ω).comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hc_comp.intervalIntegrable (μ := volume) 0 (s : ℝ))
          (hc_comp.intervalIntegrable (μ := volume) (s : ℝ) (τ : ℝ))
        linarith
      simp_rw [f, hdiff]
      exact Real.continuous_exp.comp_stronglyMeasurable
        ((((hadp_I τ).sub (hadp_I s)).neg).sub ((hCBI.markov.stronglyAdapted τ).const_mul _))
    exact hsm_τ
  have hf_int : Integrable f (Measure.dirac x) :=
    Integrable.of_bound hf_sm.aestronglyMeasurable ‖f x‖
      ((ae_dirac_iff (measurableSet_le hf_sm.norm.measurable measurable_const)).mpr le_rfl)
  refine (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (topFiltrationReal.le s) hf_sm
    hf_int)).trans (ae_of_all _ fun ω ↦ ?_)
  dsimp only [f]
  rw [integral_dirac]
  congr 1
  have hcoe : ((τ - s : ℝ≥0) : ℝ) = (τ : ℝ) - (s : ℝ) := NNReal.coe_sub hsτ
  have hend : detAffineRate a b (τ - s) (detAffineRate a b s ω) = detAffineRate a b τ ω := by
    simp only [detAffineRate_apply, hcoe, ← detAffineTraj_add]
    congr 1; ring
  have hint_eq : ∫ r in (s : ℝ)..(τ : ℝ), detAffineRate a b r.toNNReal ω =
      ∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)),
        detAffineRate a b r.toNNReal (detAffineRate a b s ω) := by
    have hlhs : ∫ r in (s : ℝ)..(τ : ℝ), detAffineRate a b r.toNNReal ω =
        ∫ r in (s : ℝ)..(τ : ℝ), detAffineTraj a b r ω := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hsτ)] at hr
      simp [Real.coe_toNNReal r (s.coe_nonneg.trans hr.1)]
    have hrhs : ∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)),
          detAffineRate a b r.toNNReal (detAffineRate a b s ω) =
        ∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)), detAffineTraj a b (r + (s : ℝ)) ω := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsτ))] at hr
      simp [Real.coe_toNNReal r hr.1, add_comm r (s : ℝ), detAffineTraj_add]
    rw [hlhs, hrhs, intervalIntegral.integral_comp_add_right (fun z ↦ detAffineTraj a b z ω)]
    simp
  rw [hend, hint_eq]

/-- Nonlinear deterministic short-rate process
$R_t^{\mathrm{quad}}(\omega) = \omega / (1 + t \omega)$ for $\omega > 0$ (and $0$ for
$\omega \le 0$), solving $R' = -R^2$ on $[0, \infty)$. -/
def quadDetRate (t : ℝ≥0) (ω : ℝ) : ℝ :=
  if 0 < ω then ω / (1 + (t : ℝ) * ω) else 0

lemma quadDetRate_def (t : ℝ≥0) (ω : ℝ) :
    quadDetRate t ω = if 0 < ω then ω / (1 + (t : ℝ) * ω) else 0 := rfl

@[simp, grind =]
lemma quadDetRate_of_pos (t : ℝ≥0) {ω : ℝ} (hω : 0 < ω) :
    quadDetRate t ω = ω / (1 + (t : ℝ) * ω) := by simp [quadDetRate, hω]

@[simp, grind =]
lemma quadDetRate_of_nonpos (t : ℝ≥0) {ω : ℝ} (hω : ω ≤ 0) :
    quadDetRate t ω = 0 := by simp [quadDetRate, not_lt.mpr hω]

lemma quadDetRate_eq_max (t : ℝ≥0) (ω : ℝ) :
    quadDetRate t ω = max ω 0 / (1 + (t : ℝ) * max ω 0) := by
  rcases lt_or_ge 0 ω with hω | hω
  · simp [quadDetRate, hω, max_eq_left hω.le]
  · simp [quadDetRate, not_lt.mpr hω, max_eq_right hω]

/-- `quadDetRate` forms a nonnegative càdlàg Markov family under `Measure.dirac`. -/
theorem isNonnegCadlagMarkovFamily_quadDetRate :
    IsNonnegCadlagMarkovFamily (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      Measure.dirac quadDetRate := by
  refine isNonnegCadlagMarkovFamily_of_autonomousFlow
    (fun ω ↦ by
      have heq : (fun t : ℝ≥0 ↦ quadDetRate t ω) =
          fun t : ℝ≥0 ↦ max ω 0 / (1 + (t : ℝ) * max ω 0) :=
        funext fun t ↦ quadDetRate_eq_max t ω
      rw [heq]
      refine continuous_const.div
        (continuous_const.add (NNReal.continuous_coe.mul continuous_const)) fun t ↦ ?_
      have : 0 ≤ (t : ℝ) * max ω 0 := mul_nonneg t.coe_nonneg (le_max_right _ _)
      linarith)
    (fun t ↦ by
      have heq : quadDetRate t = fun ω : ℝ ↦ max ω 0 / (1 + (t : ℝ) * max ω 0) :=
        funext (quadDetRate_eq_max t)
      rw [heq]
      exact (measurable_id.max measurable_const).div
        (measurable_const.add (measurable_const.mul (measurable_id.max measurable_const))))
    (fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · simp [quadDetRate]
      · simp [quadDetRate, hpos])
    (fun x _ t ↦ by
      rw [quadDetRate_eq_max]
      have h1 : 0 ≤ max x 0 := le_max_right _ _
      have h2 : 0 < 1 + (t : ℝ) * max x 0 := by positivity
      exact div_nonneg h1 h2.le)
    (fun s t ω ↦ ?_)
  rcases lt_or_ge 0 ω with hω | hω
  · have hden_s : 0 < 1 + (s : ℝ) * ω := by positivity
    have hpos_s : 0 < ω / (1 + (s : ℝ) * ω) := div_pos hω hden_s
    rw [quadDetRate_of_pos (s + t) hω, quadDetRate_of_pos s hω, quadDetRate_of_pos t hpos_s]
    have hden_st : 1 + ((s + t : ℝ≥0) : ℝ) * ω ≠ 0 := by push_cast; positivity
    have hden_t : 1 + (t : ℝ) * (ω / (1 + (s : ℝ) * ω)) ≠ 0 := by positivity
    push_cast; field_simp; ring
  · simp [quadDetRate_of_nonpos _ hω]

/-- Sharpness of drift affinity: the smooth nonnegative Markov family `quadDetRate` ($R' = -R^2$)
does **not** generate an affine bond market. -/
theorem not_generatesAffineBondMarket_quadDetRate :
    ¬ GeneratesAffineBondMarket (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      Measure.dirac quadDetRate := by
  rintro ⟨_, A, B, _, _, hA0, hB0, hloc⟩
  let M := discountedBondProcess quadDetRate A B 1
  have hlog_eq : ∀ x > (0 : ℝ), Real.log (1 + x) = A 1 + B 1 * x := fun x hx ↦ by
    obtain ⟨τ, hτ, hmart⟩ := hloc hx.le 1
    have htop : Tendsto (τ · x) atTop (𝓝 ⊤) := of_ae_dirac hτ.tendsto_top
    obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff (fun k ↦ τ k x)).mp htop (1 : ℝ≥0)).exists
    have h01 : (0 : ℝ≥0) ≤ 1 := zero_le_one
    have hbot : (⊥ : WithTop ℝ≥0) < τ n x :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr h01) hn
    let Z := stoppedProcess (fun i ↦ {ω : ℝ | ⊥ < τ n ω}.indicator (M i)) (τ n)
    have hint_eq := (hmart n).setIntegral_eq h01 MeasurableSet.univ
    simp only [Measure.restrict_univ] at hint_eq
    rw [integral_dirac (Z 1) x, integral_dirac (Z 0) x] at hint_eq
    have hZ1 : Z 1 x = M 1 x := by
      dsimp only [Z]
      rw [stoppedProcess_eq_of_le hn.le, indicator_of_mem hbot]
    have hZ0 : Z 0 x = M 0 x := by
      dsimp only [Z]
      have h0le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n x :=
        (WithTop.coe_le_coe.mpr h01).trans hn.le
      rw [stoppedProcess_eq_of_le h0le, indicator_of_mem hbot]
    rw [hZ1, hZ0] at hint_eq
    have hM1 : M 1 x = Real.exp (-Real.log (1 + x)) := by
      dsimp only [M]
      rw [discountedBondProcess_of_le quadDetRate A B le_rfl, NNReal.coe_one, sub_self, hA0, hB0,
        zero_mul, sub_zero, sub_zero]
      congr 1; congr 1
      have hcongr : ∫ s in (0 : ℝ)..1, quadDetRate s.toNNReal x =
          ∫ s in (0 : ℝ)..1, x / (1 + s * x) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        rw [quadDetRate_of_pos _ hx, Real.coe_toNNReal s hs.1]
      rw [hcongr]
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ Real.log (1 + u * x)) (x / (1 + s * x)) s := fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        have hpos : 0 < 1 + s * x := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1 hx.le)
        have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u * x) x s :=
          (((hasDerivAt_id' s).mul_const x).const_add 1).congr_deriv (by ring)
        exact (hlin.log hpos.ne').congr_deriv rfl
      have hcont : ContinuousOn (fun s : ℝ ↦ x / (1 + s * x)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.div
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          fun s hs ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1 hx.le)).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ Real.log (1 + u * x)) hd hcont.intervalIntegrable]
      simp
    have hM0 : M 0 x = Real.exp (-A 1 - B 1 * x) := by
      dsimp only [M]
      rw [discountedBondProcess_zero, NNReal.coe_one, quadDetRate_of_pos 0 hx]
      simp
    rw [hM1, hM0] at hint_eq
    have hexp_eq := Real.exp_injective hint_eq
    linarith
  have h1 := hlog_eq 1 (by norm_num)
  have h2 := hlog_eq 2 (by norm_num)
  have h3 := hlog_eq 3 (by norm_num)
  norm_num at h1 h2 h3
  have hsum : Real.log 2 + Real.log 4 = 2 * Real.log 3 := by linarith
  have h8 : Real.log 2 + Real.log 4 = Real.log 8 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h9 : 2 * Real.log 3 = Real.log 9 := by
    have : Real.log (3 * 3) = Real.log 3 + Real.log 3 := Real.log_mul (by norm_num) (by norm_num)
    norm_num at this; linarith
  have heq89 : Real.log 8 = Real.log 9 := by linarith
  exact (Real.log_lt_log (by norm_num) (by norm_num : (8 : ℝ) < 9)).ne heq89

end DeterministicAndCounterexamples

end ProbabilityTheory
