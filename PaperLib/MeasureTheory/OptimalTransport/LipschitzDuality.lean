module

public import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Polish Kantorovich Duality over Lipschitz Potentials and 1D Quadratic Linear Certificates

This module strengthens Polish lower-semicontinuous Kantorovich duality from bounded continuous
potentials to bounded Lipschitz potentials, specializes the result to the $p$-Wasserstein cost
$d(x, y)^p$ on Polish pseudometric spaces (over both bounded and general Lipschitz potential pairs),
provides the coupling-based $W_2$ mean-squared-error lower bound for random variables on an
arbitrary probability space, and develops the explicit one-dimensional quadratic linear-potential
calculus with attainment and sharpness witnesses.

## Main declarations

- `MeasureTheory.exists_boundedContinuousFunction_lipschitzWith_of_eq_iInf_sub`: boundedness and
  $K$-Lipschitz regularity of real $c$-conjugate potentials for a bounded nonnegative $K$-Lipschitz
  cost on nonempty pseudometric spaces.
- `isLUB_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous`,
  `transportCost_eq_sSup_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous`:
  strong Kantorovich duality over bounded Lipschitz potentials for nonnegative lower-semicontinuous
  costs on Polish pseudometric spaces (in namespace `MeasureTheory`).
- `MeasureTheory.IsWassersteinLipschitzDualFeasible`,
  `MeasureTheory.isWassersteinLipschitzDualFeasible_def`,
  `MeasureTheory.isWassersteinLipschitzDualFeasible_iff`,
  `MeasureTheory.isWassersteinLipschitzDualFeasible_iff_dualFeasible`,
  `MeasureTheory.isWassersteinLipschitzDualFeasible_zero`,
  `MeasureTheory.IsWassersteinLipschitzDualFeasible.add_const_sub_const`,
  `MeasureTheory.IsWassersteinLipschitzDualFeasible.dualFeasible`:
  Lipschitz dual feasibility for the $p$-Wasserstein cost $d(x, y)^p$.
- `MeasureTheory.integrable_of_lipschitzWith_of_hasFiniteMoment`: integrability of Lipschitz real
  functions against finite measures with finite $p$-moment ($1 \le p$).
- `MeasureTheory.isLUB_kantorovichDualValue_boundedLipschitz_wasserstein`,
  `MeasureTheory.wassersteinEDist_rpow_toReal_eq_sSup_boundedLipschitz`,
  `MeasureTheory.isLUB_kantorovichDualValue_lipschitz_wasserstein`,
  `MeasureTheory.wassersteinEDist_rpow_toReal_eq_sSup_lipschitz`,
  `MeasureTheory.wassersteinSpace_dist_rpow_eq_sSup_lipschitz`:
  Polish $p$-Wasserstein Kantorovich duality over bounded and general Lipschitz potentials, and its
  `TauCeti.WassersteinSpace` distance-power form.
- `MeasureTheory.wassersteinEDist_two_sq_toReal_le_integral_norm_sub_sq`,
  `MeasureTheory.wassersteinEDist_two_sq_toReal_le_integral_sq`:
  the $W_2^2$ mean-squared-error lower bound for $L^2$ random variables on a probability space.
- `MeasureTheory.iInf_sub_sq_sub_mul_eq`, `MeasureTheory.sub_sq_sub_mul_eq_iff`,
  `MeasureTheory.isWassersteinLipschitzDualFeasible_linear_quadratic`,
  `MeasureTheory.isWassersteinLipschitzDualFeasible_id_quadratic`,
  `MeasureTheory.linear_mean_sub_le_wassersteinEDist_two_sq_toReal`,
  `MeasureTheory.mean_sub_sq_le_wassersteinEDist_two_sq_toReal`:
  one-dimensional quadratic linear Kantorovich potentials and the sharp mean-difference lower bound.
- `MeasureTheory.dirac_linear_quadratic_attains_wassersteinEDist_two_sq`,
  `MeasureTheory.exists_linear_quadratic_strict_duality_gap`,
  `MeasureTheory.not_isWassersteinLipschitzDualFeasible_linear_unshifted`:
  positive Dirac attainment witness and negative strict-gap and infeasibility witnesses.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Infimal-transform Lipschitz preservation -/

section InfimalTransformLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Real `c`-conjugate potentials of a bounded nonnegative `K`-Lipschitz cost on nonempty
pseudometric spaces are bounded continuous and `K`-Lipschitz. -/
theorem exists_boundedContinuousFunction_lipschitzWith_of_eq_iInf_sub [Nonempty X] [Nonempty Y]
    {c : X × Y → ℝ} {K : ℝ≥0} {M : ℝ} (hc : LipschitzWith K c) (hc0 : ∀ z, 0 ≤ c z)
    (hcM : ∀ z, c z ≤ M) {φ : X → ℝ} {ψ : Y → ℝ}
    (hφ : ∀ x, φ x = ⨅ y, (c (x, y) - ψ y)) (hψ : ∀ y, ψ y = ⨅ x, (c (x, y) - φ x)) :
    ∃ (φ' : X →ᵇ ℝ) (ψ' : Y →ᵇ ℝ),
      ⇑φ' = φ ∧ ⇑ψ' = ψ ∧ LipschitzWith K φ' ∧ LipschitzWith K ψ' := by
  obtain ⟨φ', ψ', hφ_eq, hψ_eq⟩ := TauCeti.exists_boundedContinuousFunction_of_eq_iInf_sub
    hc.uniformContinuous hc0 hcM hφ hψ
  have hbφ : ∀ x : X, BddBelow (range fun y : Y ↦ c (x, y) - ψ y) := fun x ↦ by
    refine ⟨-‖ψ'‖, forall_mem_range.2 fun y ↦ ?_⟩
    have hy : ψ y ≤ ‖ψ'‖ := by
      rw [← hψ_eq]
      exact (le_abs_self _).trans (ψ'.norm_coe_le_norm y)
    linarith [hc0 (x, y)]
  have hbψ : ∀ y : Y, BddBelow (range fun x : X ↦ c (x, y) - φ x) := fun y ↦ by
    refine ⟨-‖φ'‖, forall_mem_range.2 fun x ↦ ?_⟩
    have hx : φ x ≤ ‖φ'‖ := by
      rw [← hφ_eq]
      exact (le_abs_self _).trans (φ'.norm_coe_le_norm x)
    linarith [hc0 (x, y)]
  have hLipφ : LipschitzWith K φ := by
    refine LipschitzWith.of_le_add_mul K fun x₁ x₂ ↦ ?_
    rw [← sub_le_iff_le_add, hφ x₂]
    refine le_ciInf fun y ↦ ?_
    rw [sub_le_iff_le_add, hφ x₁]
    have hstep := ciInf_le (hbφ x₁) y
    have hcdist : c (x₁, y) - c (x₂, y) ≤ (K : ℝ) * dist x₁ x₂ := by
      have h1 : dist (c (x₁, y)) (c (x₂, y)) ≤ (K : ℝ) * dist (x₁, y) (x₂, y) :=
        hc.dist_le_mul (x₁, y) (x₂, y)
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h1
      exact (le_abs_self _).trans h1
    linarith
  have hLipψ : LipschitzWith K ψ := by
    refine LipschitzWith.of_le_add_mul K fun y₁ y₂ ↦ ?_
    rw [← sub_le_iff_le_add, hψ y₂]
    refine le_ciInf fun x ↦ ?_
    rw [sub_le_iff_le_add, hψ y₁]
    have hstep := ciInf_le (hbψ y₁) x
    have hcdist : c (x, y₁) - c (x, y₂) ≤ (K : ℝ) * dist y₁ y₂ := by
      have h1 : dist (c (x, y₁)) (c (x, y₂)) ≤ (K : ℝ) * dist (x, y₁) (x, y₂) :=
        hc.dist_le_mul (x, y₁) (x, y₂)
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h1
      exact (le_abs_self _).trans h1
    linarith
  exact ⟨φ', ψ', hφ_eq, hψ_eq, hφ_eq.symm ▸ hLipφ, hψ_eq.symm ▸ hLipψ⟩

end InfimalTransformLipschitz

/-! ### 2. Strong Kantorovich duality over bounded Lipschitz potentials on Polish spaces -/

section PolishBoundedLipschitzDuality

variable {X Y : Type*}
  [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [PseudoMetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {c : X × Y → ℝ≥0∞}

/-- **Strong Kantorovich duality over bounded Lipschitz potentials on Polish pseudometric spaces.**
The primal transport cost of a nonnegative lower-semicontinuous cost is the least upper bound in
`ℝ≥0∞` of the positive parts of the dual values over bounded Lipschitz feasible pairs. -/
theorem isLUB_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous
    (hc : LowerSemicontinuous c) :
    IsLUB {r : ℝ≥0∞ | ∃ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ),
        (∃ K : ℝ≥0, LipschitzWith K φ) ∧ (∃ K : ℝ≥0, LipschitzWith K ψ) ∧
        TauCeti.DualFeasible (fun z ↦ (c z : EReal)) φ ψ ∧
        ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν φ ψ) = r}
      (TauCeti.transportCost c μ ν) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  constructor
  · rintro r ⟨φ, ψ, -, -, hfeas, rfl⟩
    exact hfeas.ofReal_kantorovichDualValue_le_transportCost (φ.integrable μ) (ψ.integrable ν)
  · intro b hb
    rw [TauCeti.transportCost_eq_iSup_transportCost_lscApprox
      isTightMeasureSet_singleton isTightMeasureSet_singleton hc]
    refine iSup_le fun n ↦ ?_
    let cn : X × Y → ℝ := TauCeti.lscApproxAux c n
    have hcn_nonneg : ∀ z, 0 ≤ cn z := TauCeti.lscApproxAux_nonneg c n
    have hcn_le_n : ∀ z, cn z ≤ (n : ℝ) := TauCeti.lscApproxAux_le_natCast c n
    obtain ⟨π, φ, ψ, h, hφ, hψ⟩ := TauCeti.exists_isDualCertificate_of_continuous
      (μ := μ) (ν := ν) (TauCeti.continuous_lscApproxAux c n) hcn_nonneg
      ⟨n, forall_mem_range.2 hcn_le_n⟩
    obtain ⟨φ', ψ', rfl, rfl, hLipφ, hLipψ⟩ :=
      exists_boundedContinuousFunction_lipschitzWith_of_eq_iInf_sub
        (TauCeti.lipschitzWith_lscApproxAux c n) hcn_nonneg hcn_le_n hφ hψ
    have hfeas : TauCeti.DualFeasible (fun z ↦ (c z : EReal)) φ' ψ' :=
      h.dualFeasible.mono_cost fun z ↦
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (TauCeti.ofReal_lscApproxAux_le c n z)
    have hle := hb ⟨φ', ψ', ⟨n, hLipφ⟩, ⟨n, hLipψ⟩, hfeas, rfl⟩
    rw [← h.transportCost_eq] at hle
    simpa only [cn, TauCeti.coe_lscApprox_apply] using hle

/-- Strong Polish lower-semicontinuous Kantorovich duality over bounded Lipschitz potentials,
written as an equality with the supremum in `ℝ≥0∞`. -/
theorem transportCost_eq_sSup_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous
    (hc : LowerSemicontinuous c) :
    TauCeti.transportCost c μ ν =
      sSup {r : ℝ≥0∞ | ∃ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ),
        (∃ K : ℝ≥0, LipschitzWith K φ) ∧ (∃ K : ℝ≥0, LipschitzWith K ψ) ∧
        TauCeti.DualFeasible (fun z ↦ (c z : EReal)) φ ψ ∧
        ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν φ ψ) = r} :=
  (isLUB_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous hc).sSup_eq.symm

end PolishBoundedLipschitzDuality

/-! ### 3. Polish $p$-Wasserstein Kantorovich duality over Lipschitz pairs and $W_2$ MSE bound -/

section WassersteinLipschitzFeasible

variable {X : Type*} [PseudoMetricSpace X]

/-- A pair of real potentials `(f, g)` on a pseudometric space is *`p`-Wasserstein Lipschitz dual
feasible* when both `f` and `g` are globally Lipschitz and satisfy `f x + g y ≤ dist x y ^ p` for
all `x, y`. -/
def IsWassersteinLipschitzDualFeasible (p : ℝ) (f g : X → ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K f) ∧ (∃ K : ℝ≥0, LipschitzWith K g) ∧
    ∀ x y : X, f x + g y ≤ dist x y ^ p

theorem isWassersteinLipschitzDualFeasible_def {p : ℝ} {f g : X → ℝ} :
    IsWassersteinLipschitzDualFeasible p f g ↔
      (∃ K : ℝ≥0, LipschitzWith K f) ∧ (∃ K : ℝ≥0, LipschitzWith K g) ∧
        ∀ x y : X, f x + g y ≤ dist x y ^ p :=
  Iff.rfl

@[simp, grind =]
theorem isWassersteinLipschitzDualFeasible_iff {p : ℝ} {f g : X → ℝ} :
    IsWassersteinLipschitzDualFeasible p f g ↔
      (∃ K : ℝ≥0, LipschitzWith K f) ∧ (∃ K : ℝ≥0, LipschitzWith K g) ∧
        ∀ x y : X, f x + g y ≤ dist x y ^ p :=
  Iff.rfl

/-- For `0 ≤ p`, Lipschitz dual feasibility for `dist ^ p` is equivalent to global Lipschitz
regularity of both potentials together with `TauCeti.DualFeasible` for the extended cost
`edist ^ p`. -/
theorem isWassersteinLipschitzDualFeasible_iff_dualFeasible {p : ℝ} (hp : 0 ≤ p) {f g : X → ℝ} :
    IsWassersteinLipschitzDualFeasible p f g ↔
      (∃ K : ℝ≥0, LipschitzWith K f) ∧ (∃ K : ℝ≥0, LipschitzWith K g) ∧
        TauCeti.DualFeasible (fun z : X × X ↦ ((edist z.1 z.2 ^ p : ℝ≥0∞) : EReal)) f g := by
  have hcost : (fun z : X × X ↦ ((edist z.1 z.2 ^ p : ℝ≥0∞) : EReal)) =
      (fun z : X × X ↦ (ENNReal.ofReal (dist z.1 z.2 ^ p) : EReal)) := by
    funext z
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp]
  rw [isWassersteinLipschitzDualFeasible_def, hcost,
    TauCeti.dualFeasible_ofReal_iff (fun z ↦ Real.rpow_nonneg dist_nonneg p)]

/-- A `p`-Wasserstein Lipschitz dual feasible pair with `0 ≤ p` satisfies `TauCeti.DualFeasible`
for the extended cost `edist ^ p`. -/
theorem IsWassersteinLipschitzDualFeasible.dualFeasible {p : ℝ} (hp : 0 ≤ p) {f g : X → ℝ}
    (h : IsWassersteinLipschitzDualFeasible p f g) :
    TauCeti.DualFeasible (fun z : X × X ↦ ((edist z.1 z.2 ^ p : ℝ≥0∞) : EReal)) f g :=
  ((isWassersteinLipschitzDualFeasible_iff_dualFeasible hp).1 h).2.2

/-- The zero potential pair is `p`-Wasserstein Lipschitz dual feasible for every `p : ℝ`. -/
theorem isWassersteinLipschitzDualFeasible_zero (p : ℝ) :
    IsWassersteinLipschitzDualFeasible p (fun _ : X ↦ (0 : ℝ)) (fun _ : X ↦ (0 : ℝ)) :=
  ⟨⟨0, LipschitzWith.const 0⟩, ⟨0, LipschitzWith.const 0⟩, fun _ _ ↦ by
    simpa only [add_zero] using Real.rpow_nonneg dist_nonneg p⟩

/-- Shifting `f` up by a constant `a` and `g` down by `a` preserves `p`-Wasserstein Lipschitz dual
feasibility. -/
theorem IsWassersteinLipschitzDualFeasible.add_const_sub_const {p : ℝ} {f g : X → ℝ}
    (h : IsWassersteinLipschitzDualFeasible p f g) (a : ℝ) :
    IsWassersteinLipschitzDualFeasible p (fun x ↦ f x + a) (fun y ↦ g y - a) := by
  obtain ⟨⟨Kf, hKf⟩, ⟨Kg, hKg⟩, hle⟩ := isWassersteinLipschitzDualFeasible_def.1 h
  refine isWassersteinLipschitzDualFeasible_def.2 ⟨⟨Kf, ?_⟩, ⟨Kg, ?_⟩, fun x y ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hKf.dist_le_mul x₁ x₂
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hKg.dist_le_mul y₁ y₂
  · linarith [hle x y]

end WassersteinLipschitzFeasible

private theorem lowerSemicontinuous_edist_rpow {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    (hr : 0 ≤ r) :
    LowerSemicontinuous fun z : X × X ↦ edist z.1 z.2 ^ r := by
  have hcont : Continuous fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ r) :=
    ENNReal.continuous_ofReal.comp (continuous_dist.rpow_const fun _ ↦ Or.inr hr)
  have heq : (fun z : X × X ↦ edist z.1 z.2 ^ r) =
      fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ r) := by
    funext z
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr]
  rw [heq]
  exact hcont.lowerSemicontinuous

section WassersteinLipschitzDuality

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Every Lipschitz real function is integrable against a finite measure with finite `p`-moment
for `1 ≤ p`. -/
theorem integrable_of_lipschitzWith_of_hasFiniteMoment [OpensMeasurableSpace X]
    {p : ℝ≥0∞} {μ : Measure X} [IsFiniteMeasure μ] (hp1 : 1 ≤ p)
    (hμ : TauCeti.HasFiniteMoment p μ) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    Integrable f μ := by
  have h1 : TauCeti.HasFiniteMoment 1 μ := by
    obtain ⟨x, hx⟩ := TauCeti.hasFiniteMoment_def.1 hμ
    exact TauCeti.hasFiniteMoment_def.2 ⟨x, hx.mono_exponent hp1⟩
  exact h1.integrable_of_lipschitzWith hf

variable [PolishSpace X] [BorelSpace X]

private theorem wassersteinEDist_rpow_ne_top_of_hasFiniteMoment {p : ℝ≥0∞}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg <|
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).1 hν

/-- **Polish `p`-Wasserstein Kantorovich duality over bounded Lipschitz pairs.**
For probability measures with finite `p`-moment (`1 ≤ p < ∞`) on a Polish pseudometric space,
`(W_p(μ, ν) ^ p.toReal).toReal` is the real least upper bound of dual values over bounded
Lipschitz feasible pairs. -/
theorem isLUB_kantorovichDualValue_boundedLipschitz_wasserstein {p : ℝ≥0∞}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    IsLUB {r : ℝ | ∃ (f g : X →ᵇ ℝ), IsWassersteinLipschitzDualFeasible p.toReal f g ∧
        TauCeti.kantorovichDualValue μ ν f g = r}
      ((TauCeti.wassersteinEDist p μ ν ^ p.toReal).toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hcost_eq : TauCeti.wassersteinEDist p μ ν ^ p.toReal =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν :=
    TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp μ ν
  have hfin : TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ≠ ∞ := by
    rw [← hcost_eq]
    exact wassersteinEDist_rpow_ne_top_of_hasFiniteMoment hμ hν
  constructor
  · rintro r ⟨f, g, hfeas, rfl⟩
    rw [hcost_eq]
    exact (hfeas.dualFeasible hpr).kantorovichDualValue_le_toReal_transportCost
      hfin (f.integrable μ) (g.integrable ν)
  · intro b hb
    have h0_mem : (0 : ℝ) ∈ {r : ℝ | ∃ (f g : X →ᵇ ℝ),
        IsWassersteinLipschitzDualFeasible p.toReal f g ∧
        TauCeti.kantorovichDualValue μ ν f g = r} :=
      ⟨BoundedContinuousFunction.const X 0, BoundedContinuousFunction.const X 0,
        isWassersteinLipschitzDualFeasible_zero p.toReal, TauCeti.kantorovichDualValue_zero⟩
    have hb0 : 0 ≤ b := hb h0_mem
    have hlub := isLUB_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous
      (μ := μ) (ν := ν) (lowerSemicontinuous_edist_rpow (X := X) hpr)
    have hle_enn : TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ≤
        ENNReal.ofReal b := by
      refine hlub.2 ?_
      rintro _ ⟨f, g, hLipf, hLipg, hfeas, rfl⟩
      have hfeasW : IsWassersteinLipschitzDualFeasible p.toReal f g :=
        (isWassersteinLipschitzDualFeasible_iff_dualFeasible hpr).2 ⟨hLipf, hLipg, hfeas⟩
      exact ENNReal.ofReal_le_ofReal (hb ⟨f, g, hfeasW, rfl⟩)
    rw [hcost_eq]
    exact ENNReal.toReal_le_of_le_ofReal hb0 hle_enn

/-- Equality form of Polish `p`-Wasserstein Kantorovich duality over bounded Lipschitz pairs. -/
theorem wassersteinEDist_rpow_toReal_eq_sSup_boundedLipschitz {p : ℝ≥0∞}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    (TauCeti.wassersteinEDist p μ ν ^ p.toReal).toReal =
      sSup {r : ℝ | ∃ (f g : X →ᵇ ℝ), IsWassersteinLipschitzDualFeasible p.toReal f g ∧
        TauCeti.kantorovichDualValue μ ν f g = r} :=
  (isLUB_kantorovichDualValue_boundedLipschitz_wasserstein hp1 hp hμ hν).sSup_eq.symm

/-- **Polish `p`-Wasserstein Kantorovich duality over general Lipschitz pairs.**
For probability measures with finite `p`-moment (`1 ≤ p < ∞`) on a Polish pseudometric space,
`(W_p(μ, ν) ^ p.toReal).toReal` is the real least upper bound of dual values over all (not
necessarily bounded) Lipschitz feasible pairs. -/
theorem isLUB_kantorovichDualValue_lipschitz_wasserstein {p : ℝ≥0∞}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    IsLUB {r : ℝ | ∃ f g : X → ℝ, IsWassersteinLipschitzDualFeasible p.toReal f g ∧
        TauCeti.kantorovichDualValue μ ν f g = r}
      ((TauCeti.wassersteinEDist p μ ν ^ p.toReal).toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hcost_eq : TauCeti.wassersteinEDist p μ ν ^ p.toReal =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν :=
    TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp μ ν
  have hfin : TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν ≠ ∞ := by
    rw [← hcost_eq]
    exact wassersteinEDist_rpow_ne_top_of_hasFiniteMoment hμ hν
  constructor
  · rintro r ⟨f, g, hfeas, rfl⟩
    obtain ⟨⟨Kf, hKf⟩, ⟨Kg, hKg⟩, -⟩ := isWassersteinLipschitzDualFeasible_def.1 hfeas
    rw [hcost_eq]
    exact (hfeas.dualFeasible hpr).kantorovichDualValue_le_toReal_transportCost hfin
      (integrable_of_lipschitzWith_of_hasFiniteMoment hp1 hμ hKf)
      (integrable_of_lipschitzWith_of_hasFiniteMoment hp1 hν hKg)
  · intro b hb
    exact (isLUB_kantorovichDualValue_boundedLipschitz_wasserstein hp1 hp hμ hν).2 fun r hr ↦ by
      obtain ⟨f, g, hfeas, rfl⟩ := hr
      exact hb ⟨f, g, hfeas, rfl⟩

/-- Equality form of Polish `p`-Wasserstein Kantorovich duality over general Lipschitz pairs. -/
theorem wassersteinEDist_rpow_toReal_eq_sSup_lipschitz {p : ℝ≥0∞}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    (TauCeti.wassersteinEDist p μ ν ^ p.toReal).toReal =
      sSup {r : ℝ | ∃ f g : X → ℝ, IsWassersteinLipschitzDualFeasible p.toReal f g ∧
        TauCeti.kantorovichDualValue μ ν f g = r} :=
  (isLUB_kantorovichDualValue_lipschitz_wasserstein hp1 hp hμ hν).sSup_eq.symm

/-- **Lipschitz Kantorovich duality on `TauCeti.WassersteinSpace`.**
For `1 ≤ p < ∞` on a Polish pseudometric space, `dist μ ν ^ p.toReal` equals the supremum of
Kantorovich dual values over all `p`-Wasserstein Lipschitz dual feasible pairs. -/
theorem wassersteinSpace_dist_rpow_eq_sSup_lipschitz {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ ν : TauCeti.WassersteinSpace p X) :
    dist μ ν ^ p.toReal =
      sSup {r : ℝ | ∃ f g : X → ℝ, IsWassersteinLipschitzDualFeasible p.toReal f g ∧
        TauCeti.kantorovichDualValue ((μ : ProbabilityMeasure X) : Measure X)
          ((ν : ProbabilityMeasure X) : Measure X) f g = r} := by
  rw [TauCeti.WassersteinSpace.dist_def, ENNReal.toReal_rpow]
  exact wassersteinEDist_rpow_toReal_eq_sSup_lipschitz Fact.out hp
    μ.hasFiniteMoment ν.hasFiniteMoment

end WassersteinLipschitzDuality

section WassersteinTwoMSE

/-- **Wasserstein-2 mean-squared-error lower bound on a normed space.**
For any measure space `(Ω, P)` and $L^2$ random variables `X, Y : Ω → E` into a normed space
equipped with its Borel $\sigma$-algebra, the squared $W_2$ distance between their laws is bounded
above by the mean squared norm difference `∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P`. -/
theorem wassersteinEDist_two_sq_toReal_le_integral_norm_sub_sq
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (TauCeti.wassersteinEDist 2 (P.map X) (P.map Y) ^ (2 : ℝ)).toReal ≤
      ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  have hXY : MemLp (fun ω ↦ X ω - Y ω) 2 P := hX.sub hY
  have hint : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hXY.aestronglyMeasurable).1 hXY
  have hdiag : TauCeti.IsCoupling (TauCeti.graphPlan (id : Ω → Ω) P) P P :=
    TauCeti.isCoupling_graphPlan_id P
  have hW_le : TauCeti.wassersteinEDist 2 (P.map X) (P.map Y) ≤
      eLpNorm (fun ω ↦ ‖X ω - Y ω‖ₑ) 2 P := by
    have h1 := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) hdiag
      hX.aestronglyMeasurable hY.aestronglyMeasurable
    have h2 : eLpNorm (fun q : Ω × Ω ↦ edist (X q.1) (Y q.2)) 2
        (TauCeti.graphPlan (id : Ω → Ω) P) = eLpNorm (fun ω ↦ ‖X ω - Y ω‖ₑ) 2 P := by
      have hed : AEStronglyMeasurable (fun q : Ω × Ω ↦ edist (X q.1) (Y q.2))
          (P.map fun x : Ω ↦ (x, id x)) := by
        rw [← TauCeti.graphPlan_def]
        exact continuous_edist.comp_aestronglyMeasurable₂
          (hX.aestronglyMeasurable.comp_quasiMeasurePreserving
            hdiag.measurePreserving_fst.quasiMeasurePreserving)
          (hY.aestronglyMeasurable.comp_quasiMeasurePreserving
            hdiag.measurePreserving_snd.quasiMeasurePreserving)
      rw [TauCeti.graphPlan_def,
        eLpNorm_map_measure hed (measurable_id.prodMk measurable_id).aemeasurable]
      exact eLpNorm_congr_ae (.of_forall fun ω ↦ by
        simp only [Function.comp_apply, id_eq, eDist_eq_eNorm_sub])
    exact h1.trans_eq h2
  have hpow_le : TauCeti.wassersteinEDist 2 (P.map X) (P.map Y) ^ (2 : ℝ) ≤
      ENNReal.ofReal (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := by
    calc TauCeti.wassersteinEDist 2 (P.map X) (P.map Y) ^ (2 : ℝ)
        ≤ eLpNorm (fun ω ↦ ‖X ω - Y ω‖ₑ) 2 P ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hW_le (by norm_num)
      _ = ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ (2 : ℝ) ∂P := by
          have hm : AEMeasurable (fun ω ↦ ‖X ω - Y ω‖ₑ) P := hXY.aestronglyMeasurable.eNorm
          simpa only [ENNReal.toReal_ofNat] using
            TauCeti.eLpNorm_rpow_eq_lintegral (μ := P) (p := 2) two_ne_zero ENNReal.ofNat_ne_top hm
      _ = ∫⁻ ω, ENNReal.ofReal (‖X ω - Y ω‖ ^ 2) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ENNReal.ofReal (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ sq_nonneg _) hpow_le

/-- **Real-valued Wasserstein-2 mean-squared-error lower bound.**
For real $L^2$ random variables `X, Y : Ω → ℝ` on a measure space `(Ω, P)`,
`(W_2(P.map X, P.map Y) ^ 2).toReal ≤ ∫ ω, (X ω - Y ω) ^ 2 ∂P`. -/
theorem wassersteinEDist_two_sq_toReal_le_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (TauCeti.wassersteinEDist 2 (P.map X) (P.map Y) ^ (2 : ℝ)).toReal ≤
      ∫ ω, (X ω - Y ω) ^ 2 ∂P := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    wassersteinEDist_two_sq_toReal_le_integral_norm_sub_sq hX hY

end WassersteinTwoMSE

/-! ### 4. One-dimensional quadratic linear Kantorovich potentials and sharpness witnesses -/

section QuadraticLinearPotentials

/-- Completing the square evaluates the exact quadratic infimal conjugate of `x ↦ k * x`:
`⨅ x : ℝ, ((x - y) ^ 2 - k * x) = -k * y - k ^ 2 / 4`. -/
theorem iInf_sub_sq_sub_mul_eq (k y : ℝ) :
    (⨅ x : ℝ, ((x - y) ^ 2 - k * x)) = -k * y - k ^ 2 / 4 := by
  have hident : ∀ x : ℝ, (x - y) ^ 2 - k * x = (x - (y + k / 2)) ^ 2 + (-k * y - k ^ 2 / 4) :=
    fun x ↦ by ring
  have hbdd : BddBelow (range fun x : ℝ ↦ (x - y) ^ 2 - k * x) := by
    refine ⟨-k * y - k ^ 2 / 4, forall_mem_range.2 fun x ↦ ?_⟩
    rw [hident x]
    linarith [sq_nonneg (x - (y + k / 2))]
  refine le_antisymm ?_ (le_ciInf fun x ↦ by rw [hident x]; linarith [sq_nonneg (x - (y + k / 2))])
  have hmin := ciInf_le hbdd (y + k / 2)
  rw [hident (y + k / 2), sub_self, sq, mul_zero, zero_add] at hmin
  exact hmin

/-- The quadratic infimal conjugate `⨅ x : ℝ, ((x - y) ^ 2 - k * x)` is uniquely attained at
`x = y + k / 2`. -/
theorem sub_sq_sub_mul_eq_iff (k y x : ℝ) :
    (x - y) ^ 2 - k * x = -k * y - k ^ 2 / 4 ↔ x = y + k / 2 := by
  constructor
  · intro h
    have hsq : (x - (y + k / 2)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  · rintro rfl
    ring

/-- For every slope `k : ℝ`, the affine pair `(x ↦ k * x, y ↦ -k * y - k ^ 2 / 4)` is
`2`-Wasserstein Lipschitz dual feasible on `ℝ` with Lipschitz constant `‖k‖₊`. -/
theorem isWassersteinLipschitzDualFeasible_linear_quadratic (k : ℝ) :
    IsWassersteinLipschitzDualFeasible 2 (fun x : ℝ ↦ k * x) (fun y : ℝ ↦ -k * y - k ^ 2 / 4) := by
  refine isWassersteinLipschitzDualFeasible_def.2 ⟨⟨‖k‖₊, ?_⟩, ⟨‖k‖₊, ?_⟩, fun x y ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : (-k * y₁ - k ^ 2 / 4) - (-k * y₂ - k ^ 2 / 4) = -(k * (y₁ - y₂)) := by ring
    rw [hsub, abs_neg, abs_mul, coe_nnNorm, Real.norm_eq_abs]
  · rw [Real.rpow_two, Real.dist_eq, sq_abs]
    nlinarith [sq_nonneg (x - y - k / 2)]

/-- Unit-slope specialization (`k = 1`): `(x ↦ x, y ↦ -y - 1 / 4)` is `2`-Wasserstein Lipschitz
dual feasible on `ℝ`. -/
theorem isWassersteinLipschitzDualFeasible_id_quadratic :
    IsWassersteinLipschitzDualFeasible 2 (fun x : ℝ ↦ x) (fun y : ℝ ↦ -y - 1 / 4) := by
  simpa using isWassersteinLipschitzDualFeasible_linear_quadratic 1

/-- Every linear quadratic Kantorovich pair yields the explicit mean-difference lower bound
`k * (∫ x, x ∂μ - ∫ y, y ∂ν) - k ^ 2 / 4 ≤ (W_2(μ, ν) ^ 2).toReal` on `ℝ`. -/
theorem linear_mean_sub_le_wassersteinEDist_two_sq_toReal
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) (k : ℝ) :
    k * (∫ x, x ∂μ - ∫ y, y ∂ν) - k ^ 2 / 4 ≤
      (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal := by
  have hfeas := isWassersteinLipschitzDualFeasible_linear_quadratic k
  have hidμ : Integrable (fun x : ℝ ↦ x) μ :=
    integrable_of_lipschitzWith_of_hasFiniteMoment (p := 2) (by norm_num) hμ LipschitzWith.id
  have hidν : Integrable (fun y : ℝ ↦ y) ν :=
    integrable_of_lipschitzWith_of_hasFiniteMoment (p := 2) (by norm_num) hν LipschitzWith.id
  have hlub := isLUB_kantorovichDualValue_lipschitz_wasserstein (p := 2)
    (by norm_num) ENNReal.ofNat_ne_top hμ hν
  have hmem : TauCeti.kantorovichDualValue μ ν
      (fun x : ℝ ↦ k * x) (fun y : ℝ ↦ -k * y - k ^ 2 / 4)
      ∈ {r : ℝ | ∃ f g : ℝ → ℝ, IsWassersteinLipschitzDualFeasible (2 : ℝ≥0∞).toReal f g ∧
        TauCeti.kantorovichDualValue μ ν f g = r} :=
    ⟨fun x ↦ k * x, fun y ↦ -k * y - k ^ 2 / 4, by simpa using hfeas, rfl⟩
  have hle := hlub.1 hmem
  simp only [ENNReal.toReal_ofNat] at hle
  have hval : TauCeti.kantorovichDualValue μ ν
      (fun x : ℝ ↦ k * x) (fun y : ℝ ↦ -k * y - k ^ 2 / 4) =
      k * (∫ x, x ∂μ - ∫ y, y ∂ν) - k ^ 2 / 4 := by
    rw [TauCeti.kantorovichDualValue_def, integral_const_mul,
      integral_sub (hidν.const_mul (-k)) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  linarith

/-- **Mean-difference lower bound for `W_2^2` on `ℝ`.**
Optimizing the linear quadratic potential slope at `k = 2 * (∫ x ∂μ - ∫ y ∂ν)` gives
`(∫ x ∂μ - ∫ y ∂ν) ^ 2 ≤ (W_2(μ, ν) ^ 2).toReal`. -/
theorem mean_sub_sq_le_wassersteinEDist_two_sq_toReal
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    (∫ x, x ∂μ - ∫ y, y ∂ν) ^ 2 ≤ (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal := by
  have h := linear_mean_sub_le_wassersteinEDist_two_sq_toReal hμ hν
    (2 * (∫ x, x ∂μ - ∫ y, y ∂ν))
  linarith

/-- **Positive attainment witness (Dirac laws).**
For any `a, b : ℝ`, the linear quadratic pair with slope `k = 2 * (a - b)` attains the exact
squared `2`-Wasserstein distance `W_2(δ_a, δ_b)^2 = (a - b)^2`. -/
theorem dirac_linear_quadratic_attains_wassersteinEDist_two_sq (a b : ℝ) :
    TauCeti.kantorovichDualValue (Measure.dirac a) (Measure.dirac b)
        (fun x : ℝ ↦ 2 * (a - b) * x)
        (fun y : ℝ ↦ -(2 * (a - b)) * y - (2 * (a - b)) ^ 2 / 4) =
      (TauCeti.wassersteinEDist 2 (Measure.dirac a) (Measure.dirac b) ^ (2 : ℝ)).toReal ∧
    (TauCeti.wassersteinEDist 2 (Measure.dirac a) (Measure.dirac b) ^ (2 : ℝ)).toReal =
      (a - b) ^ 2 := by
  have hW : (TauCeti.wassersteinEDist 2 (Measure.dirac a) (Measure.dirac b) ^ (2 : ℝ)).toReal =
      (a - b) ^ 2 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_two, sq_abs]
  refine ⟨?_, hW⟩
  rw [hW, TauCeti.kantorovichDualValue_def, integral_dirac, integral_dirac]
  ring

/-- **Negative witness 1 (strict duality gap for linear potentials).**
For the symmetric Rademacher mixture `μ = (1/2) δ_{-1} + (1/2) δ_1` and `ν = δ_0`, both measures
have finite second moment and zero mean, `W_2(μ, ν)^2 = 1`, yet every linear quadratic pair
`(k x, -k y - k^2 / 4)` has dual value `-k^2 / 4 ≤ 0 < 1`. -/
theorem exists_linear_quadratic_strict_duality_gap :
    ∃ (μ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      TauCeti.HasFiniteMoment 2 μ ∧ TauCeti.HasFiniteMoment 2 ν ∧
      (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal = 1 ∧
      ∀ k : ℝ,
        TauCeti.kantorovichDualValue μ ν (fun x : ℝ ↦ k * x) (fun y : ℝ ↦ -k * y - k ^ 2 / 4) =
          -k ^ 2 / 4 ∧
        TauCeti.kantorovichDualValue μ ν (fun x : ℝ ↦ k * x) (fun y : ℝ ↦ -k * y - k ^ 2 / 4) <
          (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let ν : Measure ℝ := Measure.dirac (0 : ℝ)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hfin1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    Measure.smul_finite _ (by simp)
  have hfin2 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    Measure.smul_finite _ (by simp)
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ :=
    ((TauCeti.hasFiniteMoment_dirac 2 (-1 : ℝ)).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 (1 : ℝ)).smul_measure (by simp))
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := TauCeti.hasFiniteMoment_dirac 2 (0 : ℝ)
  have hW : (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal = 1 := by
    have hpow : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) = 1 := by
      rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
      have hm : AEMeasurable (fun x : ℝ ↦ edist x (0 : ℝ)) μ :=
        measurable_edist_left.aemeasurable
      have heq :=
        TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) (p := 2) two_ne_zero ENNReal.ofNat_ne_top hm
      simp only [ENNReal.toReal_ofNat] at heq
      rw [heq]
      simp only [μ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        edist_dist, Real.dist_eq, sub_zero, abs_neg, abs_one, ENNReal.ofReal_one, ENNReal.one_rpow,
        mul_one]
      exact ENNReal.inv_two_add_inv_two
    rw [hpow, ENNReal.toReal_one]
  refine ⟨μ, ν, hμ_prob, hν_prob, hμ_mom, hν_mom, hW, fun k ↦ ?_⟩
  have hval : TauCeti.kantorovichDualValue μ ν (fun x : ℝ ↦ k * x)
      (fun y : ℝ ↦ -k * y - k ^ 2 / 4) = -k ^ 2 / 4 := by
    rw [TauCeti.kantorovichDualValue_def, integral_dirac]
    have hμ_int : ∫ x, k * x ∂μ = 0 := by
      have hi1 : Integrable (fun x : ℝ ↦ k * x) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      have hi2 : Integrable (fun x : ℝ ↦ k * x) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      norm_num
    rw [hμ_int]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, hW]
  nlinarith [sq_nonneg k]

/-- **Negative witness 2 (infeasibility without quadratic offset).**
The unshifted linear pair `(x ↦ x, y ↦ -y)` is not `2`-Wasserstein Lipschitz dual feasible on `ℝ`
(it violates `x + (-y) ≤ (x - y)^2` at `(x, y) = (1/2, 0)`). -/
theorem not_isWassersteinLipschitzDualFeasible_linear_unshifted :
    ¬ IsWassersteinLipschitzDualFeasible 2 (fun x : ℝ ↦ x) (fun y : ℝ ↦ -y) := by
  intro h
  have hpt := (isWassersteinLipschitzDualFeasible_def.1 h).2.2 (1 / 2 : ℝ) 0
  rw [Real.rpow_two, Real.dist_eq] at hpt
  norm_num at hpt

end QuadraticLinearPotentials

end MeasureTheory
