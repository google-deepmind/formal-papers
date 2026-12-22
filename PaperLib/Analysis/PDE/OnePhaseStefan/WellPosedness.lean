/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.MaximumPrinciple
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.PDE.OnePhaseStefan.MonotoneUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Global Classical Well-Posedness for the One-Phase Stefan Problem

This module establishes the canonical Cannon–Fasano–Primicerio global classical existence and
uniqueness theorem for the one-dimensional one-phase Stefan free-boundary problem on $[0, \infty)$
under $C^1([0, s_0])$ compatible superheated initial profiles and piecewise continuous bounded
nonnegative boundary fluxes, derives its qualitative consequences and canonical solution selectors,
and records base cases and hypothesis-sharpness witnesses under standard Lean axioms:

1. **Global classical well-posedness theorem**:
   `PDE.cannon_fasano_primicerio_onePhaseStefan_wellPosed` (Cannon 1984, Ch. 17, Thms. 17.3.1 &
   17.4.1; Fasano–Primicerio 1977; Friedman 1964, Ch. 8; Gupta 2017, Ch. 3–4).
2. **Coherent canonical selectors (under standard Lean axioms)**:
   `PDE.onePhaseStefanTemp` and `PDE.onePhaseStefanInterface` select a compatible pair `(T, s)`
   from a single witness choice whenever a classical solution exists, defaulting to
   `(fun _ _ ↦ Tm, fun _ ↦ s₀)` otherwise.
3. **Qualitative well-posedness and selector consequences**:
   `PDE.exists_isOnePhaseStefanSolution_with_bounds`,
   `PDE.exists_isOnePhaseStefanSolution_of_continuousOn`,
   `PDE.isOnePhaseStefanSolution_onePhaseStefan`, and `PDE.onePhaseStefan_unique`.
4. **Explicit base cases and sharpness counterexamples**:
   `PDE.exists_unique_isOnePhaseStefanSolution_stationary` proves global existence and
   physical-domain uniqueness directly for $(T_0 \equiv T_{\mathrm{m}}, q \equiv 0)$;
   `PDE.isOnePhaseStefanSolution_onePhaseStefan_travelingWave` instantiates the selectors on
   speed-$c$ traveling waves ($c \ge 0$); and
   `PDE.not_exists_nonneg_isOnePhaseStefanSolution_of_neg_flux` (alongside
   `PDE.not_exists_isOnePhaseStefanSolution_of_ne` in `Defs`) establish sharpness of $q \ge 0$ and
   $T_0(s_0) = T_{\mathrm{m}}$.

## Main declarations

- `PDE.cannon_fasano_primicerio_onePhaseStefan_wellPosed`: canonical global classical existence and
  physical-domain uniqueness theorem.
- `PDE.onePhaseStefanTemp`, `PDE.onePhaseStefanInterface`: coherent canonical temperature and
  interface selectors.
- `PDE.exists_isOnePhaseStefanSolution_with_bounds`,
  `PDE.exists_isOnePhaseStefanSolution_of_continuousOn`: well-posedness with positivity, interface
  monotonicity, enthalpy balance, and linear interface bounds.
- `PDE.isOnePhaseStefanSolution_onePhaseStefan`, `PDE.onePhaseStefan_unique`: specification and
  uniqueness for the canonical selectors.
- `PDE.exists_unique_isOnePhaseStefanSolution_stationary`,
  `PDE.isOnePhaseStefanSolution_onePhaseStefan_travelingWave`,
  `PDE.not_exists_nonneg_isOnePhaseStefanSolution_of_neg_flux`: explicit base cases and
  hypothesis-sharpness witnesses.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PDE

open Filter MeasureTheory Set

/-! ### Section 1: Canonical global well-posedness theorem -/

section MainTheorem

/-- **Cannon–Fasano–Primicerio global classical existence and uniqueness for the one-dimensional
one-phase Stefan problem** (; J. R. Cannon, *The
One-Dimensional Heat Equation*, Ch. 17, Thms. 17.3.1 & 17.4.1, 1984; A. Fasano and M. Primicerio,
*J. Math. Anal. Appl.* 57, 694–723, 1977; A. Friedman, *Partial Differential Equations of
Parabolic Type*, Ch. 8, 1964; S. C. Gupta, *The Classical Stefan Problem*, Ch. 3–4, 2017):
for $\alpha > 0$, $\beta > 0$, $k > 0$, $s_0 > 0$, compatible superheated initial data
$T_0 \in C^1([0, s_0])$ ($T_0 \ge T_{\mathrm{m}}$, $T_0(s_0) = T_{\mathrm{m}}$), and piecewise
continuous bounded nonnegative boundary heat flux $q$ on $[0, \infty)$, there exists a global
classical solution $(T, s)$ on $[0, \infty)$, unique on $[0, \infty)$ and $\overline{\Omega}_s$. -/
theorem cannon_fasano_primicerio_onePhaseStefan_wellPosed
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B) :
    (∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) ∧
    (∀ (T₁ : ℝ → ℝ → ℝ) (s₁ : ℝ → ℝ) (T₂ : ℝ → ℝ → ℝ) (s₂ : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T₁ s₁ →
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T₂ s₂ →
      Set.EqOn s₁ s₂ (Set.Ici 0) ∧
        ∀ t ≥ 0, Set.EqOn (fun x ↦ T₁ x t) (fun x ↦ T₂ x t) (Set.Icc 0 (s₁ t))) :=
  PaperLib.PDE.exists_unique_isOnePhaseStefanSolution
    hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc hq_pc hq_nn hq_bdd

end MainTheorem

/-! ### Section 2: Coherent canonical selectors and base/sharpness results -/

section SelectorsAndStandardAxiomBenchmarks

/-- Canonical temperature selector for the one-phase Stefan problem, coherently paired with
`onePhaseStefanInterface` via a single pair witness when a classical solution exists and defaulting
to the constant melting temperature $T_{\mathrm{m}}$ otherwise. -/
@[expose]
noncomputable def onePhaseStefanTemp (α β k Tm s₀ : ℝ) (T₀ q : ℝ → ℝ) : ℝ → ℝ → ℝ := by
  classical
  exact if h : ∃ p : (ℝ → ℝ → ℝ) × (ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q p.1 p.2
    then (Classical.choose h).1
    else fun _ _ ↦ Tm

theorem onePhaseStefanTemp_def (α β k Tm s₀ : ℝ) (T₀ q : ℝ → ℝ) :
    onePhaseStefanTemp α β k Tm s₀ T₀ q = by
      classical
      exact if h : ∃ p : (ℝ → ℝ → ℝ) × (ℝ → ℝ),
          IsOnePhaseStefanSolution α β k Tm s₀ T₀ q p.1 p.2
        then (Classical.choose h).1
        else fun _ _ ↦ Tm := rfl

/-- Canonical interface selector for the one-phase Stefan problem, coherently paired with
`onePhaseStefanTemp` via the same pair witness when a classical solution exists and defaulting to
the constant initial position $s_0$ otherwise. -/
@[expose]
noncomputable def onePhaseStefanInterface (α β k Tm s₀ : ℝ) (T₀ q : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : ∃ p : (ℝ → ℝ → ℝ) × (ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q p.1 p.2
    then (Classical.choose h).2
    else fun _ ↦ s₀

theorem onePhaseStefanInterface_def (α β k Tm s₀ : ℝ) (T₀ q : ℝ → ℝ) :
    onePhaseStefanInterface α β k Tm s₀ T₀ q = by
      classical
      exact if h : ∃ p : (ℝ → ℝ → ℝ) × (ℝ → ℝ),
          IsOnePhaseStefanSolution α β k Tm s₀ T₀ q p.1 p.2
        then (Classical.choose h).2
        else fun _ ↦ s₀ := rfl

/-- Coherent selector transfer (under standard Lean axioms): whenever any classical solution exists,
`(onePhaseStefanTemp α β k Tm s₀ T₀ q, onePhaseStefanInterface α β k Tm s₀ T₀ q)` is a classical
solution. -/
theorem isOnePhaseStefanSolution_onePhaseStefan_of_exists {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ}
    (hex : ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ), IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) :
    IsOnePhaseStefanSolution α β k Tm s₀ T₀ q
      (onePhaseStefanTemp α β k Tm s₀ T₀ q)
      (onePhaseStefanInterface α β k Tm s₀ T₀ q) := by
  classical
  have hp : ∃ p : (ℝ → ℝ → ℝ) × (ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q p.1 p.2 := by
    rcases hex with ⟨T, s, hsol⟩
    exact ⟨(T, s), hsol⟩
  rw [onePhaseStefanTemp_def, onePhaseStefanInterface_def]
  simp only [hp, ↓reduceDIte]
  exact Classical.choose_spec hp

/-- **Unconditional stationary base case**: for $\alpha > 0$, $\beta > 0$, $k > 0$, $s_0 > 0$, and
$(T_0 \equiv T_{\mathrm{m}}, q \equiv 0)$, both global classical existence and physical-domain
uniqueness hold directly. -/
theorem exists_unique_isOnePhaseStefanSolution_stationary {α β k Tm s₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀) :
    (∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ (fun _ ↦ Tm) 0 T s) ∧
    (∀ (T₁ : ℝ → ℝ → ℝ) (s₁ : ℝ → ℝ) (T₂ : ℝ → ℝ → ℝ) (s₂ : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ (fun _ ↦ Tm) 0 T₁ s₁ →
      IsOnePhaseStefanSolution α β k Tm s₀ (fun _ ↦ Tm) 0 T₂ s₂ →
      Set.EqOn s₁ s₂ (Set.Ici 0) ∧
        ∀ t ≥ 0, Set.EqOn (fun x ↦ T₁ x t) (fun x ↦ T₂ x t) (Set.Icc 0 (s₁ t))) := by
  refine ⟨⟨fun _ _ ↦ Tm, fun _ ↦ s₀, isOnePhaseStefanSolution_stationary α β k Tm hs₀⟩, ?_⟩
  intro T₁ s₁ T₂ s₂ h₁ h₂
  obtain ⟨hs₁, hT₁⟩ := eq_stationary_of_zero_flux hα hβ hk hs₀ h₁
  obtain ⟨hs₂, hT₂⟩ := eq_stationary_of_zero_flux hα hβ hk hs₀ h₂
  refine ⟨fun t ht ↦ (hs₁ t ht).trans (hs₂ t ht).symm, fun t ht x hx ↦ ?_⟩
  rw [hs₁ t ht] at hx
  exact (hT₁ t ht x hx).trans (hT₂ t ht x hx).symm

/-- **Unconditional traveling-wave selector instantiation** (under standard Lean axioms): for
$\alpha > 0$, $\beta > 0$, $s_0 > 0$, and $c \ge 0$, `onePhaseStefanTemp` and
`onePhaseStefanInterface` yield a classical solution for the speed-$c$ traveling-wave data. -/
theorem isOnePhaseStefanSolution_onePhaseStefan_travelingWave {α β : ℝ} (k Tm : ℝ) {s₀ c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs₀ : 0 < s₀) (hc : 0 ≤ c) :
    IsOnePhaseStefanSolution α β k Tm s₀
      (fun x ↦ stefanTravelingWaveTemp α β Tm s₀ c x 0)
      (stefanTravelingWaveFlux α β k s₀ c)
      (onePhaseStefanTemp α β k Tm s₀ (fun x ↦ stefanTravelingWaveTemp α β Tm s₀ c x 0)
        (stefanTravelingWaveFlux α β k s₀ c))
      (onePhaseStefanInterface α β k Tm s₀ (fun x ↦ stefanTravelingWaveTemp α β Tm s₀ c x 0)
        (stefanTravelingWaveFlux α β k s₀ c)) :=
  isOnePhaseStefanSolution_onePhaseStefan_of_exists
    ⟨_, _, isOnePhaseStefanSolution_travelingWave k Tm hα hβ hs₀ hc⟩

/-- **Flux-nonnegativity sharpness** (under standard Lean axioms): even when all other hypotheses of
`cannon_fasano_primicerio_onePhaseStefan_wellPosed` hold ($T_0 \equiv T_{\mathrm{m}} \in
C^1([0, s_0])$, $T_0(s_0) = T_{\mathrm{m}}$, and $q \equiv -1$ smooth and bounded above by $0$),
omitting $q \ge 0$ precludes the existence of any nonnegative global classical solution
($T \ge T_{\mathrm{m}}$). -/
theorem not_exists_nonneg_isOnePhaseStefanSolution_of_neg_flux {α β k Tm s₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀) :
    ContDiffOn ℝ 1 (fun _ : ℝ ↦ Tm) (Set.Icc 0 s₀) ∧
    IsPiecewiseContinuousOnIci (fun _ : ℝ ↦ (-1 : ℝ)) ∧
    (∃ B : ℝ, ∀ t ≥ 0, (-1 : ℝ) ≤ B) ∧
    ¬ ∃ T s, IsOnePhaseStefanSolution α β k Tm s₀ (fun _ ↦ Tm) (fun _ ↦ -1) T s ∧
      ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t :=
  ⟨contDiffOn_const, isPiecewiseContinuousOnIci_const (-1), ⟨0, fun _ _ ↦ by norm_num⟩,
    not_temp_ge_of_const_neg_flux hα hβ hk hs₀⟩

end SelectorsAndStandardAxiomBenchmarks

/-! ### Section 3: Qualitative well-posedness and selector consequences -/

section WellPosednessCorollaries

/-- Global classical existence projection of
`cannon_fasano_primicerio_onePhaseStefan_wellPosed`. -/
theorem exists_isOnePhaseStefanSolution
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s :=
  (cannon_fasano_primicerio_onePhaseStefan_wellPosed hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc
    hq_pc hq_nn hq_bdd).1

/-- Physical-domain uniqueness projection of
`cannon_fasano_primicerio_onePhaseStefan_wellPosed`. -/
theorem isOnePhaseStefanSolution_unique
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ} {T₁ T₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B)
    (hsol₁ : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T₁ s₁)
    (hsol₂ : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T₂ s₂) :
    Set.EqOn s₁ s₂ (Set.Ici 0) ∧
      ∀ t ≥ 0, Set.EqOn (fun x ↦ T₁ x t) (fun x ↦ T₂ x t) (Set.Icc 0 (s₁ t)) :=
  (cannon_fasano_primicerio_onePhaseStefan_wellPosed hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc
    hq_pc hq_nn hq_bdd).2 T₁ s₁ T₂ s₂ hsol₁ hsol₂

/-- Global classical existence and physical-domain uniqueness combined with the parabolic minimum
principle, interface monotonicity, and global integral enthalpy balance. -/
theorem exists_isOnePhaseStefanSolution_with_bounds
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s ∧
      (∀ (T' : ℝ → ℝ → ℝ) (s' : ℝ → ℝ),
        IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T' s' →
        Set.EqOn s' s (Set.Ici 0) ∧
          ∀ t ≥ 0, Set.EqOn (fun x ↦ T' x t) (fun x ↦ T x t) (Set.Icc 0 (s t))) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) ∧
      (∀ t ≥ 0, 0 ≤ derivWithin s (Set.Ici 0) t) ∧
      MonotoneOn s (Set.Ici 0) ∧
      (∀ t ≥ 0, s₀ ≤ s t) ∧
      (∀ t ≥ 0, stefanTotalEnthalpy α β k Tm T s t - stefanTotalEnthalpy α β k Tm T s 0 =
        ∫ τ in (0 : ℝ)..t, q τ) := by
  obtain ⟨⟨T, s, hsol⟩, huniq⟩ := cannon_fasano_primicerio_onePhaseStefan_wellPosed
    hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc hq_pc hq_nn hq_bdd
  refine ⟨T, s, hsol, ?_,
    hsol.le_temp_of_nonneg_flux hα hk hT₀_ge hq_pc hq_nn,
    fun t ht ↦ hsol.derivWithin_s_nonneg hα hβ hk hT₀_ge hq_pc hq_nn ht,
    hsol.monotoneOn_s hα hβ hk hT₀_ge hq_pc hq_nn,
    fun t ht ↦ hsol.le_s hα hβ hk hT₀_ge hq_pc hq_nn ht,
    fun t ht ↦ hsol.stefanTotalEnthalpy_sub_zero_eq_integral hα hβ hk hq_pc ht⟩
  intro T' s' hsol'
  obtain ⟨hs_eq, hT_eq⟩ := huniq T s T' s' hsol hsol'
  exact ⟨hs_eq.symm, fun t ht ↦ (hT_eq t ht).symm⟩

/-- **Well-posedness, positivity, differential enthalpy balance, and linear interface bounds for
continuous bounded nonnegative fluxes**: when
$q$ is continuous on $[0, \infty)$ with $0 \le q(t) \le Q$, the unique classical solution satisfies
$\dot{H}(t) = q(t)$ within $[0, \infty)$ and the global two-sided interface bound
$s_0 \le s(t) \le s_0 + \frac{\beta}{\alpha}\int_0^{s_0}(T_0(x) - T_{\mathrm{m}})\,\mathrm{d}x +
\frac{\beta Q}{k}\,t$. -/
theorem exists_isOnePhaseStefanSolution_of_continuousOn
    {α β k Tm s₀ Q : ℝ} {T₀ q : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_cont : ContinuousOn q (Set.Ici 0))
    (hq_bounds : ∀ t ≥ 0, 0 ≤ q t ∧ q t ≤ Q) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s ∧
      (∀ (T' : ℝ → ℝ → ℝ) (s' : ℝ → ℝ),
        IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T' s' →
        Set.EqOn s' s (Set.Ici 0) ∧
          ∀ t ≥ 0, Set.EqOn (fun x ↦ T' x t) (fun x ↦ T x t) (Set.Icc 0 (s t))) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) ∧
      (∀ t ≥ 0, 0 ≤ derivWithin s (Set.Ici 0) t) ∧
      MonotoneOn s (Set.Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt (stefanTotalEnthalpy α β k Tm T s) (q t) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, stefanTotalEnthalpy α β k Tm T s t - stefanTotalEnthalpy α β k Tm T s 0 =
        ∫ τ in (0 : ℝ)..t, q τ) ∧
      (∀ t ≥ 0, s₀ ≤ s t ∧
        s t ≤ s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (β * Q / k) * t) := by
  have hq_pc : IsPiecewiseContinuousOnIci q := IsPiecewiseContinuousOnIci.of_continuousOn hq_cont
  have hq_nn : ∀ t ≥ 0, 0 ≤ q t := fun t ht ↦ (hq_bounds t ht).1
  have hq_le : ∀ t ≥ 0, q t ≤ Q := fun t ht ↦ (hq_bounds t ht).2
  obtain ⟨T, s, hsol, huniq, hT_ge, hs'_nn, hs_mono, hs_ge, hH_bal⟩ :=
    exists_isOnePhaseStefanSolution_with_bounds hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc
      hq_pc hq_nn ⟨Q, hq_le⟩
  exact ⟨T, s, hsol, huniq, hT_ge, hs'_nn, hs_mono,
    fun t ht ↦ hsol.hasDerivWithinAt_stefanTotalEnthalpy hα hβ hk hq_cont ht,
    hH_bal, fun t ht ↦ ⟨hs_ge t ht,
      hsol.s_le_linear_of_flux_le hα hβ hk hq_pc hT_ge hq_le ht⟩⟩

/-- Canonical selector specification (`_spec`): under the Cannon–Fasano–Primicerio hypotheses,
`(onePhaseStefanTemp α β k Tm s₀ T₀ q, onePhaseStefanInterface α β k Tm s₀ T₀ q)` is a classical
solution satisfying positivity, interface monotonicity, and global enthalpy conservation. -/
theorem isOnePhaseStefanSolution_onePhaseStefan
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B) :
    let T := onePhaseStefanTemp α β k Tm s₀ T₀ q
    let s := onePhaseStefanInterface α β k Tm s₀ T₀ q
    IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) ∧
      (∀ t ≥ 0, 0 ≤ derivWithin s (Set.Ici 0) t) ∧
      MonotoneOn s (Set.Ici 0) ∧
      (∀ t ≥ 0, s₀ ≤ s t) ∧
      (∀ t ≥ 0, stefanTotalEnthalpy α β k Tm T s t - stefanTotalEnthalpy α β k Tm T s 0 =
        ∫ τ in (0 : ℝ)..t, q τ) := by
  have hsol := isOnePhaseStefanSolution_onePhaseStefan_of_exists
    (exists_isOnePhaseStefanSolution hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc hq_pc hq_nn hq_bdd)
  exact ⟨hsol,
    hsol.le_temp_of_nonneg_flux hα hk hT₀_ge hq_pc hq_nn,
    fun t ht ↦ hsol.derivWithin_s_nonneg hα hβ hk hT₀_ge hq_pc hq_nn ht,
    hsol.monotoneOn_s hα hβ hk hT₀_ge hq_pc hq_nn,
    fun t ht ↦ hsol.le_s hα hβ hk hT₀_ge hq_pc hq_nn ht,
    fun t ht ↦ hsol.stefanTotalEnthalpy_sub_zero_eq_integral hα hβ hk hq_pc ht⟩

/-- Canonical selector uniqueness (`_unique`): under the Cannon–Fasano–Primicerio hypotheses, every
classical solution `(T, s)` agrees with `onePhaseStefanInterface` on $[0, \infty)$ and with
`onePhaseStefanTemp` on `stefanClosedDomain s`. -/
theorem onePhaseStefan_unique
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) :
    Set.EqOn s (onePhaseStefanInterface α β k Tm s₀ T₀ q) (Set.Ici 0) ∧
      ∀ t ≥ 0, Set.EqOn (fun x ↦ T x t)
        (fun x ↦ onePhaseStefanTemp α β k Tm s₀ T₀ q x t) (Set.Icc 0 (s t)) :=
  isOnePhaseStefanSolution_unique hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc hq_pc hq_nn hq_bdd hsol
    (isOnePhaseStefanSolution_onePhaseStefan_of_exists ⟨T, s, hsol⟩)

end WellPosednessCorollaries

end PDE
