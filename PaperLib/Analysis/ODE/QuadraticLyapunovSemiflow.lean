module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Dynamics.Semigroup.Defs
public import PaperLib.Dynamics.Semigroup.GlobalAttractor
public import PaperLib.Dynamics.Semigroup.OmegaLimit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Global Forward Semiflows and Compact Global Attractors for Quadratic Lyapunov ODEs

Global forward well-posedness, continuous dynamical semigroup structure, explicit absorbing ball,
and existence of a unique compact global attractor for autonomous ordinary differential equations
$\dot{x} = v(x)$ on finite-dimensional real normed spaces equipped with a quadratically coercive
Lyapunov function:

1. **Right-derivative scalar Grönwall decay**: `ODE.gronwall_decay_of_hasDerivWithinAt` bounds
   continuous scalar functions satisfying $E'(t) + \mu E(t) \le C$ on $[t_0, T)$ by
   $E(t) \le e^{-\mu(t - t_0)} E(t_0) + C / \mu$.
2. **Dissipative autonomous ODE structure and global semiflow**: `ODE.DissipativeAutonomousODE`
   bundles a vector field $v : E \to E$ that is Lipschitz on every closed ball together with a
   continuous quadratic Lyapunov energy $V : E \to \mathbb{R}$ satisfying
   $c_{\mathrm{low}}\|x\|^2 \le V(x) \le c_{\mathrm{high}}\|x\|^2$ and
   $\dot{V}(x) + \mu V(x) \le C$. Combining a priori energy confinement with Picard--Lindelöf
   local existence yields the global forward semiflow `ODE.DissipativeAutonomousODE.sol`,
   uniqueness (`ODE.DissipativeAutonomousODE.eqOn_Ici_of_isGlobalForwardODESol`), and
   `PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`.
3. **Absorbing ball and compact global attractor**:
   `ODE.DissipativeAutonomousODE.absorbingBall`, `ODE.DissipativeAutonomousODE.absorptionTime`,
   `ODE.DissipativeAutonomousODE.isUltimatelyDissipative_sol`,
   `ODE.DissipativeAutonomousODE.isAsymptoticallySmooth_sol`, and
   `ODE.DissipativeAutonomousODE.isCompactGlobalAttractor_omegaLimit` establish that the
   $\omega$-limit set of the absorbing ball is a compact global attractor.
4. **Non-vacuity witness**: `ODE.linearDampingODE` and
   `ODE.isCompactGlobalAttractor_linearDamping` instantiate the framework for $\dot{x} = -x$ on
   $\mathbb{R}$ with $V(x) = x^2$.

## References

* Yuncheng You, *Approximate Synchronization of Memristive Hopfield Neural Networks*,
  arXiv:2506.23279 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open Filter Metric Real Set
open scoped NNReal Topology

/-! ## 1. Right-Derivative Scalar Grönwall Decay -/

/-- If a continuous scalar function $E : [t_0, T] \to \mathbb{R}$ has right derivative $E'(t)$ on
$[t_0, T)$ satisfying $E'(t) + \mu E(t) \le C$ with $\mu > 0$ and $C \ge 0$, then
$E(t) \le e^{-\mu(t - t_0)} E(t_0) + C / \mu$ for all $t \in [t_0, T]$. -/
theorem gronwall_decay_of_hasDerivWithinAt {E E' : ℝ → ℝ} {μ C t₀ T : ℝ}
    (hμ : 0 < μ) (hC : 0 ≤ C) (_ht₀T : t₀ ≤ T)
    (hcont : ContinuousOn E (Set.Icc t₀ T))
    (hderiv : ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt E (E' t) (Set.Ici t) t)
    (hineq : ∀ t ∈ Set.Ico t₀ T, E' t + μ * E t ≤ C) :
    ∀ t ∈ Set.Icc t₀ T, E t ≤ Real.exp (-μ * (t - t₀)) * E t₀ + C / μ := by
  intro t ht
  have hgb := le_gronwallBound_of_liminf_deriv_right_le (f' := E') (K := -μ) (ε := C) hcont
    (fun s hs _r hr ↦ by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv s hs)).mono_left
        (nhdsWithin_mono (s := Set.Ioi s) s fun z (hz : z ∈ Set.Ioi s) ↦ ⟨hz.le, hz.ne'⟩)
      simpa only [slope_def_field, smul_eq_mul, div_eq_inv_mul] using
        (hsl.eventually (Iio_mem_nhds hr)).frequently)
    le_rfl (fun s hs ↦ by linarith [hineq s hs]) t ht
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hμ.ne')] at hgb
  have hnonneg : 0 ≤ (C / μ) * Real.exp (-μ * (t - t₀)) :=
    mul_nonneg (div_nonneg hC hμ.le) (Real.exp_pos _).le
  have heq : E t₀ * Real.exp (-μ * (t - t₀)) + C / (-μ) * (Real.exp (-μ * (t - t₀)) - 1) =
      Real.exp (-μ * (t - t₀)) * E t₀ + C / μ - (C / μ) * Real.exp (-μ * (t - t₀)) := by
    rw [div_neg]
    ring
  linarith

/-! ## 2. Dissipative Autonomous ODE Package and Global Semiflow -/

/-- Autonomous ODE $\dot{x} = v(x)$ on a finite-dimensional real normed space $E$ whose vector
field is Lipschitz on every closed ball and admits a continuous quadratic Lyapunov energy $V(x)$
satisfying $c_{\mathrm{low}} \|x\|^2 \le V(x) \le c_{\mathrm{high}} \|x\|^2$ and
$\dot{V}(x) + \mu V(x) \le C$. -/
structure DissipativeAutonomousODE (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
  /-- Autonomous vector field $v : E \to E$. -/
  v : E → E
  /-- Local Lipschitz continuity of $v$ on every closed ball `Metric.closedBall 0 R`. -/
  lipschitzOn_closedBall :
    ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K v (Metric.closedBall 0 R)
  /-- Lyapunov energy functional $V : E \to \mathbb{R}$. -/
  energy : E → ℝ
  /-- Continuity of $V$. -/
  continuous_energy : Continuous energy
  /-- Orbital derivative $\dot{V}(x)$ along $v$. -/
  energyDeriv : E → ℝ
  /-- Lower quadratic comparison constant $c_{\mathrm{low}} > 0$. -/
  cLow : ℝ
  /-- Upper quadratic comparison constant $c_{\mathrm{high}} > 0$. -/
  cHigh : ℝ
  /-- Exponential dissipation rate $\mu > 0$. -/
  μ : ℝ
  /-- Source bound $C \ge 0$. -/
  C : ℝ
  /-- Positivity of $c_{\mathrm{low}}$. -/
  cLow_pos : 0 < cLow
  /-- Positivity of $c_{\mathrm{high}}$. -/
  cHigh_pos : 0 < cHigh
  /-- Positivity of $\mu$. -/
  μ_pos : 0 < μ
  /-- Nonnegativity of $C$. -/
  C_nonneg : 0 ≤ C
  /-- Lower quadratic bound $c_{\mathrm{low}} \|x\|^2 \le V(x)$. -/
  cLow_mul_norm_sq_le : ∀ x : E, cLow * ‖x‖ ^ 2 ≤ energy x
  /-- Upper quadratic bound $V(x) \le c_{\mathrm{high}} \|x\|^2$. -/
  energy_le_cHigh_mul_norm_sq : ∀ x : E, energy x ≤ cHigh * ‖x‖ ^ 2
  /-- Chain rule for $V$ along any right-differentiable integral curve of $v$. -/
  hasDerivWithinAt_energy :
    ∀ {y : ℝ → E} {a b t : ℝ},
      (∀ s ∈ Set.Ico a b, HasDerivWithinAt y (v (y s)) (Set.Ici s) s) →
      t ∈ Set.Ico a b →
      HasDerivWithinAt (energy ∘ y) (energyDeriv (y t)) (Set.Ici t) t
  /-- Differential dissipation inequality $\dot{V}(x) + \mu V(x) \le C$. -/
  energyDeriv_decay : ∀ x : E, energyDeriv x + μ * energy x ≤ C

namespace DissipativeAutonomousODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (ode : DissipativeAutonomousODE E)

/-- A priori norm radius $R_{\max}(B) = \sqrt{(c_{\mathrm{high}} B^2 + C / \mu) / c_{\mathrm{low}}}$
bounding any forward trajectory starting with $\|x_0\| \le B$. -/
@[expose] noncomputable def boundRadius (B : ℝ) : ℝ :=
  Real.sqrt ((ode.cHigh * B ^ 2 + ode.C / ode.μ) / ode.cLow)

/-- Nonnegativity of `ode.boundRadius B`. -/
theorem boundRadius_nonneg (B : ℝ) : 0 ≤ ode.boundRadius B :=
  Real.sqrt_nonneg _

private theorem norm_le_boundRadius_of_energy_le {x : E} {B : ℝ}
    (hE : ode.energy x ≤ ode.cHigh * B ^ 2 + ode.C / ode.μ) :
    ‖x‖ ≤ ode.boundRadius B := by
  have h1 : ode.cLow * ‖x‖ ^ 2 ≤ ode.cHigh * B ^ 2 + ode.C / ode.μ :=
    (ode.cLow_mul_norm_sq_le x).trans hE
  have h2 : ‖x‖ ^ 2 ≤ (ode.cHigh * B ^ 2 + ode.C / ode.μ) / ode.cLow := by
    rwa [le_div_iff₀' ode.cLow_pos]
  calc ‖x‖
    _ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ ode.boundRadius B := Real.sqrt_le_sqrt h2

/-- Any forward solution on $[t_0, T]$ obeys the exponential energy decay estimate. -/
theorem energy_le_of_isSol {y : ℝ → E} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hcont : ContinuousOn y (Set.Icc t₀ T))
    (hderiv : ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt y (ode.v (y t)) (Set.Ici t) t) :
    ∀ t ∈ Set.Icc t₀ T,
      ode.energy (y t) ≤ Real.exp (-ode.μ * (t - t₀)) * ode.energy (y t₀) + ode.C / ode.μ :=
  gronwall_decay_of_hasDerivWithinAt ode.μ_pos ode.C_nonneg ht₀T
    (ode.continuous_energy.comp_continuousOn hcont)
    (fun _ ht ↦ ode.hasDerivWithinAt_energy hderiv ht)
    (fun t _ ↦ ode.energyDeriv_decay (y t))

/-- Any forward solution starting at `y 0 = x₀` with `‖x₀‖ ≤ B` stays inside
`Metric.closedBall 0 (ode.boundRadius B)`. -/
theorem mem_closedBall_boundRadius_of_isSol {y : ℝ → E} {x₀ : E} {B T : ℝ}
    (hB : 0 ≤ B) (hx₀ : ‖x₀‖ ≤ B) (hT : 0 ≤ T) (hy₀ : y 0 = x₀)
    (hcont : ContinuousOn y (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt y (ode.v (y t)) (Set.Ici t) t) :
    ∀ t ∈ Set.Icc 0 T, y t ∈ Metric.closedBall (0 : E) (ode.boundRadius B) := by
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right]
  have hE := ode.energy_le_of_isSol hT hcont hderiv t ht
  rw [hy₀] at hE
  have hexp : Real.exp (-ode.μ * (t - 0)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := ode.μ_pos
    have := ht.1
    nlinarith
  have hE₀_nonneg : 0 ≤ ode.energy x₀ :=
    le_trans (mul_nonneg ode.cLow_pos.le (sq_nonneg _)) (ode.cLow_mul_norm_sq_le x₀)
  have hE₀_le : ode.energy x₀ ≤ ode.cHigh * B ^ 2 := by
    calc ode.energy x₀
      _ ≤ ode.cHigh * ‖x₀‖ ^ 2 := ode.energy_le_cHigh_mul_norm_sq x₀
      _ ≤ ode.cHigh * B ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x₀),
          abs_of_nonneg hB])) ode.cHigh_pos.le
  have hE_bound : ode.energy (y t) ≤ ode.cHigh * B ^ 2 + ode.C / ode.μ := by
    nlinarith
  exact ode.norm_le_boundRadius_of_energy_le hE_bound

private theorem exists_step_data {R : ℝ} (hR : 0 ≤ R) :
    ∃ (K : ℝ≥0) (τ : ℝ),
      0 < τ ∧
      LipschitzOnWith K ode.v (Metric.closedBall (0 : E) (R + 1)) ∧
      ∀ (t₀ : ℝ) (z : E), z ∈ Metric.closedBall (0 : E) R →
        ∃ α : ℝ → E, α t₀ = z ∧
          ∀ t ∈ Set.Icc t₀ (t₀ + τ),
            HasDerivWithinAt α (ode.v (α t)) (Set.Icc t₀ (t₀ + τ)) t := by
  obtain ⟨K, hK⟩ := ode.lipschitzOn_closedBall (R + 1) (by positivity)
  have hcomp : IsCompact (Metric.closedBall (0 : E) (R + 1)) := isCompact_closedBall 0 (R + 1)
  have hne : (Metric.closedBall (0 : E) (R + 1)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK.continuousOn
  let L : ℝ≥0 := Real.toNNReal (max M 1)
  have hL_pos : 0 < (L : ℝ) := by
    rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right M 1))]
    exact lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let τ : ℝ := 1 / (L : ℝ)
  have hτ_pos : 0 < τ := one_div_pos.mpr hL_pos
  refine ⟨K, τ, hτ_pos, hK, fun t₀ z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hsub : Metric.closedBall z 1 ⊆ Metric.closedBall (0 : E) (R + 1) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖
      _ = ‖(w - z) + z‖ := by simp
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add hw hz
      _ = R + 1 := add_comm 1 R
  let t₀' : Set.Icc t₀ (t₀ + τ) := ⟨t₀, le_rfl, by linarith⟩
  have hpl : IsPicardLindelof (fun _ x ↦ ode.v x) t₀' z 1 0 L K :=
    { lipschitzOnWith := fun _ _ ↦ hK.mono hsub
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ w hw ↦ by
        calc ‖ode.v w‖
          _ ≤ M := hM w (hsub hw)
          _ ≤ max M 1 := le_max_left M 1
          _ = (L : ℝ) := (Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right M 1))).symm
      mul_max_le := by
        have hmax : max (t₀ + τ - t₀) (t₀ - t₀) = τ := by
          simp only [add_sub_cancel_left, sub_self, max_eq_left hτ_pos.le]
        rw [hmax]
        dsimp only [τ]
        rw [mul_one_div_cancel hL_pos.ne']
        simp }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [FiniteDimensional ℝ E] in
private theorem hasDerivWithinAt_Ici_of_Icc (f f' : ℝ → E) {a b t : ℝ} (ht : t ∈ Set.Ico a b)
    (h : HasDerivWithinAt f (f' t) (Set.Icc a b) t) :
    HasDerivWithinAt f (f' t) (Set.Ici t) t :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2)
    (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht.1)))

private theorem exists_seq_step_sol (x₀ : E) :
    ∃ (τ : ℝ) (y : ℕ → ℝ → E),
      0 < τ ∧
      ∀ n : ℕ,
        y n 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 ((n : ℝ) * τ),
          HasDerivWithinAt (y n) (ode.v (y n t)) (Set.Icc 0 ((n : ℝ) * τ)) t) ∧
        ∀ t ∈ Set.Icc 0 ((n : ℝ) * τ), y (n + 1) t = y n t := by
  obtain ⟨_, τ, hτ_pos, _, hstep⟩ := ode.exists_step_data (ode.boundRadius_nonneg ‖x₀‖)
  let P_step : ℕ → (ℝ → E) → Prop := fun n yn ↦
    yn 0 = x₀ ∧
    ∀ t ∈ Set.Icc 0 ((n : ℝ) * τ),
      HasDerivWithinAt yn (ode.v (yn t)) (Set.Icc 0 ((n : ℝ) * τ)) t
  have hzero : P_step 0 (fun _ ↦ x₀) := by
    refine ⟨rfl, fun t ht ↦ ?_⟩
    simp only [Nat.cast_zero, zero_mul, Set.Icc_self, Set.mem_singleton_iff] at ht
    subst ht
    exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp [Set.Icc_self])
  have hsucc : ∀ (n : ℕ) (yn : ℝ → E), P_step n yn →
      ∃ α : ℝ → E, P_step (n + 1) (fun t ↦ if t ≤ (n : ℝ) * τ then yn t else α t) := by
    intro n yn ⟨hyn0, hynd⟩
    have hnτ_nonneg : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ_pos.le
    have hcont_n : ContinuousOn yn (Set.Icc 0 ((n : ℝ) * τ)) :=
      fun t ht ↦ (hynd t ht).continuousWithinAt
    have hderiv_n_ici : ∀ t ∈ Set.Ico 0 ((n : ℝ) * τ),
        HasDerivWithinAt yn (ode.v (yn t)) (Set.Ici t) t :=
      fun t ht ↦ hasDerivWithinAt_Ici_of_Icc yn (fun s ↦ ode.v (yn s)) ht
        (hynd t (Set.Ico_subset_Icc_self ht))
    have hmem_end : yn ((n : ℝ) * τ) ∈
        Metric.closedBall (0 : E) (ode.boundRadius ‖x₀‖) :=
      ode.mem_closedBall_boundRadius_of_isSol (norm_nonneg x₀) le_rfl hnτ_nonneg hyn0
        hcont_n hderiv_n_ici ((n : ℝ) * τ) ⟨hnτ_nonneg, le_rfl⟩
    obtain ⟨α, hα0, hαd⟩ := hstep ((n : ℝ) * τ) (yn ((n : ℝ) * τ)) hmem_end
    let T₁ : ℝ := (n : ℝ) * τ
    let T₂ : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    have hT₂_eq : T₂ = T₁ + τ := by
      dsimp only [T₁, T₂]; push_cast; ring
    let yn' : ℝ → E := fun t ↦ if t ≤ T₁ then yn t else α t
    have hyn'_eq_left : Set.EqOn yn' yn (Set.Icc 0 T₁) := fun t ht ↦ by
      dsimp only [yn']
      split_ifs with hle
      · rfl
      · exact absurd ht.2 hle
    have hyn'_eq_right : Set.EqOn yn' α (Set.Icc T₁ T₂) := fun t ht ↦ by
      dsimp only [yn']
      split_ifs with hle
      · have heq : t = T₁ := le_antisymm hle ht.1
        rw [heq, hα0]
      · rfl
    have hunion : Set.Icc 0 T₁ ∪ Set.Icc T₁ T₂ = Set.Icc 0 T₂ :=
      Set.Icc_union_Icc_eq_Icc hnτ_nonneg (by linarith)
    refine ⟨α, (hyn'_eq_left ⟨le_rfl, hnτ_nonneg⟩).trans hyn0, fun t ht ↦ ?_⟩
    rw [← hunion] at ht ⊢
    rcases lt_trichotomy t T₁ with hlt | rfl | hgt
    · have ht0 : 0 ≤ t := ht.elim (fun h ↦ h.1) (fun h ↦ hnτ_nonneg.trans h.1)
      have hleft : HasDerivWithinAt yn' (ode.v (yn' t)) (Set.Icc 0 T₁) t := by
        rw [hyn'_eq_left ⟨ht0, hlt.le⟩]
        exact (hynd t ⟨ht0, hlt.le⟩).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hyn'_eq_left hs)
          (hyn'_eq_left ⟨ht0, hlt.le⟩)
      refine hleft.mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio T₁, Iio_mem_nhds hlt, fun s ⟨hs₁, hs₂⟩ ↦
          ⟨hs₂.elim (fun h ↦ h.1) (fun h ↦ hnτ_nonneg.trans h.1), le_of_lt hs₁⟩⟩
    · have hleft : HasDerivWithinAt yn' (ode.v (yn' T₁)) (Set.Icc 0 T₁) T₁ := by
        rw [hyn'_eq_left ⟨hnτ_nonneg, le_rfl⟩]
        exact (hynd T₁ ⟨hnτ_nonneg, le_rfl⟩).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hyn'_eq_left hs)
          (hyn'_eq_left ⟨hnτ_nonneg, le_rfl⟩)
      have hright : HasDerivWithinAt yn' (ode.v (yn' T₁)) (Set.Icc T₁ T₂) T₁ := by
        rw [hyn'_eq_right ⟨le_rfl, by linarith⟩]
        have hαd' : ∀ s ∈ Set.Icc T₁ T₂, HasDerivWithinAt α (ode.v (α s)) (Set.Icc T₁ T₂) s := by
          rw [hT₂_eq]; exact hαd
        exact (hαd' T₁ ⟨le_rfl, by linarith⟩).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hyn'_eq_right hs)
          (hyn'_eq_right ⟨le_rfl, by linarith⟩)
      exact hleft.union hright
    · have ht2 : t ≤ T₂ := ht.elim (fun h ↦ h.2.trans (by linarith)) (fun h ↦ h.2)
      have hright : HasDerivWithinAt yn' (ode.v (yn' t)) (Set.Icc T₁ T₂) t := by
        rw [hyn'_eq_right ⟨hgt.le, ht2⟩]
        have hαd' : ∀ s ∈ Set.Icc T₁ T₂, HasDerivWithinAt α (ode.v (α s)) (Set.Icc T₁ T₂) s := by
          rw [hT₂_eq]; exact hαd
        exact (hαd' t ⟨hgt.le, ht2⟩).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hyn'_eq_right hs)
          (hyn'_eq_right ⟨hgt.le, ht2⟩)
      refine hright.mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Ioi T₁, Ioi_mem_nhds hgt, fun s ⟨hs₁, hs₂⟩ ↦
          ⟨le_of_lt hs₁, hs₂.elim (fun h ↦ h.2.trans (by linarith)) (fun h ↦ h.2)⟩⟩
  classical
  let stepPair : Σ' (y : ℕ → ℝ → E), ∀ n, P_step n (y n) :=
    ⟨Nat.rec (fun _ ↦ x₀)
        (fun n yn ↦ if h : P_step n yn then
          fun t ↦ if t ≤ (n : ℝ) * τ then yn t else (Classical.choose (hsucc n yn h)) t
        else yn),
      fun n ↦ by
        induction n with
        | zero => exact hzero
        | succ n ih =>
          dsimp only
          split_ifs with h
          · exact Classical.choose_spec (hsucc n _ h)
          · exact absurd ih h⟩
  refine ⟨τ, stepPair.1, hτ_pos, fun n ↦ ⟨(stepPair.2 n).1, (stepPair.2 n).2, fun t ht ↦ ?_⟩⟩
  have hn := stepPair.2 n
  dsimp only [stepPair] at hn ⊢
  simp [hn, ht.2]

/-- Global forward solution semiflow `sol (t : ℝ) (x₀ : E) : E` for `t ≥ 0`. -/
noncomputable def sol (t : ℝ) (x₀ : E) : E :=
  let h := ode.exists_seq_step_sol x₀
  let τ := Classical.choose h
  let y := Classical.choose (Classical.choose_spec h)
  y (Nat.ceil (max t 0 / τ) + 1) t

/-- Initial condition `ode.sol 0 x₀ = x₀`. -/
@[simp]
theorem sol_zero (x₀ : E) : ode.sol 0 x₀ = x₀ := by
  dsimp only [sol]
  exact ((Classical.choose_spec (Classical.choose_spec (ode.exists_seq_step_sol x₀))).2 _).1

private theorem step_sol_eq_of_le {x₀ : E} {n m : ℕ} (hnm : n ≤ m) :
    let h := ode.exists_seq_step_sol x₀
    let τ := Classical.choose h
    let y := Classical.choose (Classical.choose_spec h)
    ∀ t ∈ Set.Icc 0 ((n : ℝ) * τ), y m t = y n t := by
  intro h τ y t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simp
  | succ k ih =>
    have hτ_pos : 0 < τ := (Classical.choose_spec (Classical.choose_spec h)).1
    have hle : (n : ℝ) * τ ≤ ((n + k : ℕ) : ℝ) * τ := by
      apply mul_le_mul_of_nonneg_right _ hτ_pos.le
      exact_mod_cast Nat.le_add_right n k
    have ht' : t ∈ Set.Icc 0 (((n + k : ℕ) : ℝ) * τ) := ⟨ht.1, ht.2.trans hle⟩
    have hstep_eq : y (n + k + 1) t = y (n + k) t :=
      ((Classical.choose_spec (Classical.choose_spec h)).2 (n + k)).2.2 t ht'
    change y (n + k + 1) t = y n t
    rw [hstep_eq, ih (Nat.le_add_right n k)]

/-- Differentiability of `t ↦ ode.sol t x₀` within `[0, T]` for `0 ≤ T`. -/
theorem hasDerivWithinAt_sol_Icc (x₀ : E) {T : ℝ} (_hT : 0 ≤ T) :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ ode.sol s x₀) (ode.v (ode.sol t x₀)) (Set.Icc 0 T) t := by
  let h := ode.exists_seq_step_sol x₀
  let τ := Classical.choose h
  let y := Classical.choose (Classical.choose_spec h)
  have hτ_pos : 0 < τ := (Classical.choose_spec (Classical.choose_spec h)).1
  let N : ℕ := Nat.ceil (T / τ) + 1
  have hTN : T ≤ (N : ℝ) * τ := by
    have hceil : T / τ ≤ (Nat.ceil (T / τ) : ℝ) := Nat.le_ceil (T / τ)
    have h1 : T / τ ≤ (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    exact (div_le_iff₀ hτ_pos).mp h1
  have heq_on : Set.EqOn (fun s ↦ ode.sol s x₀) (y N) (Set.Icc 0 T) := by
    intro s hs
    dsimp only [sol]
    have hmax : max s 0 = s := max_eq_left hs.1
    rw [hmax]
    have hns : Nat.ceil (s / τ) + 1 ≤ N := by
      apply Nat.add_le_add_right
      exact Nat.ceil_mono (div_le_div_of_nonneg_right hs.2 hτ_pos.le)
    have hs_in : s ∈ Set.Icc 0 (((Nat.ceil (s / τ) + 1 : ℕ) : ℝ) * τ) := by
      refine ⟨hs.1, ?_⟩
      have hc : s / τ ≤ ((Nat.ceil (s / τ) + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil (s / τ)]
      exact (div_le_iff₀ hτ_pos).mp hc
    exact (ode.step_sol_eq_of_le hns s hs_in).symm
  intro t ht
  have htN : t ∈ Set.Icc 0 ((N : ℝ) * τ) := ⟨ht.1, ht.2.trans hTN⟩
  have hyN_d := (((Classical.choose_spec (Classical.choose_spec h)).2 N).2.1 t htN).mono
    (Set.Icc_subset_Icc_right hTN)
  rw [show ode.sol t x₀ = y N t from heq_on ht]
  exact hyN_d.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ heq_on hs) (heq_on ht)

/-- Right differentiability of `t ↦ ode.sol t x₀` on `[t, ∞)` for every `t ≥ 0`. -/
theorem hasDerivWithinAt_sol_Ici (x₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ode.sol s x₀) (ode.v (ode.sol t x₀)) (Set.Ici t) t :=
  hasDerivWithinAt_Ici_of_Icc (fun s ↦ ode.sol s x₀) (fun s ↦ ode.v (ode.sol s x₀))
    ⟨ht, lt_add_one t⟩ (ode.hasDerivWithinAt_sol_Icc x₀ (by linarith) t ⟨ht, by linarith⟩)

/-- Two-sided differentiability of `t ↦ ode.sol t x₀` at every `t > 0`. -/
theorem hasDerivAt_sol_of_pos (x₀ : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ode.sol s x₀) (ode.v (ode.sol t x₀)) t :=
  (ode.hasDerivWithinAt_sol_Icc x₀ (by linarith) t ⟨ht.le, by linarith⟩).hasDerivAt
    (Icc_mem_nhds ht (lt_add_one t))

/-- Continuity of `t ↦ ode.sol t x₀` on `[0, T]` for `0 ≤ T`. -/
theorem continuousOn_sol_Icc (x₀ : E) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun s ↦ ode.sol s x₀) (Set.Icc 0 T) :=
  fun t ht ↦ (ode.hasDerivWithinAt_sol_Icc x₀ hT t ht).continuousWithinAt

/-- Uniqueness of forward solutions on `[0, T]`. -/
theorem eqOn_of_isSol {z₁ z₂ : ℝ → E} {x₀ : E} {T : ℝ} (hT : 0 ≤ T)
    (hz₁_0 : z₁ 0 = x₀) (hz₂_0 : z₂ 0 = x₀)
    (hz₁_cont : ContinuousOn z₁ (Set.Icc 0 T))
    (hz₂_cont : ContinuousOn z₂ (Set.Icc 0 T))
    (hz₁_d : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z₁ (ode.v (z₁ t)) (Set.Ici t) t)
    (hz₂_d : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z₂ (ode.v (z₂ t)) (Set.Ici t) t) :
    Set.EqOn z₁ z₂ (Set.Icc 0 T) := by
  let R := ode.boundRadius ‖x₀‖
  obtain ⟨K, hK⟩ := ode.lipschitzOn_closedBall R (ode.boundRadius_nonneg ‖x₀‖)
  have hz₁_mem := ode.mem_closedBall_boundRadius_of_isSol (norm_nonneg x₀) le_rfl hT hz₁_0
    hz₁_cont hz₁_d
  have hz₂_mem := ode.mem_closedBall_boundRadius_of_isSol (norm_nonneg x₀) le_rfl hT hz₂_0
    hz₂_cont hz₂_d
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hK) hz₁_cont hz₁_d
    (fun t ht ↦ hz₁_mem t (Set.Ico_subset_Icc_self ht)) hz₂_cont hz₂_d
    (fun t ht ↦ hz₂_mem t (Set.Ico_subset_Icc_self ht)) (hz₁_0.trans hz₂_0.symm)

/-- Any forward solution starting at `x₀` coincides with `ode.sol · x₀` on `[0, T]`. -/
theorem eqOn_sol_of_isSol {z : ℝ → E} {x₀ : E} {T : ℝ} (hT : 0 ≤ T)
    (hz₀ : z 0 = x₀) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_d : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (ode.v (z t)) (Set.Ici t) t) :
    Set.EqOn z (fun t ↦ ode.sol t x₀) (Set.Icc 0 T) :=
  ode.eqOn_of_isSol hT hz₀ (ode.sol_zero x₀) hz_cont (ode.continuousOn_sol_Icc x₀ hT)
    hz_d (fun _ ht ↦ ode.hasDerivWithinAt_sol_Ici x₀ ht.1)

/-- Autonomous semigroup cocycle property `ode.sol (t + s) x₀ = ode.sol t (ode.sol s x₀)`
for `0 ≤ t` and `0 ≤ s`. -/
theorem sol_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x₀ : E) :
    ode.sol (t + s) x₀ = ode.sol t (ode.sol s x₀) := by
  let z₁ : ℝ → E := fun τ ↦ ode.sol (τ + s) x₀
  let z₂ : ℝ → E := fun τ ↦ ode.sol τ (ode.sol s x₀)
  have hz₁_0 : z₁ 0 = ode.sol s x₀ := by simp [z₁]
  have hz₂_0 : z₂ 0 = ode.sol s x₀ := ode.sol_zero _
  have hz₁_d : ∀ τ ∈ Set.Ico 0 t, HasDerivWithinAt z₁ (ode.v (z₁ τ)) (Set.Ici τ) τ := by
    intro τ hτ
    have hshift : HasDerivWithinAt (fun u ↦ u + s) 1 (Set.Ici τ) τ :=
      ((hasDerivAt_id τ).add_const s).hasDerivWithinAt
    have hmap : Set.MapsTo (fun u ↦ u + s) (Set.Ici τ) (Set.Ici (τ + s)) :=
      fun u hu ↦ add_le_add_left hu s
    have hsol := ode.hasDerivWithinAt_sol_Ici x₀ (add_nonneg hτ.1 hs)
    have hfun : z₁ = (fun u ↦ ode.sol u x₀) ∘ (fun u ↦ u + s) := rfl
    rw [hfun]
    convert hsol.scomp τ hshift hmap using 1
    simp [one_smul]
  have hz₁_cont : ContinuousOn z₁ (Set.Icc 0 t) := by
    have hmap : Set.MapsTo (fun u ↦ u + s) (Set.Icc 0 t) (Set.Icc 0 (t + s)) :=
      fun u hu ↦ ⟨add_nonneg hu.1 hs, add_le_add_left hu.2 s⟩
    exact (ode.continuousOn_sol_Icc x₀ (add_nonneg ht hs)).comp
      (continuous_id.add continuous_const).continuousOn hmap
  exact ode.eqOn_of_isSol ht hz₁_0 hz₂_0 hz₁_cont (ode.continuousOn_sol_Icc _ ht)
    hz₁_d (fun τ hτ ↦ ode.hasDerivWithinAt_sol_Ici _ hτ.1) ⟨ht, le_rfl⟩

/-- Global exponential energy decay along `ode.sol t x₀` for all `t ≥ 0`. -/
theorem energy_sol_le {t : ℝ} (ht : 0 ≤ t) (x₀ : E) :
    ode.energy (ode.sol t x₀) ≤ Real.exp (-ode.μ * t) * ode.energy x₀ + ode.C / ode.μ := by
  have h := ode.energy_le_of_isSol ht (ode.continuousOn_sol_Icc x₀ ht)
    (fun s hs ↦ ode.hasDerivWithinAt_sol_Ici x₀ hs.1) t ⟨ht, le_rfl⟩
  rwa [ode.sol_zero x₀, sub_zero] at h

/-- Continuous dependence on initial state: for every `t ≥ 0`, `x ↦ ode.sol t x` is continuous. -/
theorem continuous_sol_state {t : ℝ} (ht : 0 ≤ t) : Continuous (fun x : E ↦ ode.sol t x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let B : ℝ := ‖x₀‖ + 1
  let R : ℝ := ode.boundRadius B
  obtain ⟨K, hK⟩ := ode.lipschitzOn_closedBall R (ode.boundRadius_nonneg B)
  have hbound : ∀ x ∈ Metric.ball x₀ 1,
      dist (ode.sol t x) (ode.sol t x₀) ≤ dist x x₀ * Real.exp ((K : ℝ) * t) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hxB : ‖x‖ ≤ B := by
      calc ‖x‖
        _ = ‖(x - x₀) + x₀‖ := by simp
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := add_le_add hx.le le_rfl
        _ = B := add_comm 1 ‖x₀‖
    have hx₀B : ‖x₀‖ ≤ B := by dsimp only [B]; linarith
    have hmem_x := ode.mem_closedBall_boundRadius_of_isSol (y := fun s ↦ ode.sol s x)
      (by dsimp only [B]; positivity) hxB ht (ode.sol_zero x)
      (ode.continuousOn_sol_Icc x ht) (fun s hs ↦ ode.hasDerivWithinAt_sol_Ici x hs.1)
    have hmem_x₀ := ode.mem_closedBall_boundRadius_of_isSol (y := fun s ↦ ode.sol s x₀)
      (by dsimp only [B]; positivity) hx₀B ht (ode.sol_zero x₀)
      (ode.continuousOn_sol_Icc x₀ ht) (fun s hs ↦ ode.hasDerivWithinAt_sol_Ici x₀ hs.1)
    have hgron := dist_le_of_trajectories_ODE_of_mem
      (f := fun s ↦ ode.sol s x) (g := fun s ↦ ode.sol s x₀) (fun _ _ ↦ hK)
      (ode.continuousOn_sol_Icc x ht) (fun s hs ↦ ode.hasDerivWithinAt_sol_Ici x hs.1)
      (fun s hs ↦ hmem_x s (Set.Ico_subset_Icc_self hs))
      (ode.continuousOn_sol_Icc x₀ ht) (fun s hs ↦ ode.hasDerivWithinAt_sol_Ici x₀ hs.1)
      (fun s hs ↦ hmem_x₀ s (Set.Ico_subset_Icc_self hs))
      (by rw [ode.sol_zero x, ode.sol_zero x₀]) t ⟨ht, le_rfl⟩
    rwa [sub_zero] at hgron
  rw [Metric.continuousAt_iff]
  intro ε hε
  let Cexp : ℝ := Real.exp ((K : ℝ) * t)
  have hCexp_pos : 0 < Cexp := Real.exp_pos _
  refine ⟨min 1 (ε / Cexp), lt_min zero_lt_one (div_pos hε hCexp_pos), fun {x} hx ↦ ?_⟩
  have hx1 : x ∈ Metric.ball x₀ 1 := by
    rw [Metric.mem_ball]; exact lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x x₀ < ε / Cexp := lt_of_lt_of_le hx (min_le_right _ _)
  calc dist (ode.sol t x) (ode.sol t x₀)
    _ ≤ dist x x₀ * Cexp := hbound x hx1
    _ < (ε / Cexp) * Cexp := (mul_lt_mul_iff_of_pos_right hCexp_pos).mpr hx2
    _ = ε := div_mul_cancel₀ ε hCexp_pos.ne'

/-- `ode.sol` is a continuous dynamical semigroup
(`PaperLib.Dynamics.Semigroup.IsContinuousSemigroup`). -/
theorem isContinuousSemigroup_sol : PaperLib.Dynamics.Semigroup.IsContinuousSemigroup ode.sol :=
  ⟨ode.sol_zero, fun _ _ ht hs x ↦ ode.sol_add ht hs x, fun _ ht ↦ ode.continuous_sol_state ht⟩

/-! ## 3. Bridge to `ODE.IsGlobalForwardODESol` -/

/-- For every initial state `x₀`, `t ↦ ode.sol t x₀` is a global forward ODE solution on
`[0, ∞)` in `Set.univ`. -/
theorem isGlobalForwardODESol (x₀ : E) :
    IsGlobalForwardODESol ode.v Set.univ x₀ (fun t ↦ ode.sol t x₀) := by
  refine ⟨ode.sol_zero x₀, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
  have ht1 : (0 : ℝ) ≤ t + 1 := add_nonneg ht zero_le_one
  have hd := ode.hasDerivWithinAt_sol_Icc x₀ ht1 t ⟨ht, (lt_add_one t).le⟩
  refine hd.mono_of_mem_nhdsWithin ?_
  exact Filter.mem_of_superset
    (inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one t)))
    fun _ hs ↦ ⟨hs.1, hs.2.le⟩

/-- Any global forward ODE solution on `[0, ∞)` in `Set.univ` starting at `x₀` agrees with
`t ↦ ode.sol t x₀` on `[0, ∞)`. -/
theorem eqOn_Ici_of_isGlobalForwardODESol {z : ℝ → E} {x₀ : E}
    (hz : IsGlobalForwardODESol ode.v Set.univ x₀ z) :
    Set.EqOn z (fun t ↦ ode.sol t x₀) (Set.Ici 0) := by
  intro t ht
  have hloc := hz.restrict_Icc ht
  exact ode.eqOn_sol_of_isSol ht hloc.apply_zero hloc.continuousOn
    (fun _ hs ↦ hloc.hasDerivWithinAt_Ici hs) ⟨ht, le_rfl⟩

/-! ## 4. Global Dissipativity, Absorbing Ball, and Compact Global Attractor -/

/-- Global exponential norm-squared dissipation bound for `ode.sol t x₀` at `t ≥ 0`. -/
theorem norm_sq_sol_le {t : ℝ} (ht : 0 ≤ t) (x₀ : E) :
    ‖ode.sol t x₀‖ ^ 2 ≤
      (ode.cHigh / ode.cLow) * Real.exp (-ode.μ * t) * ‖x₀‖ ^ 2 +
        ode.C / (ode.μ * ode.cLow) := by
  have h1 : ode.cLow * ‖ode.sol t x₀‖ ^ 2 ≤ ode.energy (ode.sol t x₀) :=
    ode.cLow_mul_norm_sq_le _
  have h2 : ode.energy (ode.sol t x₀) ≤
      Real.exp (-ode.μ * t) * (ode.cHigh * ‖x₀‖ ^ 2) + ode.C / ode.μ := by
    have hE := ode.energy_sol_le ht x₀
    have hE₀ := ode.energy_le_cHigh_mul_norm_sq x₀
    have hexp : 0 ≤ Real.exp (-ode.μ * t) := (Real.exp_pos _).le
    nlinarith
  have hdiv := (le_div_iff₀' ode.cLow_pos).mpr (h1.trans h2)
  calc ‖ode.sol t x₀‖ ^ 2
    _ ≤ (Real.exp (-ode.μ * t) * (ode.cHigh * ‖x₀‖ ^ 2) + ode.C / ode.μ) / ode.cLow := hdiv
    _ = (ode.cHigh / ode.cLow) * Real.exp (-ode.μ * t) * ‖x₀‖ ^ 2 +
          ode.C / (ode.μ * ode.cLow) := by
      field_simp [ode.cLow_pos.ne', ode.μ_pos.ne']

/-- Squared radius $R_*^2 = 1 + C / (\mu c_{\mathrm{low}})$ of the canonical absorbing ball. -/
@[expose] noncomputable def absorbingRadiusSq : ℝ :=
  1 + ode.C / (ode.μ * ode.cLow)

/-- Positivity of `ode.absorbingRadiusSq`. -/
theorem absorbingRadiusSq_pos : 0 < ode.absorbingRadiusSq := by
  have h1 : 0 ≤ ode.C / (ode.μ * ode.cLow) :=
    div_nonneg ode.C_nonneg (mul_pos ode.μ_pos ode.cLow_pos).le
  dsimp only [absorbingRadiusSq]
  linarith

/-- Canonical bounded absorbing set
$B_* = \{x \in E : \|x\|^2 \le 1 + C / (\mu c_{\mathrm{low}})\}$. -/
@[expose] noncomputable def absorbingBall : Set E :=
  {x : E | ‖x‖ ^ 2 ≤ ode.absorbingRadiusSq}

/-- Identification of `ode.absorbingBall` as
`Metric.closedBall 0 (Real.sqrt ode.absorbingRadiusSq)`. -/
theorem absorbingBall_eq_closedBall :
    ode.absorbingBall = Metric.closedBall (0 : E) (Real.sqrt ode.absorbingRadiusSq) := by
  ext x
  simp only [absorbingBall, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hx
    calc ‖x‖
      _ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt ode.absorbingRadiusSq := Real.sqrt_le_sqrt hx
  · intro hx
    rw [← abs_of_nonneg (norm_nonneg x),
      ← abs_of_nonneg (Real.sqrt_nonneg ode.absorbingRadiusSq)] at hx
    have hsq := sq_le_sq.mpr hx
    rwa [Real.sq_sqrt ode.absorbingRadiusSq_pos.le] at hsq

/-- Compactness of `ode.absorbingBall` in the finite-dimensional space `E`. -/
theorem isCompact_absorbingBall : IsCompact ode.absorbingBall := by
  rw [ode.absorbingBall_eq_closedBall]
  exact isCompact_closedBall 0 (Real.sqrt ode.absorbingRadiusSq)

/-- Boundedness of `ode.absorbingBall`. -/
theorem isBounded_absorbingBall : Bornology.IsBounded ode.absorbingBall :=
  ode.isCompact_absorbingBall.isBounded

/-- Absorption entry time
$T_B(L) = \frac{1}{\mu} \max(0, \log(L c_{\mathrm{high}} / c_{\mathrm{low}}))$. -/
@[expose] noncomputable def absorptionTime (L : ℝ) : ℝ :=
  (1 / ode.μ) * max 0 (Real.log (L * (ode.cHigh / ode.cLow)))

/-- Nonnegativity of `ode.absorptionTime L`. -/
theorem absorptionTime_nonneg (L : ℝ) : 0 ≤ ode.absorptionTime L := by
  have hmu := ode.μ_pos
  dsimp only [absorptionTime]
  positivity

/-- Any trajectory starting in $B \subseteq \{x : \|x\|^2 \le L\}$ (`L ≥ 0`) enters
`ode.absorbingBall` for all `t > ode.absorptionTime L`. -/
theorem sol_mem_absorbingBall_of_gt {B : Set E} {L : ℝ} (hL : 0 ≤ L)
    (hBL : ∀ x ∈ B, ‖x‖ ^ 2 ≤ L) {t : ℝ} (ht : ode.absorptionTime L < t)
    {x₀ : E} (hx₀ : x₀ ∈ B) :
    ode.sol t x₀ ∈ ode.absorbingBall := by
  have ht_pos : 0 < t := lt_of_le_of_lt (ode.absorptionTime_nonneg L) ht
  have hbound := ode.norm_sq_sol_le ht_pos.le x₀
  have hratio_pos : 0 < ode.cHigh / ode.cLow := div_pos ode.cHigh_pos ode.cLow_pos
  let α : ℝ := L * (ode.cHigh / ode.cLow)
  have hα_nonneg : 0 ≤ α := mul_nonneg hL hratio_pos.le
  have hfirst_le : (ode.cHigh / ode.cLow) * Real.exp (-ode.μ * t) * ‖x₀‖ ^ 2 ≤ 1 := by
    have hx₀_L : ‖x₀‖ ^ 2 ≤ L := hBL x₀ hx₀
    have hstep1 : (ode.cHigh / ode.cLow) * Real.exp (-ode.μ * t) * ‖x₀‖ ^ 2 ≤
        α * Real.exp (-ode.μ * t) := by
      have : (ode.cHigh / ode.cLow) * Real.exp (-ode.μ * t) * ‖x₀‖ ^ 2 =
          (‖x₀‖ ^ 2 * (ode.cHigh / ode.cLow)) * Real.exp (-ode.μ * t) := by ring
      rw [this]
      dsimp only [α]
      gcongr
    refine hstep1.trans ?_
    by_cases hα1 : α ≤ 1
    · have hexp1 : Real.exp (-ode.μ * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := ode.μ_pos
        nlinarith
      nlinarith
    · push Not at hα1
      have hlog_pos : 0 < Real.log α := Real.log_pos hα1
      have hlog_lt : Real.log α < ode.μ * t := by
        have h1 : (1 / ode.μ) * Real.log α < t := by
          have : max 0 (Real.log α) = Real.log α := max_eq_right hlog_pos.le
          dsimp only [absorptionTime, α] at ht
          rwa [this] at ht
        rwa [one_div_mul_eq_div, div_lt_iff₀' ode.μ_pos] at h1
      have hexp_lt : Real.exp (-ode.μ * t) < α⁻¹ := by
        have hneg : -ode.μ * t = -(ode.μ * t) := by ring
        rw [hneg, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by positivity),
          ← Real.exp_log (by positivity : 0 < α)]
        exact Real.exp_lt_exp.mpr hlog_lt
      calc α * Real.exp (-ode.μ * t)
        _ ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left hexp_lt.le hα_nonneg
        _ = 1 := mul_inv_cancel₀ (by positivity : α ≠ 0)
  simp only [absorbingBall, Set.mem_ofPred_eq, absorbingRadiusSq]
  linarith

/-- `ode.absorbingBall` is an absorbing set for `ode.sol`. -/
theorem isAbsorbingSet_absorbingBall :
    PaperLib.Dynamics.Semigroup.IsAbsorbingSet ode.sol ode.absorbingBall := by
  rw [PaperLib.Dynamics.Semigroup.isAbsorbingSet_iff]
  intro D hD_bdd
  rcases hD_bdd.subset_closedBall 0 with ⟨R, hR⟩
  let R' : ℝ := max R 0
  have hR'_nonneg : 0 ≤ R' := le_max_right R 0
  let L : ℝ := R' ^ 2
  have hDL : ∀ x ∈ D, ‖x‖ ^ 2 ≤ L := by
    intro x hx
    have hxR : x ∈ Metric.closedBall (0 : E) R := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxR
    have hxR' : ‖x‖ ≤ R' := hxR.trans (le_max_left R 0)
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg hR'_nonneg])
  refine ⟨ode.absorptionTime L + 1, by linarith [ode.absorptionTime_nonneg L], ?_⟩
  intro t ht
  rintro _ ⟨x₀, hx₀, rfl⟩
  exact ode.sol_mem_absorbingBall_of_gt (sq_nonneg R') hDL (by linarith) hx₀

/-- `ode.sol` is ultimately dissipative. -/
theorem isUltimatelyDissipative_sol :
    PaperLib.Dynamics.Semigroup.IsUltimatelyDissipative ode.sol :=
  PaperLib.Dynamics.Semigroup.isUltimatelyDissipative_iff.mpr
    ⟨ode.absorbingBall, ode.isBounded_absorbingBall, ode.isAbsorbingSet_absorbingBall⟩

/-- `ode.sol` is asymptotically smooth. -/
theorem isAsymptoticallySmooth_sol :
    PaperLib.Dynamics.Semigroup.IsAsymptoticallySmooth ode.sol := by
  rw [PaperLib.Dynamics.Semigroup.isAsymptoticallySmooth_iff]
  intro D hD_bdd hD_inv
  have hK_attr : PaperLib.Dynamics.Semigroup.UniformlyAttracts ode.sol ode.absorbingBall D := by
    rcases PaperLib.Dynamics.Semigroup.isAbsorbingSet_iff.mp
      ode.isAbsorbingSet_absorbingBall D hD_bdd with ⟨tD, _, htD⟩
    rw [PaperLib.Dynamics.Semigroup.uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [eventually_ge_atTop tD] with t ht
    rw [(Metric.hausdorffESemidist_eq_zero_iff_subset_closure).mpr ((htD ht).trans subset_closure)]
    exact hε.le
  exact ⟨omegaLimit Filter.atTop ode.sol D,
    Dynamics.Semigroup.isCompact_omegaLimit_of_uniformlyAttracts hD_bdd hD_inv
      ode.isCompact_absorbingBall hK_attr,
    Dynamics.Semigroup.omegaLimit_subset_closure_of_isForwardInvariant hD_inv,
    Dynamics.Semigroup.uniformlyAttracts_omegaLimit_of_uniformlyAttracts hD_bdd hD_inv
      ode.isCompact_absorbingBall hK_attr⟩

/-- The $\omega$-limit set `omegaLimit Filter.atTop ode.sol ode.absorbingBall` is a compact global
attractor for `ode.sol`. -/
theorem isCompactGlobalAttractor_omegaLimit :
    PaperLib.Dynamics.Semigroup.IsCompactGlobalAttractor ode.sol
      (omegaLimit Filter.atTop ode.sol ode.absorbingBall) :=
  Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth
    ode.isContinuousSemigroup_sol ode.isBounded_absorbingBall
    ode.isAbsorbingSet_absorbingBall ode.isAsymptoticallySmooth_sol

end DissipativeAutonomousODE

/-! ## 5. Non-Vacuity Witness -/

/-- Concrete dissipative autonomous ODE witness $\dot{x} = -x$ on $\mathbb{R}$ with quadratic
Lyapunov energy $V(x) = x^2$, dissipation rate $\mu = 2$, and source bound $C = 0$. -/
@[expose] def linearDampingODE : DissipativeAutonomousODE ℝ where
  v x := -x
  lipschitzOn_closedBall _ _ :=
    ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm, NNReal.coe_one, one_mul]⟩
  energy x := x ^ 2
  continuous_energy := continuous_pow 2
  energyDeriv x := -2 * x ^ 2
  cLow := 1
  cHigh := 1
  μ := 2
  C := 0
  cLow_pos := zero_lt_one
  cHigh_pos := zero_lt_one
  μ_pos := zero_lt_two
  C_nonneg := le_rfl
  cLow_mul_norm_sq_le x := by simp [Real.norm_eq_abs]
  energy_le_cHigh_mul_norm_sq x := by simp [Real.norm_eq_abs]
  hasDerivWithinAt_energy {y _ _ t} hy ht := by
    convert (hy t ht).mul (hy t ht) using 1
    · ext s; simp [sq]
    · ring
  energyDeriv_decay x := by linarith

/-- The linear damping semiflow on $\mathbb{R}$ possesses a compact global attractor. -/
theorem isCompactGlobalAttractor_linearDamping :
    PaperLib.Dynamics.Semigroup.IsCompactGlobalAttractor linearDampingODE.sol
      (omegaLimit Filter.atTop linearDampingODE.sol linearDampingODE.absorbingBall) :=
  linearDampingODE.isCompactGlobalAttractor_omegaLimit

end ODE
