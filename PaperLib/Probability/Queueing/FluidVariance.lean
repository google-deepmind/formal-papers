module

public import PaperLib.Probability.Queueing.GaussianSmoothed

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Coupled Adjusted Fluid-Variance ODEs for Many-Server Queues

This module develops the Ko–Gautam coupled adjusted fluid-variance ODE system $F_{\lambda, \mu, n}$
for time-varying many-server $M_t/M/n$ queues, its remaining-customer specialization
$F_{0, \mu, n}$, and its linear infinite-server limit $F_{\lambda, \mu, \infty}$ on top of
`PaperLib.Probability.Queueing.GaussianSmoothed`, proving zero-variance instability, sum
conservation, quadrant invariance, strict variance positivity, unconditional positive-variance
uniqueness, global Cauchy–Lipschitz well-posedness on $[0, \infty)$, and compact-horizon uniform
convergence as $n \to +\infty$.

## Main declarations
- `ProbabilityTheory.adjustedFluidVarField`, `ProbabilityTheory.remainingFluidVarField`,
  `ProbabilityTheory.infiniteServerFluidVarField`, `ProbabilityTheory.IsGlobalODESolutionIci`,
  `ProbabilityTheory.IsNonnegAdjustedODESolutionIci`,
  `ProbabilityTheory.IsAdjustedFluidVarSolutionOn`: ODE vector fields and solution predicates.
- `ProbabilityTheory.hasDerivWithinAt_add_adjustedFluidVar`,
  `ProbabilityTheory.adjustedFluidVar_var_pos_of_pos`,
  `ProbabilityTheory.adjustedFluidVar_unique_on_Icc`,
  `ProbabilityTheory.exists_unique_adjustedFluidVar_solution`,
  `ProbabilityTheory.adjustedFluidVarSolution`, `ProbabilityTheory.remainingFluidVarSolution`,
  `ProbabilityTheory.tendstoUniformlyOn_adjustedFluidVar_solution_atTop`.

## References

* Andrew Daw, Chloe Pache, Angela Zhou, *Due Process on Hold: A Queueing Framework for Improving
  Access in SNAP*, arXiv:2605.15165 (2026) (source licensed under CC BY 4.0).
-/
@[expose] public section
open Filter Metric Real Set
open scoped NNReal Topology
namespace ProbabilityTheory
section VectorFieldsAndSolutions
/-- Adjusted departure rate $g_2(\mu, n, x, u) = \mu\,G(n, x, u)$. -/
noncomputable def adjustedDepartureRate (μ n x u : ℝ) : ℝ := μ * gaussianSmoothedMin n x u

/-- Definitional evaluation of `ProbabilityTheory.adjustedDepartureRate`. -/
@[simp, grind =] lemma adjustedDepartureRate_apply (μ n x u : ℝ) :
    adjustedDepartureRate μ n x u = μ * gaussianSmoothedMin n x u := rfl

/-- Adjusted variance-damping rate $d_2(\mu, n, x, u) = 2\mu\,\Phi(n, x, \sqrt{u})\,u$. -/
noncomputable def adjustedVarianceDamping (μ n x u : ℝ) : ℝ :=
  2 * μ * (gaussianLocScaleCDF n x √u * u)

/-- Definitional evaluation of `ProbabilityTheory.adjustedVarianceDamping`. -/
@[simp, grind =] lemma adjustedVarianceDamping_apply (μ n x u : ℝ) :
    adjustedVarianceDamping μ n x u = 2 * μ * (gaussianLocScaleCDF n x √u * u) := rfl

/-- Coupled adjusted fluid-variance vector field $F_{\lambda, \mu, n}(t, (x, u))$. -/
noncomputable def adjustedFluidVarField (lam : ℝ → ℝ) (μ n t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lam t - adjustedDepartureRate μ n p.1 p.2,
    lam t + adjustedDepartureRate μ n p.1 p.2 - adjustedVarianceDamping μ n p.1 p.2)

/-- Definitional equation for `ProbabilityTheory.adjustedFluidVarField`. -/
lemma adjustedFluidVarField_def (lam : ℝ → ℝ) (μ n t : ℝ) (p : ℝ × ℝ) :
    adjustedFluidVarField lam μ n t p = (lam t - adjustedDepartureRate μ n p.1 p.2,
      lam t + adjustedDepartureRate μ n p.1 p.2 - adjustedVarianceDamping μ n p.1 p.2) := rfl

/-- First (mean) coordinate of `ProbabilityTheory.adjustedFluidVarField`. -/
@[simp, grind =] lemma adjustedFluidVarField_fst (lam : ℝ → ℝ) (μ n t : ℝ) (p : ℝ × ℝ) :
    (adjustedFluidVarField lam μ n t p).1 = lam t - μ * gaussianSmoothedMin n p.1 p.2 := rfl

/-- Second (variance) coordinate of `ProbabilityTheory.adjustedFluidVarField`. -/
@[simp, grind =] lemma adjustedFluidVarField_snd (lam : ℝ → ℝ) (μ n t : ℝ) (p : ℝ × ℝ) :
    (adjustedFluidVarField lam μ n t p).2 = lam t + μ * gaussianSmoothedMin n p.1 p.2 -
      2 * μ * (gaussianLocScaleCDF n p.1 √p.2 * p.2) := rfl

/-- Homogeneous remaining-customer vector field $F_{0, \mu, n}(t, (z, v))$ ($\lambda \equiv 0$). -/
noncomputable def remainingFluidVarField (μ n t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  adjustedFluidVarField (fun _ ↦ 0) μ n t p

/-- Definitional equation for `ProbabilityTheory.remainingFluidVarField`. -/
lemma remainingFluidVarField_def (μ n t : ℝ) (p : ℝ × ℝ) :
    remainingFluidVarField μ n t p = adjustedFluidVarField (fun _ ↦ 0) μ n t p := rfl

/-- First (mean) coordinate of `ProbabilityTheory.remainingFluidVarField`. -/
@[simp, grind =] lemma remainingFluidVarField_fst (μ n t : ℝ) (p : ℝ × ℝ) :
    (remainingFluidVarField μ n t p).1 = -(μ * gaussianSmoothedMin n p.1 p.2) := by
  simp [remainingFluidVarField]

/-- Second (variance) coordinate of `ProbabilityTheory.remainingFluidVarField`. -/
@[simp, grind =] lemma remainingFluidVarField_snd (μ n t : ℝ) (p : ℝ × ℝ) :
    (remainingFluidVarField μ n t p).2 = μ * gaussianSmoothedMin n p.1 p.2 -
      2 * μ * (gaussianLocScaleCDF n p.1 √p.2 * p.2) := by simp [remainingFluidVarField]

/-- Linear infinite-server ($M_t/M/\infty$) fluid-variance field $F_{\lambda, \mu, \infty}$. -/
def infiniteServerFluidVarField (lam : ℝ → ℝ) (μ t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lam t - μ * p.1, lam t + μ * p.1 - 2 * μ * p.2)

/-- Definitional equation for `ProbabilityTheory.infiniteServerFluidVarField`. -/
lemma infiniteServerFluidVarField_def (lam : ℝ → ℝ) (μ t : ℝ) (p : ℝ × ℝ) :
    infiniteServerFluidVarField lam μ t p = (lam t - μ * p.1, lam t + μ * p.1 - 2 * μ * p.2) := rfl

/-- First (mean) coordinate of `ProbabilityTheory.infiniteServerFluidVarField`. -/
@[simp, grind =] lemma infiniteServerFluidVarField_fst (lam : ℝ → ℝ) (μ t : ℝ) (p : ℝ × ℝ) :
    (infiniteServerFluidVarField lam μ t p).1 = lam t - μ * p.1 := rfl

/-- Second (variance) coordinate of `ProbabilityTheory.infiniteServerFluidVarField`. -/
@[simp, grind =] lemma infiniteServerFluidVarField_snd (lam : ℝ → ℝ) (μ t : ℝ) (p : ℝ × ℝ) :
    (infiniteServerFluidVarField lam μ t p).2 = lam t + μ * p.1 - 2 * μ * p.2 := rfl

section GlobalODEIci
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E → E} {w₀ : E} {w : ℝ → E}
/-- Global ODE solution predicate on $[0, \infty)$: $w$ is continuous on $[0, \infty)$,
$w(0) = w_0$, and $w$ has derivative $F(t, w(t))$ within $[0, \infty)$ at every $t \ge 0$. -/
def IsGlobalODESolutionIci (F : ℝ → E → E) (w₀ : E) (w : ℝ → E) : Prop :=
  ContinuousOn w (Ici 0) ∧ w 0 = w₀ ∧ ∀ t ∈ Ici 0, HasDerivWithinAt w (F t (w t)) (Ici 0) t

/-- Definitional characterization of `ProbabilityTheory.IsGlobalODESolutionIci`. -/
theorem isGlobalODESolutionIci_iff : IsGlobalODESolutionIci F w₀ w ↔
    ContinuousOn w (Ici 0) ∧ w 0 = w₀ ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt w (F t (w t)) (Ici 0) t := Iff.rfl

/-- Continuity on $[0, \infty)$ for a global ODE solution. -/
lemma IsGlobalODESolutionIci.continuousOn (hw : IsGlobalODESolutionIci F w₀ w) :
    ContinuousOn w (Ici 0) := hw.1

/-- Continuity on $[0, T]$ for a global ODE solution on $[0, \infty)$. -/
lemma IsGlobalODESolutionIci.continuousOn_Icc (hw : IsGlobalODESolutionIci F w₀ w) (T : ℝ) :
    ContinuousOn w (Icc 0 T) := hw.1.mono Icc_subset_Ici_self

/-- Initial condition $w(0) = w_0$ for a global ODE solution. -/
lemma IsGlobalODESolutionIci.apply_zero (hw : IsGlobalODESolutionIci F w₀ w) : w 0 = w₀ := hw.2.1

/-- Derivative within $[0, \infty)$ at $t \ge 0$ for a global ODE solution. -/
lemma IsGlobalODESolutionIci.hasDerivWithinAt (hw : IsGlobalODESolutionIci F w₀ w) {t : ℝ}
    (ht : t ∈ Ici 0) : HasDerivWithinAt w (F t (w t)) (Ici 0) t := hw.2.2 t ht

/-- Right-hand derivative within $[t, \infty)$ at $t \ge 0$ for a global ODE solution. -/
lemma IsGlobalODESolutionIci.hasDerivWithinAt_Ici (hw : IsGlobalODESolutionIci F w₀ w) {t : ℝ}
    (ht : t ∈ Ici 0) : HasDerivWithinAt w (F t (w t)) (Ici t) t :=
  (hw.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)

/-- Derivative within $[0, T]$ at $t \in [0, T]$ for a global ODE solution on $[0, \infty)$. -/
lemma IsGlobalODESolutionIci.hasDerivWithinAt_Icc (hw : IsGlobalODESolutionIci F w₀ w) (T : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt w (F t (w t)) (Icc 0 T) t :=
  (hw.hasDerivWithinAt ht.1).mono Icc_subset_Ici_self
end GlobalODEIci
/-- Existence of a global ODE solution on a nontrivial normed space. -/
theorem exists_isGlobalODESolutionIci (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ (x₀ : E) (w : ℝ → E), x₀ ≠ 0 ∧ IsGlobalODESolutionIci (fun _ _ ↦ x₀) x₀ w := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  exact ⟨x₀, fun t ↦ x₀ + t • x₀, hx₀,
    (continuous_const.add (continuous_id'.smul continuous_const)).continuousOn, by simp,
    fun t _ ↦ by simpa using ((hasDerivAt_id' t).smul_const x₀).const_add x₀ |>.hasDerivWithinAt⟩

/-- Existence of a curve that is not a global ODE solution on a nontrivial normed space. -/
theorem exists_not_isGlobalODESolutionIci (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ (x₀ : E) (w : ℝ → E), x₀ ≠ 0 ∧ ¬ IsGlobalODESolutionIci (fun _ _ ↦ x₀) x₀ w :=
  let ⟨x₀, hx₀⟩ := exists_ne (0 : E); ⟨x₀, fun _ ↦ 0, hx₀, fun h ↦ hx₀ h.apply_zero.symm⟩
section AdjustedPredicates
variable {lam : ℝ → ℝ} {μ n T : ℝ} {w₀ : ℝ × ℝ} {w : ℝ → ℝ × ℝ}
/-- Nonnegative-variance global ODE solution predicate on $[0, \infty)$ for
`ProbabilityTheory.adjustedFluidVarField`. -/
def IsNonnegAdjustedODESolutionIci (lam : ℝ → ℝ) (μ n : ℝ) (w₀ : ℝ × ℝ) (w : ℝ → ℝ × ℝ) : Prop :=
  IsGlobalODESolutionIci (adjustedFluidVarField lam μ n) w₀ w ∧ ∀ t ∈ Ici 0, 0 ≤ (w t).2

/-- Definitional characterization of `ProbabilityTheory.IsNonnegAdjustedODESolutionIci`. -/
theorem isNonnegAdjustedODESolutionIci_iff :
    IsNonnegAdjustedODESolutionIci lam μ n w₀ w ↔ IsGlobalODESolutionIci
      (adjustedFluidVarField lam μ n) w₀ w ∧ ∀ t ∈ Ici 0, 0 ≤ (w t).2 := Iff.rfl

/-- Underlying global ODE solution property of a nonnegative-variance adjusted solution. -/
lemma IsNonnegAdjustedODESolutionIci.isGlobalODESolutionIci
    (hw : IsNonnegAdjustedODESolutionIci lam μ n w₀ w) :
    IsGlobalODESolutionIci (adjustedFluidVarField lam μ n) w₀ w := hw.1

/-- Nonnegativity of the variance coordinate at $t \ge 0$ for a nonnegative adjusted solution. -/
lemma IsNonnegAdjustedODESolutionIci.snd_nonneg (hw : IsNonnegAdjustedODESolutionIci lam μ n w₀ w)
    {t : ℝ} (ht : t ∈ Ici 0) : 0 ≤ (w t).2 := hw.2 t ht

/-- Specialization of a zero-arrival nonnegative adjusted ODE solution to
`ProbabilityTheory.remainingFluidVarField`. -/
lemma IsNonnegAdjustedODESolutionIci.isGlobalODESolutionIci_remainingFluidVarField
    (hw : IsNonnegAdjustedODESolutionIci (fun _ ↦ 0) μ n w₀ w) :
    IsGlobalODESolutionIci (remainingFluidVarField μ n) w₀ w := hw.1

/-- Compact-horizon $[0, T]$ solution predicate for `ProbabilityTheory.adjustedFluidVarField`. -/
def IsAdjustedFluidVarSolutionOn (lam : ℝ → ℝ) (μ n T : ℝ) (w₀ : ℝ × ℝ) (w : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn w (Icc 0 T) ∧ w 0 = w₀ ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt w (adjustedFluidVarField lam μ n t (w t)) (Icc 0 T) t

/-- Definitional characterization of `ProbabilityTheory.IsAdjustedFluidVarSolutionOn`. -/
theorem isAdjustedFluidVarSolutionOn_iff :
    IsAdjustedFluidVarSolutionOn lam μ n T w₀ w ↔ ContinuousOn w (Icc 0 T) ∧ w 0 = w₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt w (adjustedFluidVarField lam μ n t (w t)) (Icc 0 T) t :=
  Iff.rfl

/-- Continuity on $[0, T]$ for a compact-horizon adjusted fluid-variance ODE solution. -/
lemma IsAdjustedFluidVarSolutionOn.continuousOn
    (hw : IsAdjustedFluidVarSolutionOn lam μ n T w₀ w) : ContinuousOn w (Icc 0 T) := hw.1

/-- Initial condition $w(0) = w_0$ for a compact-horizon adjusted fluid-variance ODE solution. -/
lemma IsAdjustedFluidVarSolutionOn.apply_zero
    (hw : IsAdjustedFluidVarSolutionOn lam μ n T w₀ w) : w 0 = w₀ := hw.2.1

/-- Derivative within $[0, T]$ at $t \in [0, T]$ for a compact-horizon adjusted ODE solution. -/
lemma IsAdjustedFluidVarSolutionOn.hasDerivWithinAt
    (hw : IsAdjustedFluidVarSolutionOn lam μ n T w₀ w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt w (adjustedFluidVarField lam μ n t (w t)) (Icc 0 T) t := hw.2.2 t ht

/-- Horizon restriction of a compact-horizon adjusted ODE solution from $[0, T]$ to $[0, T']$. -/
lemma IsAdjustedFluidVarSolutionOn.mono {T' : ℝ}
    (hw : IsAdjustedFluidVarSolutionOn lam μ n T w₀ w) (hT : T' ≤ T) :
    IsAdjustedFluidVarSolutionOn lam μ n T' w₀ w :=
  ⟨hw.1.mono (Icc_subset_Icc_right hT), hw.2.1, fun _ hs ↦
    (hw.2.2 _ ⟨hs.1, hs.2.trans hT⟩).mono (Icc_subset_Icc_right hT)⟩

/-- Restricting a global $[0, \infty)$ solution to $[0, T]$ yields a solution on $[0, T]$. -/
lemma isAdjustedFluidVarSolutionOn_of_ici
    (hw : IsGlobalODESolutionIci (adjustedFluidVarField lam μ n) w₀ w) (T : ℝ) :
    IsAdjustedFluidVarSolutionOn lam μ n T w₀ w :=
  ⟨hw.continuousOn_Icc T, hw.apply_zero, fun _ ht ↦ hw.hasDerivWithinAt_Icc T ht⟩
end AdjustedPredicates
/-- Existence of a curve failing `ProbabilityTheory.IsNonnegAdjustedODESolutionIci`. -/
theorem exists_not_isNonnegAdjustedODESolutionIci :
    ∃ w : ℝ → ℝ × ℝ, ¬ IsNonnegAdjustedODESolutionIci (fun _ ↦ 1) 1 1 (1, 1) w :=
  ⟨fun _ ↦ (1, -1), fun h ↦ by have h0 := h.2 0 self_mem_Ici; norm_num at h0⟩

/-- Existence of a curve failing `ProbabilityTheory.IsAdjustedFluidVarSolutionOn` on $[0, 1]$. -/
theorem exists_not_isAdjustedFluidVarSolutionOn :
    ∃ w : ℝ → ℝ × ℝ, ¬ IsAdjustedFluidVarSolutionOn (fun _ ↦ 1) 1 1 1 (1, 1) w :=
  ⟨fun _ ↦ (0, 1), fun h ↦ by simpa using congrArg Prod.fst h.2.1⟩
end VectorFieldsAndSolutions
section ConservationAndPositivity
/-- Zero-variance instability: when $\lambda(0) > 0$, $\mu \ge 0$, $n \ge 0$, and $x_0 \ge 0$, no
curve $t \mapsto (x(t), 0)$ solves `adjustedFluidVarField` on $[0, \infty)$ from $(x_0, 0)$. -/
theorem not_isGlobalODESolutionIci_zero_var_of_pos {lam : ℝ → ℝ} {μ n x₀ : ℝ}
    (hlam0 : 0 < lam 0) (hμ : 0 ≤ μ) (hn : 0 ≤ n) (hx₀ : 0 ≤ x₀) (x : ℝ → ℝ) :
    ¬ IsGlobalODESolutionIci (adjustedFluidVarField lam μ n) (x₀, 0) (fun t ↦ (x t, 0)) := by
  intro hsol
  have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0)
    (hasFDerivAt_snd.comp_hasDerivWithinAt 0
      (hsol.hasDerivWithinAt (self_mem_Ici : (0 : ℝ) ∈ Ici 0)))
    (hasDerivWithinAt_const 0 (Ici 0) 0)
  rw [ContinuousLinearMap.coe_snd', adjustedFluidVarField_snd, congrArg Prod.fst hsol.apply_zero,
    gaussianSmoothedMin_zero_var, Real.sqrt_zero, mul_zero, mul_zero, sub_zero] at heq
  linarith [mul_nonneg hμ (le_min hx₀ hn)]

/-- Sum-coordinate conservation law along any global solution $w = (x, u)$: $(x + u)'(t) =
2\lambda(t) - 2\mu\,\Phi(n, x(t), \sqrt{u(t)})\,u(t)$ within $[0, \infty)$ for all $t \ge 0$. -/
theorem hasDerivWithinAt_add_adjustedFluidVar {lam : ℝ → ℝ} {μ n : ℝ} {w₀ : ℝ × ℝ} {w : ℝ → ℝ × ℝ}
    (hw : IsGlobalODESolutionIci (adjustedFluidVarField lam μ n) w₀ w) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ (w s).1 + (w s).2)
      (2 * lam t - 2 * μ * (gaussianLocScaleCDF n (w t).1 √(w t).2 * (w t).2)) (Ici 0) t :=
  (((hasFDerivAt_fst.comp_hasDerivWithinAt t (hw.hasDerivWithinAt ht)).add
    (hasFDerivAt_snd.comp_hasDerivWithinAt t (hw.hasDerivWithinAt ht))).congr_deriv
    (by
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        adjustedFluidVarField_fst, adjustedFluidVarField_snd]; ring))

private lemma not_le_of_deriv_pos_at_hit {u : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn u (Icc 0 t)) (hu0 : c < u 0) (hut : u t ≤ c)
    (hbarrier : ∀ t₁ ∈ Ioc 0 t, u t₁ = c → (∀ s ∈ Icc 0 t₁, c ≤ u s) →
      ∃ u' > 0, HasDerivWithinAt u u' (Icc 0 t₁) t₁) : False := by
  set B : Set ℝ := Icc 0 t ∩ u ⁻¹' Iic c
  have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1.1⟩
  have ht₁_mem : sInf B ∈ B :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
      ⟨t, ⟨ht, le_rfl⟩, hut⟩ hB_bdd
  set t₁ := sInf B
  have ht₁_le : u t₁ ≤ c := ht₁_mem.2
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by rw [← h0] at ht₁_le; linarith
  have hgt : ∀ s ∈ Ico 0 t₁, c < u s := fun s hs ↦
    lt_of_not_ge fun hle ↦ hs.2.not_ge (csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hle⟩)
  have hIoo : Ioo 0 t₁ ∈ 𝓝[<] t₁ := Ioo_mem_nhdsLT ht₁_pos
  have hu_t₁ : u t₁ = c := le_antisymm ht₁_le <|
    ge_of_tendsto ((hcont t₁ ht₁_mem.1).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset hIoo fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩)))
      (mem_of_superset hIoo fun s hs ↦ (hgt s ⟨hs.1.le, hs.2⟩).le)
  have hmin : IsMinOn u (Icc 0 t₁) t₁ := fun s hs ↦ by
    rw [hu_t₁]
    rcases eq_or_lt_of_le hs.2 with rfl | hslt <;> [exact hu_t₁.ge; exact (hgt s ⟨hs.1, hslt⟩).le]
  obtain ⟨u', hu'_pos, hd⟩ := hbarrier t₁ ⟨ht₁_pos, ht₁_mem.1.2⟩ hu_t₁ (hu_t₁ ▸ hmin)
  have hnonneg := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc ht₁_pos.le]))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnonneg
  nlinarith

/-- Upper linear growth bound $x(t) + u(t) \le w_{0,1} + w_{0,2} + 2 t M$ on $[0, T]$ for any
nonnegative-variance global solution when $\mu \ge 0$ and $\lambda \le M$ on $[0, T]$. -/
theorem adjustedFluidVar_sum_le {lam : ℝ → ℝ} {μ n T M : ℝ} {w₀ : ℝ × ℝ} {w : ℝ → ℝ × ℝ}
    (hμ : 0 ≤ μ) (hlam_le : ∀ s ∈ Icc 0 T, lam s ≤ M)
    (hw : IsNonnegAdjustedODESolutionIci lam μ n w₀ w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (w t).1 + (w t).2 ≤ w₀.1 + w₀.2 + 2 * t * M := by
  have hderiv : ∀ s ∈ interior (Icc 0 t), HasDerivAt (fun r ↦ (w r).1 + (w r).2)
      (2 * lam s - 2 * μ * (gaussianLocScaleCDF n (w s).1 √(w s).2 * (w s).2)) s := by
    rw [interior_Icc]
    exact fun _ hs ↦ (hasDerivWithinAt_add_adjustedFluidVar hw.1 hs.1.le).hasDerivAt
      (Ici_mem_nhds hs.1)
  have hsub := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (f := fun r ↦ (w r).1 + (w r).2)
    (C := 2 * M) ((continuous_fst.add continuous_snd).comp_continuousOn (hw.1.continuousOn_Icc t))
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hderiv s hs).deriv]
      rw [interior_Icc] at hs
      have hdamp : 0 ≤ 2 * μ * (gaussianLocScaleCDF n (w s).1 √(w s).2 * (w s).2) :=
        mul_nonneg (by positivity) (mul_nonneg (gaussianLocScaleCDF_nonneg _ _ _) (hw.2 s hs.1.le))
      linarith [hlam_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩])
    0 ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩ ht.1
  rw [hw.1.apply_zero] at hsub; linarith

/-- First-quadrant fluid nonnegativity $0 \le x(t)$ on $[0, \infty)$ when $\lambda \ge 0$ on
$[0, \infty)$, $\mu \ge 0$, and $w_{0,1} \ge 0$. -/
theorem adjustedFluidVar_fst_nonneg {lam : ℝ → ℝ} {μ n : ℝ} {w₀ : ℝ × ℝ} {w : ℝ → ℝ × ℝ}
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hμ : 0 ≤ μ) (hx₀ : 0 ≤ w₀.1)
    (hw : IsNonnegAdjustedODESolutionIci lam μ n w₀ w) {t : ℝ} (ht : t ∈ Ici 0) : 0 ≤ (w t).1 := by
  have hlb := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (f := fun r ↦ (w r).1)
    (q := fun _ ↦ μ) ht (continuous_fst.comp_continuousOn (hw.1.continuousOn_Icc t))
    continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hasFDerivAt_fst.comp_hasDerivWithinAt s
      (hw.1.hasDerivWithinAt hs.1.le)).hasDerivAt (Ici_mem_nhds hs.1))
    fun s hs ↦ by
      have hd := sub_nonneg.mpr (gaussianSmoothedMin_le_left n (w s).1 (w s).2)
      change 0 ≤ lam s - μ * gaussianSmoothedMin n (w s).1 (w s).2 + μ * (w s).1
      linarith [mul_nonneg hμ hd, hlam_nn s hs.1.le]
  rw [hw.1.apply_zero] at hlb; exact (mul_nonneg hx₀ (Real.exp_pos _).le).trans hlb

/-- Lower exponential bound $(w_{0,1} + w_{0,2})\,e^{-2\mu t} \le x(t) + u(t)$ on $[0, \infty)$ when
$\lambda \ge 0$ on $[0, \infty)$, $\mu \ge 0$, and $w_{0,1} \ge 0$. -/
theorem adjustedFluidVar_exp_mul_le_add {lam : ℝ → ℝ} {μ n : ℝ} {w₀ : ℝ × ℝ} {w : ℝ → ℝ × ℝ}
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hμ : 0 ≤ μ) (hx₀ : 0 ≤ w₀.1)
    (hw : IsNonnegAdjustedODESolutionIci lam μ n w₀ w) {t : ℝ} (ht : t ∈ Ici 0) :
    (w₀.1 + w₀.2) * Real.exp (-2 * μ * t) ≤ (w t).1 + (w t).2 := by
  have hlb := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg
    (f := fun r ↦ (w r).1 + (w r).2) (q := fun _ ↦ 2 * μ) ht
    ((continuous_fst.add continuous_snd).comp_continuousOn (hw.1.continuousOn_Icc t))
    continuousOn_const intervalIntegrable_const
    (fun _ hs ↦ (hasDerivWithinAt_add_adjustedFluidVar hw.1 hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    fun s hs ↦ by
      have hcdf : gaussianLocScaleCDF n (w s).1 √(w s).2 * (w s).2 ≤ (w s).1 + (w s).2 :=
        (mul_le_mul_of_nonneg_right (gaussianLocScaleCDF_le_one n (w s).1 √(w s).2)
          (hw.2 s hs.1.le)).trans
          (by linarith [adjustedFluidVar_fst_nonneg hlam_nn hμ hx₀ hw hs.1.le])
      linarith [mul_le_mul_of_nonneg_left hcdf (by positivity : 0 ≤ 2 * μ), hlam_nn s hs.1.le]
  simpa [hw.1.apply_zero, intervalIntegral.integral_const, mul_comm, mul_left_comm] using hlb

/-- Strict variance positivity $0 < u(t)$ on $[0, \infty)$ when $\lambda \ge 0$ on $[0, \infty)$,
$\mu \ge 0$, $n > 0$, $w_{0,1} \ge 0$, and $w_{0,2} > 0$. -/
theorem adjustedFluidVar_var_pos_of_pos {lam : ℝ → ℝ} {μ n : ℝ} {w₀ : ℝ × ℝ} {w : ℝ → ℝ × ℝ}
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hμ : 0 ≤ μ) (hn : 0 < n) (hx₀ : 0 ≤ w₀.1) (hu₀ : 0 < w₀.2)
    (hw : IsNonnegAdjustedODESolutionIci lam μ n w₀ w) {t : ℝ} (ht : t ∈ Ici 0) : 0 < (w t).2 := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hge : (w 0).2 ≤ (w t).2 := monotoneOn_of_hasDerivWithinAt_nonneg (f := fun r ↦ (w r).2)
      (f' := lam) (convex_Icc 0 t) (continuous_snd.comp_continuousOn (hw.1.continuousOn_Icc t))
      (fun s hs ↦ by
        rw [interior_Icc] at hs ⊢
        exact ((hasFDerivAt_snd.comp_hasDerivWithinAt s (hw.1.hasDerivWithinAt hs.1.le)).mono
          (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).congr_deriv (by simp))
      (fun s hs ↦ by rw [interior_Icc] at hs; exact hlam_nn s hs.1.le)
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    rw [hw.1.apply_zero] at hge; exact hu₀.trans_le hge
  · by_contra hu_np
    refine not_le_of_deriv_pos_at_hit (u := fun r ↦ (w r).2) ht
      (continuous_snd.comp_continuousOn (hw.1.continuousOn_Icc t))
      (by rw [hw.1.apply_zero]; exact hu₀) (le_of_not_gt hu_np) fun t₁ ht₁ hu_t₁ _ ↦ ?_
    have hlb := adjustedFluidVar_exp_mul_le_add hlam_nn hμ_pos.le hx₀ hw ht₁.1.le
    rw [hu_t₁, add_zero] at hlb
    have hx_pos : 0 < (w t₁).1 :=
      (mul_pos (by linarith : 0 < w₀.1 + w₀.2) (Real.exp_pos (-2 * μ * t₁))).trans_le hlb
    exact ⟨lam t₁ + μ * min (w t₁).1 n,
      add_pos_of_nonneg_of_pos (hlam_nn t₁ ht₁.1.le) (mul_pos hμ_pos (lt_min hx_pos hn)),
      ((hasFDerivAt_snd.comp_hasDerivWithinAt t₁ (hw.1.hasDerivWithinAt ht₁.1.le)).mono
        (Icc_subset_Ici_self : Icc 0 t₁ ⊆ Ici 0)).congr_deriv (by simp [hu_t₁])⟩
end ConservationAndPositivity
section ClampedUniquenessAndWellPosedness
/-- Variance-clamped adjusted fluid-variance vector field replacing $u$ by
$\min(\max(u, \varepsilon), R)$. -/
noncomputable def clampedAdjustedFluidVarField (lam : ℝ → ℝ) (μ n ε R t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  adjustedFluidVarField lam μ n t (p.1, min (max p.2 ε) R)

/-- Definitional equation for `ProbabilityTheory.clampedAdjustedFluidVarField`. -/
lemma clampedAdjustedFluidVarField_def (lam : ℝ → ℝ) (μ n ε R t : ℝ) (p : ℝ × ℝ) :
    clampedAdjustedFluidVarField lam μ n ε R t p =
      adjustedFluidVarField lam μ n t (p.1, min (max p.2 ε) R) := rfl

/-- First (mean) coordinate of `ProbabilityTheory.clampedAdjustedFluidVarField`. -/
@[simp, grind =] lemma clampedAdjustedFluidVarField_fst (lam : ℝ → ℝ) (μ n ε R t : ℝ) (p : ℝ × ℝ) :
    (clampedAdjustedFluidVarField lam μ n ε R t p).1 =
      lam t - μ * gaussianSmoothedMin n p.1 (min (max p.2 ε) R) := rfl

/-- Second (variance) coordinate of `ProbabilityTheory.clampedAdjustedFluidVarField`. -/
@[simp, grind =] lemma clampedAdjustedFluidVarField_snd (lam : ℝ → ℝ) (μ n ε R t : ℝ) (p : ℝ × ℝ) :
    (clampedAdjustedFluidVarField lam μ n ε R t p).2 =
      lam t + μ * gaussianSmoothedMin n p.1 (min (max p.2 ε) R) -
        2 * μ * (gaussianLocScaleCDF n p.1 √(min (max p.2 ε) R) * min (max p.2 ε) R) := rfl

/-- Coincidence of `ProbabilityTheory.clampedAdjustedFluidVarField` with
`ProbabilityTheory.adjustedFluidVarField` whenever $\varepsilon \le p_2 \le R$. -/
lemma clampedAdjustedFluidVarField_eq_of_mem {lam : ℝ → ℝ} {μ n ε R t : ℝ}
    {p : ℝ × ℝ} (hε : ε ≤ p.2) (hR : p.2 ≤ R) :
    clampedAdjustedFluidVarField lam μ n ε R t p = adjustedFluidVarField lam μ n t p := by
  ext <;> simp [max_eq_left hε, min_eq_left hR]

/-- Global Lipschitz regularity of `clampedAdjustedFluidVarField` on $\mathbb{R}^2$ when
$0 < \varepsilon \le R$, uniformly in $t$ and $\lambda$. -/
theorem lipschitzWith_clampedAdjustedFluidVarField (lam : ℝ → ℝ) (μ n : ℝ) {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (t : ℝ) :
    LipschitzWith (Real.toNNReal (|μ| * (1 + 1 / (2 * √(2 * Real.pi * ε))) +
        2 * |μ| * (√(R / (2 * Real.pi)) + (1 + 1 / (2 * √(2 * Real.pi * Real.exp 1))))))
      (clampedAdjustedFluidVarField lam μ n ε R t) := by
  set L_G : ℝ := 1 + 1 / (2 * √(2 * Real.pi * ε))
  set L_D : ℝ := √(R / (2 * Real.pi)) + (1 + 1 / (2 * √(2 * Real.pi * Real.exp 1)))
  set K_real : ℝ := |μ| * L_G + 2 * |μ| * L_D
  rw [lipschitzWith_iff_dist_le_mul]; intro p₁ p₂
  rw [Real.coe_toNNReal K_real (by positivity), dist_eq_norm, dist_eq_norm]
  set v₁ : ℝ := min (max p₁.2 ε) R
  set v₂ : ℝ := min (max p₂.2 ε) R
  have hv₁_ge : ε ≤ v₁ := le_min (le_max_right _ _) hεR
  have hv₂_ge : ε ≤ v₂ := le_min (le_max_right _ _) hεR
  have hx_le : |p₁.1 - p₂.1| ≤ ‖p₁ - p₂‖ := le_max_left _ _
  have hv_le : |v₁ - v₂| ≤ ‖p₁ - p₂‖ := by
    have h := ((LipschitzWith.id.max_const ε).min_const R).dist_le_mul p₁.2 p₂.2
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact h.trans (le_max_right _ _)
  have hG_diff : |gaussianSmoothedMin n p₁.1 v₁ - gaussianSmoothedMin n p₂.1 v₂| ≤
      L_G * ‖p₁ - p₂‖ := by
    have hlip := (lipschitzOnWith_gaussianSmoothedMin_var n p₂.1 hε).dist_le_mul v₁ hv₁_ge v₂ hv₂_ge
    change dist _ _ ≤ (1 / (2 * √(2 * Real.pi * ε))) * dist v₁ v₂ at hlip
    rw [Real.dist_eq, Real.dist_eq] at hlip
    exact ((abs_sub_le _ (gaussianSmoothedMin n p₂.1 v₁) _).trans
      (add_le_add (abs_gaussianSmoothedMin_sub_le_mean n p₁.1 p₂.1 v₁) hlip)).trans
      ((add_le_add hx_le (mul_le_mul_of_nonneg_left hv_le (by positivity))).trans_eq
        (by dsimp [L_G]; ring))
  have hD_diff : |gaussianLocScaleCDF n p₁.1 √v₁ * v₁ - gaussianLocScaleCDF n p₂.1 √v₂ * v₂| ≤
      L_D * ‖p₁ - p₂‖ := by
    have hlip_x := (lipschitzWith_gaussianLocScaleCDF_mul_mean n
      (hε.le.trans hv₁_ge)).dist_le_mul p₁.1 p₂.1
    change dist _ _ ≤ √(v₁ / (2 * Real.pi)) * dist p₁.1 p₂.1 at hlip_x
    rw [Real.dist_eq, Real.dist_eq] at hlip_x
    have hD_x := hlip_x.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (min_le_right _ R : v₁ ≤ R) (by positivity))) (abs_nonneg _))
    have hlip_v := (lipschitzOnWith_gaussianLocScaleCDF_mul_var n p₂.1).dist_le_mul
      v₁ (hε.le.trans hv₁_ge) v₂ (hε.le.trans hv₂_ge)
    change dist _ _ ≤ (1 + 1 / (2 * √(2 * Real.pi * Real.exp 1))) * dist v₁ v₂ at hlip_v
    rw [Real.dist_eq, Real.dist_eq] at hlip_v
    exact ((abs_sub_le _ (gaussianLocScaleCDF n p₂.1 √v₁ * v₁) _).trans
      (add_le_add hD_x hlip_v)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hx_le (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hv_le (by positivity))).trans_eq (by dsimp [L_D]; ring))
  have hμG := mul_le_mul_of_nonneg_left hG_diff (abs_nonneg μ)
  have hμD := mul_le_mul_of_nonneg_left hD_diff (by positivity : 0 ≤ 2 * |μ|)
  have hd : clampedAdjustedFluidVarField lam μ n ε R t p₁ -
      clampedAdjustedFluidVarField lam μ n ε R t p₂ =
      (-(μ * (gaussianSmoothedMin n p₁.1 v₁ - gaussianSmoothedMin n p₂.1 v₂)),
        μ * (gaussianSmoothedMin n p₁.1 v₁ - gaussianSmoothedMin n p₂.1 v₂) -
          2 * μ * (gaussianLocScaleCDF n p₁.1 √v₁ * v₁ -
            gaussianLocScaleCDF n p₂.1 √v₂ * v₂)) := by
    ext <;> simp [v₁, v₂] <;> ring
  rw [hd, Prod.norm_mk]; refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, abs_neg, abs_mul]
    have : 0 ≤ 2 * |μ| * L_D * ‖p₁ - p₂‖ := by positivity
    dsimp [K_real]; linarith
  · rw [Real.norm_eq_abs]
    refine ((abs_sub _ _).trans ?_).trans ((add_le_add hμG hμD).trans_eq (by dsimp [K_real]; ring))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Time-continuity of `clampedAdjustedFluidVarField` on $[0, T]$ when $\lambda$ is continuous. -/
lemma continuousOn_clampedAdjustedFluidVarField {lam : ℝ → ℝ} {T : ℝ}
    (hlam : ContinuousOn lam (Icc 0 T)) (μ n ε R : ℝ) (p : ℝ × ℝ) :
    ContinuousOn (fun t ↦ clampedAdjustedFluidVarField lam μ n ε R t p) (Icc 0 T) :=
  (hlam.sub continuousOn_const).prodMk ((hlam.add continuousOn_const).sub continuousOn_const)

/-- Unconditional uniqueness on $[0, T]$ for positive-variance solutions of `adjustedFluidVarField`,
requiring no continuity or sign hypotheses on $\lambda$, $\mu$, or $n$. -/
theorem adjustedFluidVar_unique_on_Icc {lam : ℝ → ℝ} {μ n T : ℝ} {w₀ : ℝ × ℝ}
    {w₁ w₂ : ℝ → ℝ × ℝ} (hw₁ : IsAdjustedFluidVarSolutionOn lam μ n T w₀ w₁)
    (hw₂ : IsAdjustedFluidVarSolutionOn lam μ n T w₀ w₂)
    (hpos₁ : ∀ t ∈ Icc 0 T, 0 < (w₁ t).2) (hpos₂ : ∀ t ∈ Icc 0 T, 0 < (w₂ t).2) :
    EqOn w₁ w₂ (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨t_min, ht_min, hmin_le⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT)
      ((continuous_snd.comp_continuousOn hw₁.continuousOn).inf
        (continuous_snd.comp_continuousOn hw₂.continuousOn))
    obtain ⟨t_max, ht_max, hmax_ge⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
      ((continuous_snd.comp_continuousOn hw₁.continuousOn).sup
        (continuous_snd.comp_continuousOn hw₂.continuousOn))
    have hmin_at : ∀ s ∈ Icc 0 T, min (w₁ t_min).2 (w₂ t_min).2 ≤ min (w₁ s).2 (w₂ s).2 := hmin_le
    have hmax_at : ∀ s ∈ Icc 0 T, max (w₁ s).2 (w₂ s).2 ≤ max (w₁ t_max).2 (w₂ t_max).2 := hmax_ge
    have hε_pos := lt_min (hpos₁ t_min ht_min) (hpos₂ t_min ht_min)
    have hεR : min (w₁ t_min).2 (w₂ t_min).2 ≤ max (w₁ t_max).2 (w₂ t_max).2 :=
      (hmin_at t_max ht_max).trans ((min_le_left _ _).trans (le_max_left _ _))
    refine ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ univ)
      (fun t _ ↦ (lipschitzWith_clampedAdjustedFluidVarField lam μ n hε_pos hεR t).lipschitzOnWith)
      hw₁.continuousOn (fun t ht ↦ ?_) (fun _ _ ↦ mem_univ _)
      hw₂.continuousOn (fun t ht ↦ ?_) (fun _ _ ↦ mem_univ _)
      (hw₁.apply_zero.trans hw₂.apply_zero.symm)
    · rw [clampedAdjustedFluidVarField_eq_of_mem
        ((hmin_at t ⟨ht.1, ht.2.le⟩).trans (min_le_left _ _))
        ((le_max_left _ _).trans (hmax_at t ⟨ht.1, ht.2.le⟩))]
      exact (hw₁.hasDerivWithinAt ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    · rw [clampedAdjustedFluidVarField_eq_of_mem
        ((hmin_at t ⟨ht.1, ht.2.le⟩).trans (min_le_right _ _))
        ((le_max_right _ _).trans (hmax_at t ⟨ht.1, ht.2.le⟩))]
      exact (hw₂.hasDerivWithinAt ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · exact fun _ ht ↦ absurd (ht.1.trans ht.2) hT

/-- Unconditional uniqueness on $[0, \infty)$ for positive-variance global solutions of
`adjustedFluidVarField`, requiring no continuity or sign hypotheses on $\lambda$, $\mu$, or $n$. -/
theorem adjustedFluidVar_unique_on_Ici {lam : ℝ → ℝ} {μ n : ℝ} {w₀ : ℝ × ℝ} {w₁ w₂ : ℝ → ℝ × ℝ}
    (hw₁ : IsGlobalODESolutionIci (adjustedFluidVarField lam μ n) w₀ w₁)
    (hw₂ : IsGlobalODESolutionIci (adjustedFluidVarField lam μ n) w₀ w₂)
    (hpos₁ : ∀ t ∈ Ici 0, 0 < (w₁ t).2) (hpos₂ : ∀ t ∈ Ici 0, 0 < (w₂ t).2) :
    EqOn w₁ w₂ (Ici 0) := fun t ht ↦
  adjustedFluidVar_unique_on_Icc (isAdjustedFluidVarSolutionOn_of_ici hw₁ t)
    (isAdjustedFluidVarSolutionOn_of_ici hw₂ t) (fun s hs ↦ hpos₁ s hs.1)
    (fun s hs ↦ hpos₂ s hs.1) ⟨ht, le_rfl⟩

private lemma glue_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {t₀ t₁ t₂ : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {α₁ α₂ : ℝ → E} (hjoin : α₂ t₁ = α₁ t₁)
    (hd₁ : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt α₁ (v t (α₁ t)) (Icc t₀ t₁) t)
    (hd₂ : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt α₂ (v t (α₂ t)) (Icc t₁ t₂) t) :
    let α : ℝ → E := fun t ↦ if t ≤ t₁ then α₁ t else α₂ t
    α t₀ = α₁ t₀ ∧ ∀ t ∈ Icc t₀ t₂, HasDerivWithinAt α (v t (α t)) (Icc t₀ t₂) t := by
  intro α
  have heq₁ : EqOn α α₁ (Icc t₀ t₁) := fun _ hs ↦ ite_eq_left hs.2
  have heq₂ : EqOn α α₂ (Icc t₁ t₂) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt <;> [simp [α, hjoin]; exact ite_eq_right hlt.not_ge]
  refine ⟨ite_eq_left ht₀₁, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₁ with hlt | rfl | hgt
  · exact ((heq₁ ⟨ht.1, hlt.le⟩).symm ▸ (hd₁ t ⟨ht.1, hlt.le⟩).congr_of_mem heq₁
      ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio t₁, Iio_mem_nhds hlt, fun _ hs ↦ ⟨hs.2.1, hs.1.le⟩⟩)
  · have hdl := (heq₁ ⟨ht₀₁, le_rfl⟩).symm ▸ (hd₁ t ⟨ht₀₁, le_rfl⟩).congr_of_mem heq₁ ⟨ht₀₁, le_rfl⟩
    have hdr := (heq₂ ⟨le_rfl, ht₁₂⟩).symm ▸ (hd₂ t ⟨le_rfl, ht₁₂⟩).congr_of_mem heq₂ ⟨le_rfl, ht₁₂⟩
    simpa only [Icc_union_Icc_eq_Icc ht₀₁ ht₁₂] using hdl.union hdr
  · exact ((heq₂ ⟨hgt.le, ht.2⟩).symm ▸ (hd₂ t ⟨hgt.le, ht.2⟩).congr_of_mem heq₂
      ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi t₁, Ioi_mem_nhds hgt, fun _ hs ↦ ⟨hs.1.le, hs.2.2⟩⟩)

private lemma exists_hasDerivWithinAt_Icc_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (v t))
    (hcont : ∀ x : E, ContinuousOn (fun t ↦ v t x) (Icc 0 T)) (x₀ : E) :
    ∃ α : ℝ → E, ContinuousOn α (Icc 0 T) ∧ α 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (v t (α t)) (Icc 0 T) t := by
  set N : ℕ := Nat.ceil (2 * (K : ℝ) * T) + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  set δ : ℝ := T / N
  have hδ_nn : 0 ≤ δ := div_nonneg hT hN_pos.le
  have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
    have hceil : 2 * (K : ℝ) * T ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [show (K : ℝ) * δ = ((K : ℝ) * T) / N by dsimp [δ]; ring, div_le_iff₀ hN_pos]; linarith
  have hind : ∀ k : ℕ, k ≤ N → ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc 0 ((k : ℝ) * δ), HasDerivWithinAt α (v t (α t)) (Icc 0 ((k : ℝ) * δ)) t := by
    intro k hk; induction k with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul] at ht ⊢
      have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
      rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]; simp
    | succ m ih =>
      obtain ⟨α₁, hα₁_0, hd₁⟩ := ih (Nat.le_of_succ_le hk)
      set t₁ : ℝ := (m : ℝ) * δ
      set t₂ : ℝ := ((m + 1 : ℕ) : ℝ) * δ
      have ht₀₁ : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg m) hδ_nn
      have ht₂_eq : t₂ = t₁ + δ := by dsimp [t₁, t₂]; push_cast; ring
      have ht₁₂ : t₁ ≤ t₂ := by linarith
      have ht₂_le_T : t₂ ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ_nn).trans_eq
          (mul_div_cancel₀ T hN_pos.ne')
      have hsub : Icc t₁ t₂ ⊆ Icc 0 T := fun _ hs ↦ ⟨ht₀₁.trans hs.1, hs.2.trans ht₂_le_T⟩
      obtain ⟨tm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁₂)
        (continuous_norm.comp_continuousOn ((hcont (α₁ t₁)).mono hsub))
      set M₀ : ℝ≥0 := ⟨‖v tm (α₁ t₁)‖, norm_nonneg _⟩
      set a : ℝ≥0 := 2 * M₀ * Real.toNNReal (t₂ - t₁)
      set L : ℝ≥0 := M₀ + K * a
      have hpl : IsPicardLindelof v ⟨t₁, ⟨le_rfl, ht₁₂⟩⟩ (α₁ t₁) a 0 L K := by
        refine ⟨fun t ht ↦ (hlip t (hsub ht)).lipschitzOnWith, fun x _ ↦ (hcont x).mono hsub,
          fun t ht x hx ↦ ?_, ?_⟩
        · have h1 : ‖v t (α₁ t₁)‖ ≤ M₀ := hmax ht
          exact ((norm_le_insert' (v t x) (v t (α₁ t₁))).trans_eq (by rw [dist_eq_norm])).trans
            ((add_le_add h1 (((hlip t (hsub ht)).dist_le_mul x (α₁ t₁)).trans
              (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg))).trans_eq
              (by push_cast [L]; rfl))
        · simp only [sub_self, NNReal.coe_zero, sub_zero, max_eq_left (sub_nonneg.mpr ht₁₂)]
          have ha_eq : (a : ℝ) = 2 * (M₀ : ℝ) * δ := by
            push_cast [a]; rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht₁₂), ht₂_eq,
              add_sub_cancel_left]
          have hL_eq : (L : ℝ) = (M₀ : ℝ) + (K : ℝ) * (a : ℝ) := by push_cast [L]; rfl
          rw [hL_eq, ht₂_eq, add_sub_cancel_left]; nlinarith [a.coe_nonneg, ha_eq]
      obtain ⟨α₂, hα₂_t₁, hd₂⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      obtain ⟨h0, hd⟩ := glue_hasDerivWithinAt_Icc ht₀₁ ht₁₂ hα₂_t₁ hd₁ hd₂
      exact ⟨fun t ↦ if t ≤ t₁ then α₁ t else α₂ t, h0.trans hα₁_0, hd⟩
  obtain ⟨α, hα0, hd⟩ := hind N le_rfl
  rw [show (N : ℝ) * δ = T from mul_div_cancel₀ T hN_pos.ne'] at hd
  exact ⟨α, HasDerivWithinAt.continuousOn hd, hα0, hd⟩

/-- Compact-horizon existence on $[0, T]$ ($T \ge 0$) for continuous $\lambda \ge 0$ on $[0, T]$,
$\mu \ge 0$, $n > 0$, $x_0 \ge 0$, and $u_0 > 0$, with $w(t)_1 \ge 0$ and $w(t)_2 > 0$. -/
theorem exists_adjustedFluidVar_solution_on_Icc {lam : ℝ → ℝ} {μ n T x₀ u₀ : ℝ}
    (hT : 0 ≤ T) (hlam_cont : ContinuousOn lam (Icc 0 T))
    (hlam_nn : ∀ t ∈ Icc 0 T, 0 ≤ lam t) (hμ : 0 ≤ μ) (hn : 0 < n)
    (hx₀ : 0 ≤ x₀) (hu₀ : 0 < u₀) :
    ∃ w : ℝ → ℝ × ℝ, IsAdjustedFluidVarSolutionOn lam μ n T (x₀, u₀) w ∧
      (∀ t ∈ Icc 0 T, 0 ≤ (w t).1) ∧ ∀ t ∈ Icc 0 T, 0 < (w t).2 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨fun _ ↦ (x₀, u₀), ⟨continuousOn_const, rfl, fun t ht ↦ ?_⟩,
      fun _ _ ↦ hx₀, fun _ _ ↦ hu₀⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
    rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]; simp
  · obtain ⟨t_max, _, hlam_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hT_pos.le) hlam_cont
    set M_lam : ℝ := max (lam t_max) 0
    set S_min : ℝ := (x₀ + u₀) * Real.exp (-2 * μ * T)
    have hS_pos : 0 < S_min := mul_pos (by linarith) (Real.exp_pos _)
    set m₀ : ℝ := min (S_min / 2) n
    have hm₀_pos : 0 < m₀ := lt_min (by positivity) hn
    set ε : ℝ := min (min (u₀ / 2) (S_min / 2)) (min ((m₀ / 5) ^ 2 * (2 * Real.pi)) (m₀ / 10))
    have hε_pos : 0 < ε := by positivity
    have hε_lt_u₀ : ε < u₀ := by
      linarith [show ε ≤ u₀ / 2 from (min_le_left _ _).trans (min_le_left _ _)]
    have hε_le_S : ε ≤ S_min / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hε_sqrt : √(ε / (2 * Real.pi)) ≤ m₀ / 5 :=
      (Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).mpr
        ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq (Real.sqrt_sq (by positivity))
    have hε_lin : 2 * ε ≤ m₀ / 5 := by
      linarith [show ε ≤ m₀ / 10 from (min_le_right _ _).trans (min_le_right _ _)]
    set R : ℝ := x₀ + u₀ + 2 * T * M_lam + 1
    have hεR : ε ≤ R := hε_lt_u₀.le.trans
      (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * T) (le_max_right (lam t_max) 0)])
    obtain ⟨w, hw_cont, hw0, hw_deriv⟩ := exists_hasDerivWithinAt_Icc_of_lipschitzWith hT_pos.le
      (fun t _ ↦ lipschitzWith_clampedAdjustedFluidVarField lam μ n hε_pos hεR t)
      (fun p ↦ continuousOn_clampedAdjustedFluidVarField hlam_cont μ n ε R p) (x₀, u₀)
    have hw_sum_d : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r ↦ (w r).1 + (w r).2)
        (2 * lam s - 2 * μ * (gaussianLocScaleCDF n (w s).1
          √(min (max (w s).2 ε) R) * min (max (w s).2 ε) R)) s := fun s hs ↦
      (((hasFDerivAt_fst.comp_hasDerivWithinAt s (hw_deriv s ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).add
        ((hasFDerivAt_snd.comp_hasDerivWithinAt s (hw_deriv s ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2))).congr_deriv
        (by
          simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            clampedAdjustedFluidVarField_fst, clampedAdjustedFluidVarField_snd]; ring)
    have hx_nn : ∀ t ∈ Icc 0 T, 0 ≤ (w t).1 := fun t ht ↦ by
      have hlb := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (f := fun r ↦ (w r).1)
        (q := fun _ ↦ μ) ht.1
        (continuous_fst.comp_continuousOn (hw_cont.mono (Icc_subset_Icc_right ht.2)))
        continuousOn_const intervalIntegrable_const
        (fun s hs ↦ (hasFDerivAt_fst.comp_hasDerivWithinAt s
          (hw_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) fun s hs ↦ by
          have hd := sub_nonneg.mpr (gaussianSmoothedMin_le_left n (w s).1 (min (max (w s).2 ε) R))
          change 0 ≤ lam s - μ * gaussianSmoothedMin n (w s).1 (min (max (w s).2 ε) R) + μ * (w s).1
          linarith [mul_nonneg hμ hd, hlam_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      rw [hw0] at hlb; exact (mul_nonneg hx₀ (Real.exp_pos _).le).trans hlb
    have hsum_ub : ∀ t ∈ Icc 0 T, (w t).1 + (w t).2 ≤ x₀ + u₀ + 2 * t * M_lam := fun t ht ↦ by
      have hsub := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le
        (f := fun r ↦ (w r).1 + (w r).2) (C := 2 * M_lam)
        ((continuous_fst.add continuous_snd).comp_continuousOn
          (hw_cont.mono (Icc_subset_Icc_right ht.2)))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hw_sum_d s ⟨hs.1, hs.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hw_sum_d s ⟨hs.1, hs.2.trans_le ht.2⟩).deriv]
          have hdamp : 0 ≤ 2 * μ * (gaussianLocScaleCDF n (w s).1
              √(min (max (w s).2 ε) R) * min (max (w s).2 ε) R) :=
            mul_nonneg (by positivity) (mul_nonneg (gaussianLocScaleCDF_nonneg _ _ _)
              (hε_pos.le.trans (le_min (le_max_right _ _) hεR)))
          linarith [(hlam_max ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans (le_max_left (lam t_max) 0)])
        0 ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩ ht.1
      rw [hw0] at hsub; linarith
    have hu_ge_ε : ∀ t ∈ Icc 0 T, ε ≤ (w t).2 := fun t ht ↦ by
      rcases eq_or_lt_of_le hμ with rfl | hμ_pos
      · have hge : (w 0).2 ≤ (w t).2 := monotoneOn_of_hasDerivWithinAt_nonneg (f := fun r ↦ (w r).2)
          (f' := lam) (convex_Icc 0 t)
          (continuous_snd.comp_continuousOn (hw_cont.mono (Icc_subset_Icc_right ht.2)))
          (fun s hs ↦ by
            rw [interior_Icc] at hs ⊢
            exact ((hasFDerivAt_snd.comp_hasDerivWithinAt s
              (hw_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).mono
              (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).congr_deriv (by simp))
          (fun s hs ↦ by rw [interior_Icc] at hs; exact hlam_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
        rw [hw0] at hge; exact hε_lt_u₀.le.trans hge
      · by_contra hu_lt
        refine not_le_of_deriv_pos_at_hit (u := fun r ↦ (w r).2) ht.1
          (continuous_snd.comp_continuousOn (hw_cont.mono (Icc_subset_Icc_right ht.2)))
          (by rw [hw0]; exact hε_lt_u₀) (lt_of_not_ge hu_lt).le
          fun t₁ ⟨ht₁_pos, ht₁_le_t⟩ hu_t₁ hu_ge_on ↦ ?_
        have ht₁_le_T : t₁ ≤ T := ht₁_le_t.trans ht.2
        have hlb := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg
          (f := fun r ↦ (w r).1 + (w r).2) (q := fun _ ↦ 2 * μ) ht₁_pos.le
          ((continuous_fst.add continuous_snd).comp_continuousOn
            (hw_cont.mono (Icc_subset_Icc_right ht₁_le_T)))
          continuousOn_const intervalIntegrable_const
          (fun s hs ↦ hw_sum_d s ⟨hs.1, hs.2.trans_le ht₁_le_T⟩) fun s hs ↦ by
            have hcl_le : min (max (w s).2 ε) R ≤ (w s).2 := by
              rw [max_eq_left (hu_ge_on s ⟨hs.1.le, hs.2.le⟩)]; exact min_le_left _ _
            have hcdf : gaussianLocScaleCDF n (w s).1 √(min (max (w s).2 ε) R) *
                min (max (w s).2 ε) R ≤ (w s).1 + (w s).2 :=
              (mul_le_mul_of_nonneg_right (gaussianLocScaleCDF_le_one _ _ _)
                (hε_pos.le.trans (le_min (le_max_right _ _) hεR))).trans
                (by linarith [hx_nn s ⟨hs.1.le, hs.2.le.trans ht₁_le_T⟩])
            linarith [mul_le_mul_of_nonneg_left hcdf (by positivity : 0 ≤ 2 * μ),
              hlam_nn s ⟨hs.1.le, hs.2.le.trans ht₁_le_T⟩]
        simp only [hw0, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlb
        have hS_lb : S_min ≤ (w t₁).1 + (w t₁).2 :=
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (by linarith : 0 ≤ x₀ + u₀)).trans hlb
        have hmin_ge : m₀ ≤ min (w t₁).1 n := min_le_min_right n (by linarith)
        have hG_ge : 4 * m₀ / 5 ≤ gaussianSmoothedMin n (w t₁).1 ε := by
          linarith [min_sub_gaussianSmoothedMin_le hε_pos.le n (w t₁).1]
        have hdamp_le : 2 * μ * (gaussianLocScaleCDF n (w t₁).1 √ε * ε) ≤ 2 * μ * ε := by
          have hc := mul_le_mul_of_nonneg_right (gaussianLocScaleCDF_le_one n (w t₁).1 √ε) hε_pos.le
          rw [one_mul] at hc; exact mul_le_mul_of_nonneg_left hc (by positivity)
        refine ⟨lam t₁ + μ * gaussianSmoothedMin n (w t₁).1 ε -
          2 * μ * (gaussianLocScaleCDF n (w t₁).1 √ε * ε), ?_,
          ((hasFDerivAt_snd.comp_hasDerivWithinAt t₁ (hw_deriv t₁ ⟨ht₁_pos.le, ht₁_le_T⟩)).mono
            (Icc_subset_Icc_right ht₁_le_T)).congr_deriv (by simp [hu_t₁, min_eq_left hεR])⟩
        nlinarith [mul_le_mul_of_nonneg_left hG_ge hμ_pos.le, hlam_nn t₁ ⟨ht₁_pos.le, ht₁_le_T⟩]
    have hu_le_R : ∀ t ∈ Icc 0 T, (w t).2 ≤ R := fun t ht ↦ by
      have h3 : 2 * t * M_lam ≤ 2 * T * M_lam :=
        mul_le_mul_of_nonneg_right (by linarith [ht.2]) (le_max_right _ _)
      dsimp [R]; linarith [hsum_ub t ht, hx_nn t ht]
    refine ⟨w, ⟨hw_cont, hw0, fun t ht ↦ ?_⟩, hx_nn, fun t ht ↦ hε_pos.trans_le (hu_ge_ε t ht)⟩
    rw [← clampedAdjustedFluidVarField_eq_of_mem (hu_ge_ε t ht) (hu_le_R t ht)]
    exact hw_deriv t ht

/-- Global Cauchy–Lipschitz existence, positivity, and uniqueness on $[0, \infty)$ when $\lambda$ is
continuous and nonnegative on $[0, \infty)$, $\mu \ge 0$, $n > 0$, $x_0 \ge 0$, and $u_0 > 0$. -/
theorem exists_unique_adjustedFluidVar_solution {lam : ℝ → ℝ} {μ n x₀ u₀ : ℝ}
    (hlam_cont : ContinuousOn lam (Ici 0)) (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t)
    (hμ : 0 ≤ μ) (hn : 0 < n) (hx₀ : 0 ≤ x₀) (hu₀ : 0 < u₀) :
    ∃ w : ℝ → ℝ × ℝ, IsNonnegAdjustedODESolutionIci lam μ n (x₀, u₀) w ∧
      (∀ t ∈ Ici 0, 0 ≤ (w t).1) ∧ (∀ t ∈ Ici 0, 0 < (w t).2) ∧
      ∀ w' : ℝ → ℝ × ℝ, IsNonnegAdjustedODESolutionIci lam μ n (x₀, u₀) w' →
        EqOn w' w (Ici 0) := by
  have hex_Icc : ∀ T : ℝ, 0 ≤ T → ∃ wT : ℝ → ℝ × ℝ,
      IsAdjustedFluidVarSolutionOn lam μ n T (x₀, u₀) wT ∧
        (∀ t ∈ Icc 0 T, 0 ≤ (wT t).1) ∧ ∀ t ∈ Icc 0 T, 0 < (wT t).2 :=
    fun T hT ↦ exists_adjustedFluidVar_solution_on_Icc hT
      (hlam_cont.mono Icc_subset_Ici_self) (fun t ht ↦ hlam_nn t ht.1) hμ hn hx₀ hu₀
  have hmax_nn : ∀ t : ℝ, 0 ≤ max t 1 := fun t ↦ zero_le_one.trans (le_max_right t 1)
  let w : ℝ → ℝ × ℝ := fun t ↦ Classical.choose (hex_Icc (max t 1) (hmax_nn t)) t
  have hw_eq_on : ∀ T ≥ 0, ∀ (wT : ℝ → ℝ × ℝ), IsAdjustedFluidVarSolutionOn lam μ n T (x₀, u₀) wT →
      (∀ t ∈ Icc 0 T, 0 < (wT t).2) → EqOn w wT (Icc 0 T) := fun T _ wT hwT hposT t ht ↦ by
    have hw₁ := Classical.choose_spec (hex_Icc (max t 1) (hmax_nn t))
    have hw₂ := Classical.choose_spec
      (hex_Icc (max (max t 1) T) ((hmax_nn t).trans (le_max_left _ _)))
    exact (adjustedFluidVar_unique_on_Icc hw₁.1 (hw₂.1.mono (le_max_left _ _)) hw₁.2.2
      (fun s hs ↦ hw₂.2.2 s ⟨hs.1, hs.2.trans (le_max_left _ _)⟩) ⟨ht.1, le_max_left t 1⟩).trans
      (adjustedFluidVar_unique_on_Icc (hw₂.1.mono (le_max_right _ _)) hwT
        (fun s hs ↦ hw₂.2.2 s ⟨hs.1, hs.2.trans (le_max_right _ _)⟩) hposT ht)
  have hw0 : w 0 = (x₀, u₀) := let hw₁ := Classical.choose_spec (hex_Icc 1 zero_le_one)
    (hw_eq_on 1 zero_le_one _ hw₁.1 hw₁.2.2 ⟨le_rfl, zero_le_one⟩).trans hw₁.1.apply_zero
  have hw_deriv : ∀ t ∈ Ici 0,
      HasDerivWithinAt w (adjustedFluidVarField lam μ n t (w t)) (Ici 0) t := fun t ht ↦ by
      have hwT := Classical.choose_spec (hex_Icc (t + 1) (by linarith [mem_Ici.mp ht]))
      have heq := hw_eq_on (t + 1) (by linarith [mem_Ici.mp ht]) _ hwT.1 hwT.2.2
      have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
      exact ((heq ht_mem).symm ▸ (hwT.1.hasDerivWithinAt ht_mem).congr_of_mem heq
        ht_mem).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩)
  have hw_fst : ∀ t ∈ Ici 0, 0 ≤ (w t).1 :=
    fun t ht ↦ (Classical.choose_spec (hex_Icc (max t 1) (hmax_nn t))).2.1 t ⟨ht, le_max_left t 1⟩
  have hw_snd : ∀ t ∈ Ici 0, 0 < (w t).2 :=
    fun t ht ↦ (Classical.choose_spec (hex_Icc (max t 1) (hmax_nn t))).2.2 t ⟨ht, le_max_left t 1⟩
  have hw_sol : IsNonnegAdjustedODESolutionIci lam μ n (x₀, u₀) w :=
    ⟨⟨HasDerivWithinAt.continuousOn hw_deriv, hw0, hw_deriv⟩, fun t ht ↦ (hw_snd t ht).le⟩
  exact ⟨w, hw_sol, hw_fst, hw_snd, fun w' hw' ↦ adjustedFluidVar_unique_on_Ici hw'.1 hw_sol.1
    (fun t ht ↦ adjustedFluidVar_var_pos_of_pos hlam_nn hμ hn hx₀ hu₀ hw' ht) hw_snd⟩

/-- Canonical global trajectory on $[0, \infty)$ for `adjustedFluidVarField` from $(x_0, u_0)$. -/
noncomputable def adjustedFluidVarSolution {lam : ℝ → ℝ} {μ n x₀ u₀ : ℝ}
    (hlam_cont : ContinuousOn lam (Ici 0)) (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t)
    (hμ : 0 ≤ μ) (hn : 0 < n) (hx₀ : 0 ≤ x₀) (hu₀ : 0 < u₀) : ℝ → ℝ × ℝ :=
  Classical.choose (exists_unique_adjustedFluidVar_solution hlam_cont hlam_nn hμ hn hx₀ hu₀)
section CanonicalAdjustedSolution
variable {lam : ℝ → ℝ} {μ n x₀ u₀ : ℝ} (hlam_cont : ContinuousOn lam (Ici 0))
  (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hμ : 0 ≤ μ) (hn : 0 < n) (hx₀ : 0 ≤ x₀) (hu₀ : 0 < u₀)
/-- Definitional equation for `ProbabilityTheory.adjustedFluidVarSolution`. -/
lemma adjustedFluidVarSolution_def : adjustedFluidVarSolution hlam_cont hlam_nn hμ hn hx₀ hu₀ =
    Classical.choose (exists_unique_adjustedFluidVar_solution hlam_cont hlam_nn hμ hn hx₀ hu₀) :=
  rfl

/-- `adjustedFluidVarSolution` satisfies `IsNonnegAdjustedODESolutionIci`. -/
theorem adjustedFluidVarSolution_isNonnegAdjustedODESolutionIci :
    IsNonnegAdjustedODESolutionIci lam μ n (x₀, u₀)
      (adjustedFluidVarSolution hlam_cont hlam_nn hμ hn hx₀ hu₀) :=
  (Classical.choose_spec
    (exists_unique_adjustedFluidVar_solution hlam_cont hlam_nn hμ hn hx₀ hu₀)).1

/-- `adjustedFluidVarSolution` satisfies `IsGlobalODESolutionIci`. -/
theorem adjustedFluidVarSolution_isGlobalODESolutionIci :
    IsGlobalODESolutionIci (adjustedFluidVarField lam μ n) (x₀, u₀)
      (adjustedFluidVarSolution hlam_cont hlam_nn hμ hn hx₀ hu₀) :=
  (adjustedFluidVarSolution_isNonnegAdjustedODESolutionIci hlam_cont hlam_nn hμ hn hx₀ hu₀).1

/-- Initial-value identity $w(0) = (x_0, u_0)$ for `adjustedFluidVarSolution`. -/
@[simp, grind =] theorem adjustedFluidVarSolution_apply_zero :
    adjustedFluidVarSolution hlam_cont hlam_nn hμ hn hx₀ hu₀ 0 = (x₀, u₀) :=
  (adjustedFluidVarSolution_isNonnegAdjustedODESolutionIci hlam_cont hlam_nn hμ hn hx₀ hu₀).1.2.1

/-- Fluid-coordinate nonnegativity $0 \le x(t)$ on $[0, \infty)$ for `adjustedFluidVarSolution`. -/
theorem adjustedFluidVarSolution_fst_nonneg {t : ℝ} (ht : t ∈ Ici 0) :
    0 ≤ (adjustedFluidVarSolution hlam_cont hlam_nn hμ hn hx₀ hu₀ t).1 :=
  adjustedFluidVar_fst_nonneg hlam_nn hμ hx₀
    (adjustedFluidVarSolution_isNonnegAdjustedODESolutionIci hlam_cont hlam_nn hμ hn hx₀ hu₀) ht

/-- Strict variance positivity $0 < u(t)$ on $[0, \infty)$ for `adjustedFluidVarSolution`. -/
theorem adjustedFluidVarSolution_snd_pos {t : ℝ} (ht : t ∈ Ici 0) :
    0 < (adjustedFluidVarSolution hlam_cont hlam_nn hμ hn hx₀ hu₀ t).2 :=
  adjustedFluidVar_var_pos_of_pos hlam_nn hμ hn hx₀ hu₀
    (adjustedFluidVarSolution_isNonnegAdjustedODESolutionIci hlam_cont hlam_nn hμ hn hx₀ hu₀) ht

/-- Uniqueness against `adjustedFluidVarSolution` on $[0, \infty)$. -/
theorem eqOn_adjustedFluidVarSolution {w' : ℝ → ℝ × ℝ}
    (hw' : IsNonnegAdjustedODESolutionIci lam μ n (x₀, u₀) w') :
    EqOn w' (adjustedFluidVarSolution hlam_cont hlam_nn hμ hn hx₀ hu₀) (Ici 0) :=
  adjustedFluidVar_unique_on_Ici hw'.1
    (adjustedFluidVarSolution_isGlobalODESolutionIci hlam_cont hlam_nn hμ hn hx₀ hu₀)
    (fun _ hs ↦ adjustedFluidVar_var_pos_of_pos hlam_nn hμ hn hx₀ hu₀ hw' hs)
    (fun _ hs ↦ adjustedFluidVarSolution_snd_pos hlam_cont hlam_nn hμ hn hx₀ hu₀ hs)
end CanonicalAdjustedSolution
/-- Existence of a curve satisfying `ProbabilityTheory.IsNonnegAdjustedODESolutionIci`. -/
theorem exists_isNonnegAdjustedODESolutionIci :
    ∃ w : ℝ → ℝ × ℝ, IsNonnegAdjustedODESolutionIci (fun _ ↦ 1) 1 1 (1, 1) w :=
  ⟨_, adjustedFluidVarSolution_isNonnegAdjustedODESolutionIci continuousOn_const
    (fun _ _ ↦ zero_le_one) zero_le_one zero_lt_one zero_le_one zero_lt_one⟩

/-- Existence of a solution in `ProbabilityTheory.IsAdjustedFluidVarSolutionOn` on $[0, 1]$. -/
theorem exists_isAdjustedFluidVarSolutionOn :
    ∃ w : ℝ → ℝ × ℝ, IsAdjustedFluidVarSolutionOn (fun _ ↦ 1) 1 1 1 (1, 1) w :=
  ⟨_, isAdjustedFluidVarSolutionOn_of_ici exists_isNonnegAdjustedODESolutionIci.choose_spec.1 1⟩
end ClampedUniquenessAndWellPosedness
section RemainingCustomerAndInfiniteServer
/-- Global well-posedness for `remainingFluidVarField` ($\mu, z_0 \ge 0$ and $n, v_0 > 0$). -/
theorem exists_unique_remainingFluidVar_solution {μ n z₀ v₀ : ℝ}
    (hμ : 0 ≤ μ) (hn : 0 < n) (hz₀ : 0 ≤ z₀) (hv₀ : 0 < v₀) :
    ∃ w : ℝ → ℝ × ℝ, IsNonnegAdjustedODESolutionIci (fun _ ↦ 0) μ n (z₀, v₀) w ∧
      (∀ t ∈ Ici 0, 0 ≤ (w t).1) ∧ (∀ t ∈ Ici 0, 0 < (w t).2) ∧
      ∀ w' : ℝ → ℝ × ℝ,
        IsNonnegAdjustedODESolutionIci (fun _ ↦ 0) μ n (z₀, v₀) w' → EqOn w' w (Ici 0) :=
  exists_unique_adjustedFluidVar_solution continuousOn_const (fun _ _ ↦ le_rfl) hμ hn hz₀ hv₀

/-- Canonical global trajectory on $[0, \infty)$ for `ProbabilityTheory.remainingFluidVarField`. -/
noncomputable def remainingFluidVarSolution {μ n z₀ v₀ : ℝ}
    (hμ : 0 ≤ μ) (hn : 0 < n) (hz₀ : 0 ≤ z₀) (hv₀ : 0 < v₀) : ℝ → ℝ × ℝ :=
  adjustedFluidVarSolution (lam := fun _ ↦ 0) continuousOn_const (fun _ _ ↦ le_rfl) hμ hn hz₀ hv₀
section CanonicalRemainingSolution
variable {μ n z₀ v₀ : ℝ} (hμ : 0 ≤ μ) (hn : 0 < n) (hz₀ : 0 ≤ z₀) (hv₀ : 0 < v₀)
/-- Definitional equation for `ProbabilityTheory.remainingFluidVarSolution`. -/
lemma remainingFluidVarSolution_def : remainingFluidVarSolution hμ hn hz₀ hv₀ =
    adjustedFluidVarSolution (lam := fun _ ↦ 0) continuousOn_const (fun _ _ ↦ le_rfl)
      hμ hn hz₀ hv₀ := rfl

/-- `remainingFluidVarSolution` satisfies `IsNonnegAdjustedODESolutionIci` at $\lambda \equiv 0$. -/
theorem remainingFluidVarSolution_isNonnegAdjustedODESolutionIci :
    IsNonnegAdjustedODESolutionIci (fun _ ↦ 0) μ n (z₀, v₀)
      (remainingFluidVarSolution hμ hn hz₀ hv₀) :=
  adjustedFluidVarSolution_isNonnegAdjustedODESolutionIci continuousOn_const (fun _ _ ↦ le_rfl)
    hμ hn hz₀ hv₀

/-- `remainingFluidVarSolution` satisfies `IsGlobalODESolutionIci` for `remainingFluidVarField`. -/
theorem remainingFluidVarSolution_isGlobalODESolutionIci :
    IsGlobalODESolutionIci (remainingFluidVarField μ n) (z₀, v₀)
      (remainingFluidVarSolution hμ hn hz₀ hv₀) :=
  (remainingFluidVarSolution_isNonnegAdjustedODESolutionIci hμ hn hz₀ hv₀).1

/-- Initial-value identity $w(0) = (z_0, v_0)$ for `remainingFluidVarSolution`. -/
@[simp, grind =] theorem remainingFluidVarSolution_apply_zero :
    remainingFluidVarSolution hμ hn hz₀ hv₀ 0 = (z₀, v₀) :=
  adjustedFluidVarSolution_apply_zero continuousOn_const (fun _ _ ↦ le_rfl) hμ hn hz₀ hv₀

/-- Fluid nonnegativity $0 \le z_a(t)$ on $[0, \infty)$ for `remainingFluidVarSolution`. -/
theorem remainingFluidVarSolution_fst_nonneg {t : ℝ} (ht : t ∈ Ici 0) :
    0 ≤ (remainingFluidVarSolution hμ hn hz₀ hv₀ t).1 :=
  adjustedFluidVarSolution_fst_nonneg continuousOn_const (fun _ _ ↦ le_rfl) hμ hn hz₀ hv₀ ht

/-- Strict variance positivity $0 < v(t)$ on $[0, \infty)$ for `remainingFluidVarSolution`. -/
theorem remainingFluidVarSolution_snd_pos {t : ℝ} (ht : t ∈ Ici 0) :
    0 < (remainingFluidVarSolution hμ hn hz₀ hv₀ t).2 :=
  adjustedFluidVarSolution_snd_pos continuousOn_const (fun _ _ ↦ le_rfl) hμ hn hz₀ hv₀ ht

/-- Uniqueness of nonnegative-variance solutions against `remainingFluidVarSolution`. -/
theorem eqOn_remainingFluidVarSolution {w' : ℝ → ℝ × ℝ}
    (hw' : IsGlobalODESolutionIci (remainingFluidVarField μ n) (z₀, v₀) w')
    (hnn : ∀ t ∈ Ici 0, 0 ≤ (w' t).2) :
    EqOn w' (remainingFluidVarSolution hμ hn hz₀ hv₀) (Ici 0) :=
  eqOn_adjustedFluidVarSolution continuousOn_const (fun _ _ ↦ le_rfl) hμ hn hz₀ hv₀ ⟨hw', hnn⟩
end CanonicalRemainingSolution
/-- Strict decay of $z_a(t)$ on $[0, T]$ when $\mu > 0$ and $G(n, z_a, v) > 0$ on $(0, T)$. -/
theorem remainingFluidVar_strictAntiOn {μ n T : ℝ} {w₀ : ℝ × ℝ} {w : ℝ → ℝ × ℝ}
    (hμ : 0 < μ) (hw : IsGlobalODESolutionIci (remainingFluidVarField μ n) w₀ w)
    (hG_pos : ∀ t ∈ Ioo 0 T, 0 < gaussianSmoothedMin n (w t).1 (w t).2) :
    StrictAntiOn (fun t ↦ (w t).1) (Icc 0 T) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 T)
    (continuous_fst.comp_continuousOn (hw.continuousOn_Icc T)) (by
      rw [interior_Icc]; intro t ht
      have hd : HasDerivAt (fun r ↦ (w r).1) (-(μ * gaussianSmoothedMin n (w t).1 (w t).2)) t :=
        ((hasFDerivAt_fst.comp_hasDerivWithinAt t (hw.hasDerivWithinAt ht.1.le)).hasDerivAt
          (Ici_mem_nhds ht.1)).congr_deriv (remainingFluidVarField_fst μ n t (w t))
      rw [hd.deriv]; exact neg_neg_of_pos (mul_pos hμ (hG_pos t ht)))

/-- Exponential envelope $w_{0,1}\,e^{-\mu t} \le z_a(t)$ on $[0, \infty)$ when $\mu \ge 0$. -/
theorem remainingFluidVar_mul_exp_le {μ n : ℝ} {w₀ : ℝ × ℝ} {w : ℝ → ℝ × ℝ}
    (hμ : 0 ≤ μ) (hw : IsGlobalODESolutionIci (remainingFluidVarField μ n) w₀ w)
    {t : ℝ} (ht : t ∈ Ici 0) : w₀.1 * Real.exp (-μ * t) ≤ (w t).1 := by
  have hlb := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (f := fun r ↦ (w r).1)
    (q := fun _ ↦ μ) ht (continuous_fst.comp_continuousOn (hw.continuousOn_Icc t))
    continuousOn_const intervalIntegrable_const
    (fun s hs ↦ ((hasFDerivAt_fst.comp_hasDerivWithinAt s (hw.hasDerivWithinAt hs.1.le)).hasDerivAt
      (Ici_mem_nhds hs.1)).congr_deriv (remainingFluidVarField_fst μ n s (w s)))
    fun s _ ↦ by
      nlinarith [mul_nonneg hμ (sub_nonneg.mpr (gaussianSmoothedMin_le_left n (w s).1 (w s).2))]
  simpa [hw.apply_zero, intervalIntegral.integral_const, mul_comm] using hlb

/-- Infinite-server equality $x(t) = u(t)$ on $[0, \infty)$ when $w(0) = (x_0, x_0)$. -/
theorem infiniteServerFluidVar_eq_of_eq {lam : ℝ → ℝ} {μ x₀ : ℝ} {w : ℝ → ℝ × ℝ}
    (hw : IsGlobalODESolutionIci (infiniteServerFluidVarField lam μ) (x₀, x₀) w)
    {t : ℝ} (ht : t ∈ Ici 0) : (w t).1 = (w t).2 := by
  linarith [eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s ↦ (w s).2 - (w s).1) (f' := fun s ↦ -(2 * μ * ((w s).2 - (w s).1))) (K := |2 * μ|)
    ((continuous_snd.sub continuous_fst).comp_continuousOn (hw.continuousOn_Icc t))
    (fun s hs ↦ ((hasFDerivAt_snd.comp_hasDerivWithinAt s (hw.hasDerivWithinAt_Ici hs.1)).sub
      (hasFDerivAt_fst.comp_hasDerivWithinAt s (hw.hasDerivWithinAt_Ici hs.1))).congr_deriv
      (by
        simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          infiniteServerFluidVarField_fst, infiniteServerFluidVarField_snd]; ring))
    (by simp [hw.apply_zero])
    (fun s _ ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul]) t ⟨ht, le_rfl⟩]

/-- Compact-uniform convergence of `adjustedFluidVarField` to `infiniteServerFluidVarField` on
$\mathbb{R} \times K$ as $n \to +\infty$ for compact $K \subseteq \mathbb{R}^2$. -/
theorem tendstoUniformlyOn_adjustedFluidVarField_atTop (lam : ℝ → ℝ) (μ : ℝ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (q : ℝ × ℝ × ℝ) ↦ adjustedFluidVarField lam μ n q.1 q.2)
      (fun q ↦ infiniteServerFluidVarField lam μ q.1 q.2) atTop (univ ×ˢ K) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set C : ℝ := 3 * |μ| + 1
  have hC : 0 < C := by positivity
  set η : ℝ := ε / C
  have hη : 0 < η := div_pos hε hC
  have hCη : C * η = ε := mul_div_cancel₀ ε hC.ne'
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_gaussianSmoothedMin_threshold_atTop hK) η hη,
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_gaussianLocScaleCDF_mul_threshold_atTop hK) η hη]
    with n hnG hnD q hq
  have hG_le : |gaussianSmoothedMin n q.2.1 q.2.2 - q.2.1| ≤ η := by
    simpa [Real.dist_eq, abs_sub_comm] using (hnG q.2 hq.2).le
  have hD_le : |gaussianLocScaleCDF n q.2.1 √q.2.2 * q.2.2 - q.2.2| ≤ η := by
    simpa [Real.dist_eq, abs_sub_comm] using (hnD q.2 hq.2).le
  have hd : infiniteServerFluidVarField lam μ q.1 q.2 - adjustedFluidVarField lam μ n q.1 q.2 =
      (μ * (gaussianSmoothedMin n q.2.1 q.2.2 - q.2.1),
        -(μ * (gaussianSmoothedMin n q.2.1 q.2.2 - q.2.1)) +
          2 * μ * (gaussianLocScaleCDF n q.2.1 √q.2.2 * q.2.2 - q.2.2)) := by ext <;> simp <;> ring
  rw [dist_eq_norm, hd, Prod.norm_mk]; refine max_lt ?_ ?_
  · rw [Real.norm_eq_abs, abs_mul]; linarith [mul_le_mul_of_nonneg_left hG_le (abs_nonneg μ),
      mul_lt_mul_of_pos_right (show |μ| < C by dsimp [C]; linarith [abs_nonneg μ]) hη]
  · rw [Real.norm_eq_abs]
    have h1 : |-(μ * (gaussianSmoothedMin n q.2.1 q.2.2 - q.2.1)) +
        2 * μ * (gaussianLocScaleCDF n q.2.1 √q.2.2 * q.2.2 - q.2.2)| ≤
        |μ| * η + 2 * |μ| * η := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hG_le (abs_nonneg μ))
        (mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ 2 * |μ|))
    linarith [mul_lt_mul_of_pos_right (show 3 * |μ| < C by dsimp [C]; linarith) hη]

/-- Compact-horizon uniform convergence of trajectories $w_n \to w_\infty$ on $[0, T]$ ($T \ge 0$)
as $n \to +\infty$ when $\lambda$ is continuous on $[0, T]$ and nonnegative on $[0, \infty)$,
$\mu \ge 0$, and $w_{0,1} \ge 0$. -/
theorem tendstoUniformlyOn_adjustedFluidVar_solution_atTop {lam : ℝ → ℝ} {μ T : ℝ}
    (hT : 0 ≤ T) (hlam_cont : ContinuousOn lam (Icc 0 T))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hμ : 0 ≤ μ) {w₀ : ℝ × ℝ} (hx₀ : 0 ≤ w₀.1)
    {w : ℝ → ℝ → ℝ × ℝ} {w_inf : ℝ → ℝ × ℝ}
    (hw : ∀ᶠ n in atTop, IsNonnegAdjustedODESolutionIci lam μ n w₀ (w n))
    (hwinf : IsGlobalODESolutionIci (infiniteServerFluidVarField lam μ) w₀ w_inf) :
    TendstoUniformlyOn w w_inf atTop (Icc 0 T) := by
  obtain ⟨t_max, _, hlam_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hlam_cont
  set M_lam : ℝ := max (lam t_max) 0
  set B_box : ℝ := w₀.1 + max w₀.2 0 + 2 * T * M_lam
  set K_box : Set (ℝ × ℝ) := Icc 0 B_box ×ˢ Icc 0 B_box
  have hfield := tendstoUniformlyOn_adjustedFluidVarField_atTop lam μ
    (isCompact_Icc.prod isCompact_Icc : IsCompact K_box)
  set K_lip : ℝ≥0 := Real.toNNReal (3 * |μ|)
  have hv_lip : ∀ t : ℝ, LipschitzWith K_lip (infiniteServerFluidVarField lam μ t) := fun t ↦ by
    rw [lipschitzWith_iff_dist_le_mul]; intro p₁ p₂
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have hx : |μ| * |p₁.1 - p₂.1| ≤ |μ| * ‖p₁ - p₂‖ :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg μ)
    have hu : 2 * |μ| * |p₁.2 - p₂.2| ≤ 2 * |μ| * ‖p₁ - p₂‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hd : infiniteServerFluidVarField lam μ t p₁ - infiniteServerFluidVarField lam μ t p₂ =
        (-(μ * (p₁.1 - p₂.1)), μ * (p₁.1 - p₂.1) - 2 * μ * (p₁.2 - p₂.2)) := by
      ext <;> simp <;> ring
    rw [hd, Prod.norm_mk]; refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, abs_neg, abs_mul]
      linarith [show 0 ≤ |μ| * ‖p₁ - p₂‖ by positivity]
    · rw [Real.norm_eq_abs]
      refine ((abs_sub _ _).trans ?_).trans ((add_le_add hx hu).trans_eq (by ring))
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨η, hη, hgb_ball⟩ := Metric.continuousAt_iff.mp
    (gronwallBound_continuous_ε 0 K_lip T).continuousAt ε hε
  set δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  have hgb_T : gronwallBound 0 K_lip δ T < ε := by
    have hdist := hgb_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact half_lt_self hη)
    rw [gronwallBound_ε0_δ0, Real.dist_eq, sub_zero] at hdist; exact (le_abs_self _).trans_lt hdist
  filter_upwards [hw, Metric.tendstoUniformlyOn_iff.mp hfield δ hδ] with n hwn hn_field t ht
  have hmem_box : ∀ s ∈ Icc 0 T, w n s ∈ K_box := fun s hs ↦ by
    have h1 := adjustedFluidVar_sum_le (M := M_lam) hμ
      (fun r hr ↦ (hlam_max hr).trans (le_max_left (lam t_max) 0)) hwn hs
    have h3 : 2 * s * M_lam ≤ 2 * T * M_lam :=
      mul_le_mul_of_nonneg_right (by linarith [hs.2]) (le_max_right _ _)
    have hB : B_box = w₀.1 + max w₀.2 0 + 2 * T * M_lam := rfl
    have hx_s := adjustedFluidVar_fst_nonneg hlam_nn hμ hx₀ hwn hs.1
    exact ⟨⟨hx_s, by linarith [hwn.2 s hs.1, le_max_left w₀.2 0]⟩,
      ⟨hwn.2 s hs.1, by linarith [le_max_left w₀.2 0]⟩⟩
  have hdist_le := dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ ↦ univ)
    (fun s _ ↦ (hv_lip s).lipschitzOnWith) (hwn.1.continuousOn_Icc T)
    (fun s hs ↦ hwn.1.hasDerivWithinAt_Ici hs.1)
    (fun s hs ↦ by
      rw [dist_comm]; exact (hn_field (s, w n s) ⟨mem_univ s, hmem_box s ⟨hs.1, hs.2.le⟩⟩).le)
    (fun _ _ ↦ mem_univ _) (hwinf.continuousOn_Icc T) (fun s hs ↦ hwinf.hasDerivWithinAt_Ici hs.1)
    (fun _ _ ↦ by rw [dist_self]) (fun _ _ ↦ mem_univ _)
    (by rw [hwn.1.apply_zero, hwinf.apply_zero, dist_self]) t ht
  rw [add_zero, sub_zero] at hdist_le; rw [dist_comm]
  exact (hdist_le.trans (gronwallBound_mono le_rfl hδ.le K_lip.coe_nonneg ht.2)).trans_lt hgb_T
end RemainingCustomerAndInfiniteServer
end ProbabilityTheory
