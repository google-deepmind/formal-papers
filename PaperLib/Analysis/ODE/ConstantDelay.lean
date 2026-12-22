module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.RetardedEquation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Nonautonomous Constant-Delay Differential Equations and the Method of Steps

This module develops the general theory of nonautonomous constant-delay differential equations
`u'(t) = f t (u t) (u (t - τ))` (`t > 0`) with initial history `u = h` on `[-τ, 0]` on real normed
and Banach spaces `E`:

1. **Constant-delay solutions and RFDE bridge**: we define the finite-horizon predicate
   `ODE.IsConstantDelaySolOn` (on `Icc (-τ) T` with derivatives on `Ioc 0 T` within `Icc 0 T`) and
   the global predicate `ODE.IsGlobalConstantDelaySol` (on `Ici (-τ)` with two-sided derivatives on
   `Ioi 0`), prove their projection, restriction, and `Icc`/`Ioc` localization APIs
   (`ODE.hasDerivWithinAt_Icc_iff_Ioc_of_mem_Ioc`), and establish the bidirectional bridge with
   `ODE.IsGlobalRetardedSol` when `f` is autonomous and jointly continuous.
2. **Step-Lipschitz vector fields**: we introduce `ODE.IsStepLipschitzOn` (and
   `ODE.IsStepLipschitz`), requiring joint continuity in `(t, u, v)` and uniform spatial
   Lipschitzness in `u` on compact time subintervals and norm balls `‖v‖ ≤ R` of the delayed state.
   This covers both globally spatially Lipschitz fields (`ODE.isStepLipschitzOn_of_lipschitz`) and
   bilinear/logistic-type fields such as `u * (1 - v)`, reducing each step interval to a globally
   Lipschitz nonautonomous ODE (`ODE.IsStepLipschitzOn.exists_nonautFlow_hyp`).
3. **Method-of-steps construction and well-posedness**: on a real Banach space `E` for `0 < τ`, we
   construct the deterministic recursive step approximations `ODE.delayStepSol` via `ODE.nonautFlow`
   and the canonical solution `ODE.constantDelaySol`, prove finite-horizon existence and uniqueness
   (`ODE.isConstantDelaySolOn_constantDelaySol`, `ODE.eqOn_of_isConstantDelaySolOn`,
   `ODE.existsUnique_isConstantDelaySolOn`) with two-sided differentiability glued across interior
   knot points `k * τ`, and extend to global well-posedness on `[-τ, ∞)`
   (`ODE.isGlobalConstantDelaySol_constantDelaySol`, `ODE.eqOn_of_isGlobalConstantDelaySol`,
   `ODE.existsUnique_isGlobalConstantDelaySol`).
4. **Examples and sharpness**: we prove that the delayed logistic field
   `fun _ u v ↦ u * (1 - v)` is step-Lipschitz on `[0, ∞)` (yielding global well-posedness) while
   failing `ODE.IsRetardedLipschitz` for all `τ, L`, construct explicit two-step smoothing and
   time-varying examples on any `[Nontrivial E]`, and refute step-Lipschitzness of `u ^ 2`,
   solvability for discontinuous histories, and autonomous RFDE transfer for discontinuous fields.

## Main declarations

* Solution predicates and calculus: `ODE.hasDerivWithinAt_Icc_iff_Ioc_of_mem_Ioc`,
  `ODE.IsConstantDelaySolOn`, `ODE.isConstantDelaySolOn_def`, `ODE.isConstantDelaySolOn_iff`,
  `ODE.IsConstantDelaySolOn.eqOn`, `ODE.IsConstantDelaySolOn.continuousOn`,
  `ODE.IsConstantDelaySolOn.hasDerivWithinAt`, `ODE.IsConstantDelaySolOn.hasDerivWithinAt_Ioc`,
  `ODE.IsConstantDelaySolOn.hasDerivAt`, `ODE.IsConstantDelaySolOn.apply_zero`,
  `ODE.IsConstantDelaySolOn.of_eqOn_init`, `ODE.IsConstantDelaySolOn.congr`,
  `ODE.IsConstantDelaySolOn.mono`, `ODE.IsGlobalConstantDelaySol`,
  `ODE.isGlobalConstantDelaySol_def`, `ODE.isGlobalConstantDelaySol_iff`,
  `ODE.IsGlobalConstantDelaySol.eqOn`, `ODE.IsGlobalConstantDelaySol.continuousOn`,
  `ODE.IsGlobalConstantDelaySol.hasDerivAt`, `ODE.IsGlobalConstantDelaySol.apply_zero`,
  `ODE.IsGlobalConstantDelaySol.of_eqOn_init`, `ODE.IsGlobalConstantDelaySol.congr`,
  `ODE.IsGlobalConstantDelaySol.isConstantDelaySolOn`,
  `ODE.isGlobalConstantDelaySol_of_forall_isConstantDelaySolOn`.
* Retarded-equation bridge: `ODE.isGlobalConstantDelaySol_of_isGlobalRetardedSol`,
  `ODE.isGlobalRetardedSol_of_isGlobalConstantDelaySol`,
  `ODE.isGlobalConstantDelaySol_iff_isGlobalRetardedSol`.
* Step-Lipschitz fields: `ODE.IsStepLipschitzOn`, `ODE.isStepLipschitzOn_def`,
  `ODE.isStepLipschitzOn_iff`, `ODE.IsStepLipschitz`, `ODE.isStepLipschitz_def`,
  `ODE.isStepLipschitz_iff`, `ODE.IsStepLipschitzOn.continuousOn`,
  `ODE.IsStepLipschitzOn.exists_lipschitzOn_Icc`, `ODE.IsStepLipschitzOn.mono`,
  `ODE.IsStepLipschitz.isStepLipschitzOn`, `ODE.isStepLipschitzOn_of_lipschitz`,
  `ODE.IsStepLipschitzOn.exists_nonautFlow_hyp`.
* Method-of-steps construction and well-posedness: `ODE.delayStepSol`, `ODE.delayStepSol_zero`,
  `ODE.delayStepSol_succ`, `ODE.delayStepSol_succ_of_le`, `ODE.delayStepSol_succ_of_ge`,
  `ODE.delayStepSol_eq_of_le`, `ODE.constantDelaySol`, `ODE.constantDelaySol_def`,
  `ODE.constantDelaySol_of_nonpos`, `ODE.constantDelaySol_zero`,
  `ODE.isConstantDelaySolOn_delayStepSol`, `ODE.constantDelaySol_eq_delayStepSol_of_mem_Icc`,
  `ODE.constantDelaySol_eq_delayStepSol`, `ODE.isConstantDelaySolOn_constantDelaySol`,
  `ODE.eqOn_of_isConstantDelaySolOn`, `ODE.existsUnique_isConstantDelaySolOn`,
  `ODE.isGlobalConstantDelaySol_constantDelaySol`, `ODE.eqOn_of_isGlobalConstantDelaySol`,
  `ODE.existsUnique_isGlobalConstantDelaySol`.
* Witnesses: `ODE.isStepLipschitzOn_logisticField`, `ODE.not_isRetardedLipschitz_logistic`,
  `ODE.isGlobalConstantDelaySol_logistic`, `ODE.isConstantDelaySolOn_neg_delay_witness`,
  `ODE.isConstantDelaySolOn_nonaut_delay_witness`, `ODE.not_isStepLipschitzOn_sq`,
  `ODE.not_isConstantDelaySolOn_zero_of_ne_zero`,
  `ODE.not_exists_isConstantDelaySolOn_of_discontinuous_history`,
  `ODE.exists_isGlobalConstantDelaySol_not_isGlobalRetardedSol_of_discontinuous`.

## References

* Stone Yao, Vipin Kumar, Roberto Guglielmi, *Physics Informed Neural Networks for Nonlinear
  Delay Differential Equations*, arXiv:2607.00380 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Real Set Topology

namespace ODE

/-! ### 1. Constant-Delay Solution Predicates and Retarded-Equation Bridge -/

section ConstantDelayPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At any `t ∈ Set.Ioc a b`, `HasDerivWithinAt` within `Set.Icc a b` is equivalent to
`HasDerivWithinAt` within `Set.Ioc a b`. -/
theorem hasDerivWithinAt_Icc_iff_Ioc_of_mem_Ioc {u : ℝ → E} {u' : E} {a b t : ℝ}
    (ht : t ∈ Ioc a b) :
    HasDerivWithinAt u u' (Icc a b) t ↔ HasDerivWithinAt u u' (Ioc a b) t := by
  have hnhds : 𝓝[Ioc a b] t = 𝓝[Icc a b] t := by
    refine nhdsWithin_eq_nhdsWithin' (s := Ioi a) (Ioi_mem_nhds ht.1) ?_
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_Ioi]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.le, h2⟩, h3⟩, fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨⟨h3, h2⟩, h3⟩⟩
  constructor
  · intro h
    exact h.mono_of_mem_nhdsWithin (hnhds ▸ self_mem_nhdsWithin)
  · intro h
    exact h.mono_of_mem_nhdsWithin (hnhds.symm ▸ self_mem_nhdsWithin)

/-- A curve `u : ℝ → E` is a **finite-horizon constant-delay solution** on `[-τ, T]` of
`u'(t) = f t (u t) (u (t - τ))` from initial history `h` if `u = h` on `[-τ, 0]`, `u` is
continuous on `[-τ, T]`, and `u` has derivative `f t (u t) (u (t - τ))` within `[0, T]` at every
`t ∈ (0, T]`. -/
def IsConstantDelaySolOn (τ T : ℝ) (f : ℝ → E → E → E) (h u : ℝ → E) : Prop :=
  EqOn u h (Icc (-τ) 0) ∧ ContinuousOn u (Icc (-τ) T) ∧
    ∀ t ∈ Ioc 0 T, HasDerivWithinAt u (f t (u t) (u (t - τ))) (Icc 0 T) t

/-- Definitional unfolding of `ODE.IsConstantDelaySolOn`. -/
theorem isConstantDelaySolOn_def (τ T : ℝ) (f : ℝ → E → E → E) (h u : ℝ → E) :
    IsConstantDelaySolOn τ T f h u =
      (EqOn u h (Icc (-τ) 0) ∧ ContinuousOn u (Icc (-τ) T) ∧
        ∀ t ∈ Ioc 0 T, HasDerivWithinAt u (f t (u t) (u (t - τ))) (Icc 0 T) t) :=
  rfl

/-- Equivalent characterization of `ODE.IsConstantDelaySolOn`. -/
@[grind =]
theorem isConstantDelaySolOn_iff (τ T : ℝ) (f : ℝ → E → E → E) (h u : ℝ → E) :
    IsConstantDelaySolOn τ T f h u ↔
      EqOn u h (Icc (-τ) 0) ∧ ContinuousOn u (Icc (-τ) T) ∧
        ∀ t ∈ Ioc 0 T, HasDerivWithinAt u (f t (u t) (u (t - τ))) (Icc 0 T) t :=
  Iff.rfl

/-- Agreement of a finite-horizon constant-delay solution with its initial history on `[-τ, 0]`. -/
theorem IsConstantDelaySolOn.eqOn {τ T : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsConstantDelaySolOn τ T f h u) : EqOn u h (Icc (-τ) 0) :=
  hu.1

/-- Continuity of a finite-horizon constant-delay solution on `[-τ, T]`. -/
theorem IsConstantDelaySolOn.continuousOn {τ T : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsConstantDelaySolOn τ T f h u) : ContinuousOn u (Icc (-τ) T) :=
  hu.2.1

/-- Within-interval derivative of a finite-horizon constant-delay solution at `t ∈ (0, T]`. -/
theorem IsConstantDelaySolOn.hasDerivWithinAt {τ T : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsConstantDelaySolOn τ T f h u) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt u (f t (u t) (u (t - τ))) (Icc 0 T) t :=
  hu.2.2 t ht

/-- Derivative within `Set.Ioc 0 T` of a finite-horizon constant-delay solution at `t ∈ (0, T]`. -/
theorem IsConstantDelaySolOn.hasDerivWithinAt_Ioc {τ T : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsConstantDelaySolOn τ T f h u) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt u (f t (u t) (u (t - τ))) (Ioc 0 T) t :=
  (hasDerivWithinAt_Icc_iff_Ioc_of_mem_Ioc ht).mp (hu.hasDerivWithinAt ht)

/-- Two-sided derivative of a finite-horizon constant-delay solution at any interior point
`t ∈ (0, T)`. -/
theorem IsConstantDelaySolOn.hasDerivAt {τ T : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsConstantDelaySolOn τ T f h u) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt u (f t (u t) (u (t - τ))) t :=
  (hu.hasDerivWithinAt (Ioo_subset_Ioc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Initial value at `t = 0` when `0 ≤ τ`: `u 0 = h 0`. -/
theorem IsConstantDelaySolOn.apply_zero {τ T : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hτ : 0 ≤ τ) (hu : IsConstantDelaySolOn τ T f h u) : u 0 = h 0 :=
  hu.eqOn ⟨neg_nonpos.mpr hτ, le_rfl⟩

/-- Replacing the initial history by one agreeing on `[-τ, 0]` preserves being a solution. -/
theorem IsConstantDelaySolOn.of_eqOn_init {τ T : ℝ} {f : ℝ → E → E → E} {h₁ h₂ u : ℝ → E}
    (hu : IsConstantDelaySolOn τ T f h₁ u) (hh : EqOn h₁ h₂ (Icc (-τ) 0)) :
    IsConstantDelaySolOn τ T f h₂ u :=
  ⟨hu.eqOn.trans hh, hu.continuousOn, fun _ ht ↦ hu.hasDerivWithinAt ht⟩

/-- Any curve agreeing with a finite-horizon constant-delay solution on `[-τ, T]` (when `0 ≤ τ`
and `0 ≤ T`) is also a constant-delay solution on `[-τ, T]`. -/
theorem IsConstantDelaySolOn.congr {τ T : ℝ} {f : ℝ → E → E → E} {h u v : ℝ → E}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hu : IsConstantDelaySolOn τ T f h u)
    (heq : EqOn u v (Icc (-τ) T)) :
    IsConstantDelaySolOn τ T f h v := by
  refine ⟨fun t ht ↦ (heq ⟨ht.1, ht.2.trans hT⟩).symm.trans (hu.eqOn ht),
    hu.continuousOn.congr (fun t ht ↦ (heq ht).symm), fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc (-τ) T := ⟨by linarith [hτ, ht.1], ht.2⟩
  have hdelay_mem : t - τ ∈ Icc (-τ) T := ⟨by linarith [ht.1], by linarith [hτ, ht.2]⟩
  rw [← heq ht_mem, ← heq hdelay_mem]
  exact (hu.hasDerivWithinAt ht).congr (fun s hs ↦ (heq ⟨by linarith [hτ, hs.1], hs.2⟩).symm)
    (heq ht_mem).symm

/-- Monotonicity of `ODE.IsConstantDelaySolOn` under horizon restriction `T' ≤ T`. -/
theorem IsConstantDelaySolOn.mono {τ T T' : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsConstantDelaySolOn τ T f h u) (hle : T' ≤ T) :
    IsConstantDelaySolOn τ T' f h u :=
  ⟨hu.eqOn, hu.continuousOn.mono (Icc_subset_Icc_right hle), fun _ ht ↦
    (hu.hasDerivWithinAt ⟨ht.1, ht.2.trans hle⟩).mono (Icc_subset_Icc_right hle)⟩

/-- A curve `u : ℝ → E` is a **global constant-delay solution** of
`u'(t) = f t (u t) (u (t - τ))` from initial history `h` if `u = h` on `[-τ, 0]`, `u` is
continuous on `[-τ, ∞)`, and `u` has two-sided derivative `f t (u t) (u (t - τ))` at every
`t > 0`. -/
def IsGlobalConstantDelaySol (τ : ℝ) (f : ℝ → E → E → E) (h u : ℝ → E) : Prop :=
  EqOn u h (Icc (-τ) 0) ∧ ContinuousOn u (Ici (-τ)) ∧
    ∀ t ∈ Ioi 0, HasDerivAt u (f t (u t) (u (t - τ))) t

/-- Definitional unfolding of `ODE.IsGlobalConstantDelaySol`. -/
theorem isGlobalConstantDelaySol_def (τ : ℝ) (f : ℝ → E → E → E) (h u : ℝ → E) :
    IsGlobalConstantDelaySol τ f h u =
      (EqOn u h (Icc (-τ) 0) ∧ ContinuousOn u (Ici (-τ)) ∧
        ∀ t ∈ Ioi 0, HasDerivAt u (f t (u t) (u (t - τ))) t) :=
  rfl

/-- Equivalent characterization of `ODE.IsGlobalConstantDelaySol`. -/
@[grind =]
theorem isGlobalConstantDelaySol_iff (τ : ℝ) (f : ℝ → E → E → E) (h u : ℝ → E) :
    IsGlobalConstantDelaySol τ f h u ↔
      EqOn u h (Icc (-τ) 0) ∧ ContinuousOn u (Ici (-τ)) ∧
        ∀ t ∈ Ioi 0, HasDerivAt u (f t (u t) (u (t - τ))) t :=
  Iff.rfl

/-- Agreement of a global constant-delay solution with its initial history on `[-τ, 0]`. -/
theorem IsGlobalConstantDelaySol.eqOn {τ : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsGlobalConstantDelaySol τ f h u) : EqOn u h (Icc (-τ) 0) :=
  hu.1

/-- Continuity of a global constant-delay solution on `[-τ, ∞)`. -/
theorem IsGlobalConstantDelaySol.continuousOn {τ : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsGlobalConstantDelaySol τ f h u) : ContinuousOn u (Ici (-τ)) :=
  hu.2.1

/-- Two-sided derivative of a global constant-delay solution at any `t > 0`. -/
theorem IsGlobalConstantDelaySol.hasDerivAt {τ : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsGlobalConstantDelaySol τ f h u) {t : ℝ} (ht : t ∈ Ioi 0) :
    HasDerivAt u (f t (u t) (u (t - τ))) t :=
  hu.2.2 t ht

/-- Initial value at `t = 0` when `0 ≤ τ`: `u 0 = h 0`. -/
theorem IsGlobalConstantDelaySol.apply_zero {τ : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hτ : 0 ≤ τ) (hu : IsGlobalConstantDelaySol τ f h u) : u 0 = h 0 :=
  hu.eqOn ⟨neg_nonpos.mpr hτ, le_rfl⟩

/-- Replacing the initial history by one agreeing on `[-τ, 0]` preserves global solutions. -/
theorem IsGlobalConstantDelaySol.of_eqOn_init {τ : ℝ} {f : ℝ → E → E → E} {h₁ h₂ u : ℝ → E}
    (hu : IsGlobalConstantDelaySol τ f h₁ u) (hh : EqOn h₁ h₂ (Icc (-τ) 0)) :
    IsGlobalConstantDelaySol τ f h₂ u :=
  ⟨hu.eqOn.trans hh, hu.continuousOn, fun _ ht ↦ hu.hasDerivAt ht⟩

/-- Congruence on `[-τ, ∞)` for global constant-delay solutions when `0 ≤ τ`. -/
theorem IsGlobalConstantDelaySol.congr {τ : ℝ} {f : ℝ → E → E → E} {h u v : ℝ → E}
    (hτ : 0 ≤ τ) (hu : IsGlobalConstantDelaySol τ f h u) (heq : EqOn u v (Ici (-τ))) :
    IsGlobalConstantDelaySol τ f h v := by
  refine ⟨fun t ht ↦ (heq (Icc_subset_Ici_self ht)).symm.trans (hu.eqOn ht),
    hu.continuousOn.congr (fun t ht ↦ (heq ht).symm), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hmem : t ∈ Ici (-τ) := mem_Ici.mpr (by linarith)
  have hdelay : t - τ ∈ Ici (-τ) := mem_Ici.mpr (by linarith)
  have hnhds : Ici (-τ) ∈ 𝓝 t := Ici_mem_nhds (by linarith)
  rw [← heq hmem, ← heq hdelay]
  exact (hu.hasDerivAt ht).congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun s hs ↦ (heq hs).symm)

/-- Restriction of a global constant-delay solution to any finite horizon `T`. -/
theorem IsGlobalConstantDelaySol.isConstantDelaySolOn {τ : ℝ} {f : ℝ → E → E → E} {h u : ℝ → E}
    (hu : IsGlobalConstantDelaySol τ f h u) (T : ℝ) :
    IsConstantDelaySolOn τ T f h u :=
  ⟨hu.eqOn, hu.continuousOn.mono Icc_subset_Ici_self, fun _ ht ↦
    (hu.hasDerivAt ht.1).hasDerivWithinAt⟩

/-- A curve solving `ODE.IsConstantDelaySolOn τ T f h` for every `T ≥ 0` is a global
constant-delay solution. -/
theorem isGlobalConstantDelaySol_of_forall_isConstantDelaySolOn {τ : ℝ} {f : ℝ → E → E → E}
    {h u : ℝ → E} (hsol : ∀ T : ℝ, 0 ≤ T → IsConstantDelaySolOn τ T f h u) :
    IsGlobalConstantDelaySol τ f h u := by
  refine ⟨(hsol 0 le_rfl).eqOn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let T : ℝ := max t 0 + 1
    have hT : 0 ≤ T := by positivity
    have ht_lt : t < T := by linarith [le_max_left t 0]
    have hmem : Icc (-τ) T ∈ 𝓝[Ici (-τ)] t :=
      mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, mem_Iio.mpr ht_lt, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact ((hsol T hT).continuousOn t ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin hmem
  · exact (hsol (t + 1) (by linarith [mem_Ioi.mp ht])).hasDerivAt ⟨ht, by linarith⟩

/-- Every global retarded solution of `x'(t) = g (x_t 0) (x_t (-τ))` is a global constant-delay
solution for `(τ, fun _ ↦ g, h)`. -/
theorem isGlobalConstantDelaySol_of_isGlobalRetardedSol {τ : ℝ} {g : E → E → E} {h u : ℝ → E}
    (hu : IsGlobalRetardedSol τ (fun φ ↦ g (φ 0) (φ (-τ))) h u) :
    IsGlobalConstantDelaySol τ (fun _ ↦ g) h u := by
  refine ⟨hu.eqOn, hu.continuousOn, fun t ht ↦ ?_⟩
  simpa only [historySegment_apply, add_zero, ← sub_eq_add_neg] using hu.hasDerivAt ht

/-- When `0 ≤ τ` and `g : E → E → E` is jointly continuous, every global constant-delay solution
for `(τ, fun _ ↦ g, h)` is a global retarded solution of `x'(t) = g (x_t 0) (x_t (-τ))`. -/
theorem isGlobalRetardedSol_of_isGlobalConstantDelaySol {τ : ℝ} (hτ : 0 ≤ τ) {g : E → E → E}
    (hg : Continuous (fun p : E × E ↦ g p.1 p.2)) {h u : ℝ → E}
    (hu : IsGlobalConstantDelaySol τ (fun _ ↦ g) h u) :
    IsGlobalRetardedSol τ (fun φ ↦ g (φ 0) (φ (-τ))) h u := by
  refine ⟨hu.eqOn, hu.continuousOn, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · let L : E := g (u 0) (u (0 - τ))
    have hL_eq : (fun φ : ℝ → E ↦ g (φ 0) (φ (-τ))) (historySegment u 0) = L := by
      simp [L, sub_eq_add_neg]
    rw [hL_eq, hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hmaps0 : MapsTo (fun s : ℝ ↦ s) (Ici 0) (Ici (-τ)) := fun s hs ↦ by
      simp only [mem_Ici] at hs ⊢; linarith
    have hmapsτ : MapsTo (fun s : ℝ ↦ s - τ) (Ici 0) (Ici (-τ)) := fun s hs ↦ by
      simp only [mem_Ici] at hs ⊢; linarith
    have hcont_g : ContinuousWithinAt (fun s ↦ g (u s) (u (s - τ))) (Ici 0) 0 :=
      hg.continuousAt.continuousWithinAt.comp
        (((hu.continuousOn 0 (by simp [hτ])).mono hmaps0).prodMk
          ((hu.continuousOn (0 - τ) (by simp)).comp (f := fun s : ℝ ↦ s - τ)
            (continuous_sub_right τ).continuousWithinAt hmapsτ))
        (fun _ _ ↦ mem_univ _)
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousWithinAt_iff.mp hcont_g c hc
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ)] with s ⟨hs0, hsδ⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hs0) with rfl | hs_pos
    · simp
    · have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun r ↦ u r - u 0 - r • L)
        (f' := fun r ↦ g (u r) (u (r - τ)) - L)
        (a := 0) (b := s) (t₀ := 0) (δ := 0) (K := 0) (ε := c) ⟨le_rfl, hs_pos.le⟩
        (((hu.continuousOn.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ)))).sub
          continuousOn_const).sub (continuous_id.smul continuous_const).continuousOn)
        (fun r hr ↦ (((hu.hasDerivAt hr.1).sub_const (u 0)).sub
          ((hasDerivAt_id' r).smul_const L)).congr_deriv (by simp))
        (by simp)
        (fun r hr ↦ by
          have hr_dist : dist r 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2.trans hsδ
          have hdist := hδ_bound hr.1.le hr_dist
          rw [dist_eq_norm] at hdist
          simpa only [zero_mul, zero_add] using hdist.le)
        s ⟨hs_pos.le, le_rfl⟩
      rw [gronwallBound_K0, sub_zero] at hgr
      simpa only [sub_zero, zero_add, Real.norm_eq_abs] using hgr
  · simpa only [historySegment_apply, add_zero, ← sub_eq_add_neg] using
      (hu.hasDerivAt ht_pos).hasDerivWithinAt

/-- Bidirectional equivalence between `ODE.IsGlobalConstantDelaySol` and
`ODE.IsGlobalRetardedSol` for autonomous jointly continuous fields and `0 ≤ τ`. -/
theorem isGlobalConstantDelaySol_iff_isGlobalRetardedSol {τ : ℝ} (hτ : 0 ≤ τ) {g : E → E → E}
    (hg : Continuous (fun p : E × E ↦ g p.1 p.2)) (h u : ℝ → E) :
    IsGlobalConstantDelaySol τ (fun _ ↦ g) h u ↔
      IsGlobalRetardedSol τ (fun φ ↦ g (φ 0) (φ (-τ))) h u :=
  ⟨isGlobalRetardedSol_of_isGlobalConstantDelaySol hτ hg,
    isGlobalConstantDelaySol_of_isGlobalRetardedSol⟩

end ConstantDelayPredicates

/-! ### 2. Step-Lipschitz Vector Fields -/

section StepLipschitz

variable {E : Type*} [NormedAddCommGroup E]

/-- A nonautonomous delay vector field `f : ℝ → E → E → E` is **step-Lipschitz on `S`** if
`(t, u, v) ↦ f t u v` is jointly continuous on `S ×ˢ univ` and on every compact subinterval
`[a, b] ⊆ S` and every delayed-state norm ball `‖v‖ ≤ R` (`0 ≤ R`), `f t · v` is uniformly
`K`-Lipschitz in its middle argument. -/
def IsStepLipschitzOn (f : ℝ → E → E → E) (S : Set ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (S ×ˢ univ) ∧
    ∀ a b : ℝ, Icc a b ⊆ S → ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ v : E, ‖v‖ ≤ R → ∀ x y : E,
        ‖f t x v - f t y v‖ ≤ K * ‖x - y‖

/-- Definitional unfolding of `ODE.IsStepLipschitzOn`. -/
theorem isStepLipschitzOn_def (f : ℝ → E → E → E) (S : Set ℝ) :
    IsStepLipschitzOn f S =
      (ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (S ×ˢ univ) ∧
        ∀ a b : ℝ, Icc a b ⊆ S → ∀ R : ℝ, 0 ≤ R →
          ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ v : E, ‖v‖ ≤ R → ∀ x y : E,
            ‖f t x v - f t y v‖ ≤ K * ‖x - y‖) :=
  rfl

/-- Equivalent characterization of `ODE.IsStepLipschitzOn`. -/
@[grind =]
theorem isStepLipschitzOn_iff (f : ℝ → E → E → E) (S : Set ℝ) :
    IsStepLipschitzOn f S ↔
      ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (S ×ˢ univ) ∧
        ∀ a b : ℝ, Icc a b ⊆ S → ∀ R : ℝ, 0 ≤ R →
          ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ v : E, ‖v‖ ≤ R → ∀ x y : E,
            ‖f t x v - f t y v‖ ≤ K * ‖x - y‖ :=
  Iff.rfl

/-- A nonautonomous delay vector field `f` is globally **step-Lipschitz** if it satisfies
`ODE.IsStepLipschitzOn f (Set.Ici 0)`. -/
def IsStepLipschitz (f : ℝ → E → E → E) : Prop :=
  IsStepLipschitzOn f (Ici 0)

/-- Definitional unfolding of `ODE.IsStepLipschitz`. -/
theorem isStepLipschitz_def (f : ℝ → E → E → E) :
    IsStepLipschitz f = IsStepLipschitzOn f (Ici 0) :=
  rfl

/-- Equivalent characterization of `ODE.IsStepLipschitz`. -/
@[grind =]
theorem isStepLipschitz_iff (f : ℝ → E → E → E) :
    IsStepLipschitz f ↔ IsStepLipschitzOn f (Ici 0) :=
  Iff.rfl

/-- Joint continuity on `S ×ˢ univ` from `ODE.IsStepLipschitzOn`. -/
theorem IsStepLipschitzOn.continuousOn {f : ℝ → E → E → E} {S : Set ℝ}
    (hf : IsStepLipschitzOn f S) :
    ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (S ×ˢ univ) :=
  hf.1

/-- Extract a uniform Lipschitz constant on `[a, b] ⊆ S` for delayed states in `‖v‖ ≤ R`. -/
theorem IsStepLipschitzOn.exists_lipschitzOn_Icc {f : ℝ → E → E → E} {S : Set ℝ}
    (hf : IsStepLipschitzOn f S) {a b : ℝ} (hab : Icc a b ⊆ S) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ v : E, ‖v‖ ≤ R → ∀ x y : E,
      ‖f t x v - f t y v‖ ≤ K * ‖x - y‖ :=
  hf.2 a b hab R hR

/-- Restriction of `ODE.IsStepLipschitzOn` to a subset `S' ⊆ S`. -/
theorem IsStepLipschitzOn.mono {f : ℝ → E → E → E} {S S' : Set ℝ}
    (hf : IsStepLipschitzOn f S) (hS : S' ⊆ S) : IsStepLipschitzOn f S' :=
  ⟨hf.continuousOn.mono (prod_mono_left hS),
    fun _ _ hab _ hR ↦ hf.exists_lipschitzOn_Icc (hab.trans hS) hR⟩

/-- Restriction of `ODE.IsStepLipschitz` to any subset `S ⊆ Set.Ici 0`. -/
theorem IsStepLipschitz.isStepLipschitzOn {f : ℝ → E → E → E} (hf : IsStepLipschitz f)
    {S : Set ℝ} (hS : S ⊆ Ici 0) : IsStepLipschitzOn f S :=
  (isStepLipschitz_iff f |>.mp hf).mono hS

/-- A jointly continuous vector field that is globally `K`-Lipschitz in its middle state argument
is step-Lipschitz on `S`. -/
theorem isStepLipschitzOn_of_lipschitz {f : ℝ → E → E → E} {S : Set ℝ} {K : ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (S ×ˢ univ))
    (hf_lip : ∀ t ∈ S, ∀ v x y : E, ‖f t x v - f t y v‖ ≤ K * ‖x - y‖) :
    IsStepLipschitzOn f S :=
  ⟨hf_cont, fun _ _ hab _ _ ↦ ⟨K, fun t ht v _ x y ↦ hf_lip t (hab ht) v x y⟩⟩

/-- Reduction of a step-Lipschitz delay field along a continuous delayed history `v` on `[a, b]` to
a jointly continuous, globally spatially Lipschitz nonautonomous vector field suitable for
`ODE.nonautFlow`. -/
theorem IsStepLipschitzOn.exists_nonautFlow_hyp {f : ℝ → E → E → E} {S : Set ℝ}
    (hf : IsStepLipschitzOn f S) {a b : ℝ} (hab : Icc a b ⊆ S) {v : ℝ → E}
    (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (uncurry fun s x ↦ f s x (v s)) (Icc a b ×ˢ univ) ∧
      ∃ K : ℝ, ∀ s ∈ Icc a b, ∀ x y : E, ‖f s x (v s) - f s y (v s)‖ ≤ K * ‖x - y‖ := by
  have hcont : ContinuousOn (uncurry fun s x ↦ f s x (v s)) (Icc a b ×ˢ univ) := by
    have hmap : ContinuousOn (fun p : ℝ × E ↦ (p.1, (p.2, v p.1))) (Icc a b ×ˢ univ) :=
      continuousOn_fst.prodMk (continuousOn_snd.prodMk (hv.comp continuousOn_fst fun p hp ↦ hp.1))
    exact (hf.continuousOn.mono (prod_mono_left hab)).comp hmap fun p hp ↦ ⟨hp.1, mem_univ _⟩
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOn_Icc hab (le_max_right R 0)
  exact ⟨hcont, K, fun s hs x y ↦ hK s hs (v s) ((hR s hs).trans (le_max_left R 0)) x y⟩

end StepLipschitz

/-! ### 3. Method-of-Steps Construction and Well-Posedness -/

section MethodOfSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive **method-of-steps approximations** `delayStepSol τ f h k` extending `h` across
`[0, k * τ]` one delay interval at a time via `ODE.nonautFlow`. -/
noncomputable def delayStepSol (τ : ℝ) (f : ℝ → E → E → E) (h : ℝ → E) : ℕ → ℝ → E
  | 0 => h
  | k + 1 => fun t ↦
      if t ≤ (k : ℝ) * τ then delayStepSol τ f h k t
      else nonautFlow (fun s x ↦ f s x (delayStepSol τ f h k (s - τ)))
        ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) ((k : ℝ) * τ)
        (delayStepSol τ f h k ((k : ℝ) * τ)) t

/-- Step `0` of `ODE.delayStepSol` is the initial history `h`. -/
@[simp, grind =]
theorem delayStepSol_zero (τ : ℝ) (f : ℝ → E → E → E) (h : ℝ → E) :
    delayStepSol τ f h 0 = h :=
  rfl

/-- Step `k + 1` of `ODE.delayStepSol` unfolds by patching `delayStepSol τ f h k` with
`ODE.nonautFlow` on `[k * τ, (k + 1) * τ]`. -/
theorem delayStepSol_succ (τ : ℝ) (f : ℝ → E → E → E) (h : ℝ → E) (k : ℕ) (t : ℝ) :
    delayStepSol τ f h (k + 1) t =
      if t ≤ (k : ℝ) * τ then delayStepSol τ f h k t
      else nonautFlow (fun s x ↦ f s x (delayStepSol τ f h k (s - τ)))
        ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) ((k : ℝ) * τ)
        (delayStepSol τ f h k ((k : ℝ) * τ)) t :=
  rfl

/-- Below the knot `k * τ`, step `k + 1` agrees with step `k`. -/
theorem delayStepSol_succ_of_le (τ : ℝ) (f : ℝ → E → E → E) (h : ℝ → E) (k : ℕ) {t : ℝ}
    (ht : t ≤ (k : ℝ) * τ) :
    delayStepSol τ f h (k + 1) t = delayStepSol τ f h k t := by
  simp only [delayStepSol_succ, ht, ↓reduceIte]

/-- On `[k * τ, ∞)` (when `0 ≤ τ`), step `k + 1` agrees with `ODE.nonautFlow` on
`[k * τ, (k + 1) * τ]`. -/
theorem delayStepSol_succ_of_ge {τ : ℝ} (hτ : 0 ≤ τ) (f : ℝ → E → E → E) (h : ℝ → E) (k : ℕ)
    {t : ℝ} (ht : (k : ℝ) * τ ≤ t) :
    delayStepSol τ f h (k + 1) t =
      nonautFlow (fun s x ↦ f s x (delayStepSol τ f h k (s - τ)))
        ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) ((k : ℝ) * τ)
        (delayStepSol τ f h k ((k : ℝ) * τ)) t := by
  rw [delayStepSol_succ]
  split_ifs with hle
  · obtain rfl : t = (k : ℝ) * τ := le_antisymm hle ht
    have hmem : (k : ℝ) * τ ∈ Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) :=
      ⟨le_rfl, mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hτ⟩
    exact (nonautFlow_init _ hmem _).symm
  · rfl

/-- Stabilization across steps: if `j ≤ k` and `0 ≤ τ`, then `delayStepSol τ f h k` agrees with
`delayStepSol τ f h j` on `(-∞, j * τ]`. -/
theorem delayStepSol_eq_of_le {τ : ℝ} (hτ : 0 ≤ τ) (f : ℝ → E → E → E) (h : ℝ → E)
    {j k : ℕ} (hjk : j ≤ k) {t : ℝ} (ht : t ≤ (j : ℝ) * τ) :
    delayStepSol τ f h k t = delayStepSol τ f h j t := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have htm : t ≤ (m : ℝ) * τ := ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hτ)
    rw [delayStepSol_succ_of_le τ f h m htm, ih]

/-- **Canonical method-of-steps solution curve**: equals `h t` for `t ≤ 0`, and for `t > 0` with
`k = Nat.floor (t / τ)` evaluates the canonical nonautonomous flow from `k * τ` to `t` driven by
the preceding step approximation `delayStepSol τ f h k`. -/
noncomputable def constantDelaySol (τ : ℝ) (f : ℝ → E → E → E) (h : ℝ → E) (t : ℝ) : E :=
  if t ≤ 0 then h t
  else
    let k := Nat.floor (t / τ)
    nonautFlow (fun s x ↦ f s x (delayStepSol τ f h k (s - τ)))
      ((k : ℝ) * τ) t ((k : ℝ) * τ) (delayStepSol τ f h k ((k : ℝ) * τ)) t

/-- Definitional unfolding of `ODE.constantDelaySol`. -/
theorem constantDelaySol_def (τ : ℝ) (f : ℝ → E → E → E) (h : ℝ → E) (t : ℝ) :
    constantDelaySol τ f h t =
      if t ≤ 0 then h t
      else
        let k := Nat.floor (t / τ)
        nonautFlow (fun s x ↦ f s x (delayStepSol τ f h k (s - τ)))
          ((k : ℝ) * τ) t ((k : ℝ) * τ) (delayStepSol τ f h k ((k : ℝ) * τ)) t :=
  rfl

/-- Evaluation of `ODE.constantDelaySol` for `t ≤ 0`. -/
@[simp, grind =]
theorem constantDelaySol_of_nonpos (τ : ℝ) (f : ℝ → E → E → E) (h : ℝ → E) {t : ℝ}
    (ht : t ≤ 0) :
    constantDelaySol τ f h t = h t := by
  simp only [constantDelaySol_def, ht, ↓reduceIte]

/-- Evaluation of `ODE.constantDelaySol` at `t = 0`. -/
@[grind =]
theorem constantDelaySol_zero (τ : ℝ) (f : ℝ → E → E → E) (h : ℝ → E) :
    constantDelaySol τ f h 0 = h 0 :=
  constantDelaySol_of_nonpos τ f h le_rfl

private noncomputable def glueStep (τ : ℝ) (f : ℝ → E → E → E) (w : ℝ → E) (a b t : ℝ) : E :=
  if t ≤ a then w t
  else nonautFlow (fun s x ↦ f s x (w (s - τ))) a b a (w a) t

private lemma isConstantDelaySolOn_glueStep [CompleteSpace E] {τ : ℝ} {f : ℝ → E → E → E}
    {h w : ℝ → E} {a b : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) (hab : a ≤ b) (hba : b ≤ a + τ)
    (hf : IsStepLipschitzOn f (Icc 0 b)) (hw : IsConstantDelaySolOn τ a f h w) :
    IsConstantDelaySolOn τ b f h (glueStep τ f w a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hw.congr hτ.le ha fun t ht ↦ by simp [glueStep, ht.2]
  · let F : ℝ → E → E := fun s x ↦ f s x (w (s - τ))
    let γ : ℝ → E := nonautFlow F a b a (w a)
    have hv_maps : MapsTo (fun s ↦ s - τ) (Icc a b) (Icc (-τ) a) := fun s hs ↦
      ⟨by linarith [ha, hs.1], by linarith [hba, hs.2]⟩
    have hv_cont : ContinuousOn (fun s ↦ w (s - τ)) (Icc a b) :=
      hw.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hv_maps
    obtain ⟨hF_cont, K, hF_lip⟩ :=
      hf.exists_nonautFlow_hyp (fun s hs ↦ ⟨ha.trans hs.1, hs.2⟩) hv_cont
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hlt.le⟩
    have hγ_cont : ContinuousOn γ (Icc a b) :=
      continuousOn_nonautFlow ha_mem hF_cont hF_lip (w a)
    have hγ_init : γ a = w a := nonautFlow_init F ha_mem (w a)
    have hglue_le {s : ℝ} (hs : s ≤ a) : glueStep τ f w a b s = w s := by
      simp only [glueStep, hs, ↓reduceIte]
    have hglue_ge {s : ℝ} (hs : a ≤ s) : glueStep τ f w a b s = γ s := by
      rw [glueStep]
      split_ifs with hle
      · rw [le_antisymm hle hs, hγ_init]
      · rfl
    refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · rw [hglue_le (ht.2.trans ha)]
      exact hw.eqOn ht
    · rw [← Icc_union_Icc_eq_Icc (by linarith : -τ ≤ a) hlt.le]
      exact (hw.continuousOn.congr fun t ht ↦ hglue_le ht.2).union_of_isClosed
        (hγ_cont.congr fun t ht ↦ hglue_ge ht.1) isClosed_Icc isClosed_Icc
    · have hdel : t - τ ≤ a := by linarith [hba, ht.2]
      have hdel_eq : glueStep τ f w a b (t - τ) = w (t - τ) := hglue_le hdel
      rcases lt_trichotomy t a with hta | hta | hta
      · rw [hglue_le hta.le, hdel_eq]
        have hd : HasDerivAt w (f t (w t) (w (t - τ))) t := hw.hasDerivAt ⟨ht.1, hta⟩
        exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hta)
          fun s hs ↦ hglue_le (le_of_lt hs))).hasDerivWithinAt
      · have ha_pos : 0 < a := hta ▸ ht.1
        have hleft : HasDerivWithinAt (glueStep τ f w a b) (f a (w a) (w (a - τ))) (Iic a) a := by
          have hmem : Icc 0 a ∈ 𝓝[Iic a] a := by
            rw [← Ici_inter_Iic]
            exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds ha_pos)) self_mem_nhdsWithin
          exact ((hw.hasDerivWithinAt ⟨ha_pos, le_rfl⟩).mono_of_mem_nhdsWithin hmem).congr
            (fun s hs ↦ hglue_le (mem_Iic.mp hs)) (hglue_le le_rfl)
        have hright : HasDerivWithinAt (glueStep τ f w a b) (F a (w a)) (Ici a) a := by
          have hmem : Icc a b ∈ 𝓝[Ici a] a := by
            rw [← Ici_inter_Iic, inter_comm]
            exact inter_mem (nhdsWithin_le_nhds (Iic_mem_nhds hlt)) self_mem_nhdsWithin
          have hd : HasDerivWithinAt γ (F a (γ a)) (Icc a b) a :=
            hasDerivWithinAt_nonautFlow ha_mem hF_cont hF_lip (w a) ha_mem
          rw [hγ_init] at hd
          exact (hd.mono_of_mem_nhdsWithin hmem).congr
            (fun s hs ↦ hglue_ge (mem_Ici.mp hs)) (hglue_ge le_rfl)
        have hunion : HasDerivAt (glueStep τ f w a b) (f a (w a) (w (a - τ))) a :=
          hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hleft.union hright)
        rw [hdel_eq, hta, hglue_le le_rfl]
        exact hunion.hasDerivWithinAt
      · have ht_ab : t ∈ Icc a b := ⟨hta.le, ht.2⟩
        have hmem : Icc a b ∈ 𝓝[Icc 0 b] t := by
          refine mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, mem_Ioi.mpr hta, ?_⟩
          intro s hs
          exact ⟨hs.1.le, hs.2.2⟩
        have hd : HasDerivWithinAt γ (F t (γ t)) (Icc a b) t :=
          hasDerivWithinAt_nonautFlow ha_mem hF_cont hF_lip (w a) ht_ab
        have hd_glue : HasDerivWithinAt (glueStep τ f w a b) (F t (γ t)) (Icc a b) t :=
          hd.congr (fun s hs ↦ hglue_ge hs.1) (hglue_ge hta.le)
        rw [hglue_ge hta.le, hdel_eq]
        exact hd_glue.mono_of_mem_nhdsWithin hmem

/-- Every recursive step approximation `delayStepSol τ f h k` is a constant-delay solution on
`[-τ, k * τ]` whenever `f` is step-Lipschitz on `[0, k * τ]`. -/
theorem isConstantDelaySolOn_delayStepSol [CompleteSpace E] {τ : ℝ} {f : ℝ → E → E → E}
    {h : ℝ → E} (hτ : 0 < τ) (hh : ContinuousOn h (Icc (-τ) 0)) (k : ℕ)
    (hf : IsStepLipschitzOn f (Icc 0 ((k : ℝ) * τ))) :
    IsConstantDelaySolOn τ ((k : ℝ) * τ) f h (delayStepSol τ f h k) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, delayStepSol_zero] using
      show IsConstantDelaySolOn τ 0 f h h from
        ⟨eqOn_refl _ _, hh, fun _ ht ↦ absurd ht (by simp)⟩
  | succ k ih =>
    have hle : (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hτ.le
    have hsub : Icc 0 ((k : ℝ) * τ) ⊆ Icc 0 (((k + 1 : ℕ) : ℝ) * τ) := Icc_subset_Icc_right hle
    have hglue : delayStepSol τ f h (k + 1) =
        glueStep τ f (delayStepSol τ f h k) ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ) := by
      ext t
      rfl
    rw [hglue]
    refine isConstantDelaySolOn_glueStep hτ (by positivity) hle ?_ hf (ih (hf.mono hsub))
    push_cast
    linarith

private lemma constantDelaySol_eq_glueStep_of_le [CompleteSpace E] {τ T : ℝ}
    {f : ℝ → E → E → E} {h : ℝ → E} (hτ : 0 < τ) (hT : 0 ≤ T)
    (hh : ContinuousOn h (Icc (-τ) 0)) (hf : IsStepLipschitzOn f (Icc 0 T)) :
    let K := Nat.floor (T / τ)
    EqOn (constantDelaySol τ f h)
      (glueStep τ f (delayStepSol τ f h K) ((K : ℝ) * τ) T) (Icc (-τ) T) := by
  intro K t ht
  have hKT : (K : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hT hτ.le))
  have hTK : T < ((K + 1 : ℕ) : ℝ) * τ := by
    push_cast
    exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (T / τ))
  have hK_sol : IsConstantDelaySolOn τ ((K : ℝ) * τ) f h (delayStepSol τ f h K) :=
    isConstantDelaySolOn_delayStepSol hτ hh K (hf.mono (Icc_subset_Icc_right hKT))
  by_cases ht0 : t ≤ 0
  · have htK : t ≤ (K : ℝ) * τ := ht0.trans (by positivity)
    rw [constantDelaySol_of_nonpos τ f h ht0, glueStep]
    split_ifs
    exact (hK_sol.eqOn ⟨ht.1, ht0⟩).symm
  · have ht_pos : 0 < t := not_le.mp ht0
    let k := Nat.floor (t / τ)
    have hkt : (k : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht_pos.le hτ.le))
    have htk : t < ((k + 1 : ℕ) : ℝ) * τ := by
      push_cast
      exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
    have hk_sol : IsConstantDelaySolOn τ ((k : ℝ) * τ) f h (delayStepSol τ f h k) :=
      isConstantDelaySolOn_delayStepSol hτ hh k
        (hf.mono (Icc_subset_Icc_right (hkt.trans ht.2)))
    have hcd : constantDelaySol τ f h t =
        nonautFlowGlobal (fun s x ↦ f s x (delayStepSol τ f h k (s - τ)))
          ((k : ℝ) * τ) (delayStepSol τ f h k ((k : ℝ) * τ)) t := by
      rw [constantDelaySol_def]
      split_ifs
      rw [nonautFlowGlobal_def, min_eq_left hkt, max_eq_right hkt]
    rw [hcd]
    by_cases htK : t ≤ (K : ℝ) * τ
    · rw [glueStep]
      split_ifs
      rcases eq_or_lt_of_le htK with htK_eq | htK_lt
      · have hk_eq : k = K := by
          dsimp only [k, K]
          rw [htK_eq, mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]
        have hinit := nonautFlowGlobal_init (fun s x ↦ f s x (delayStepSol τ f h k (s - τ)))
          ((k : ℝ) * τ) (delayStepSol τ f h k ((k : ℝ) * τ))
        have ht_k : t = (k : ℝ) * τ := htK_eq.trans (by rw [hk_eq])
        rw [ht_k, hinit, ← ht_k, hk_eq]
      · have hk_lt_K : k < K := by
          by_contra hge
          have hK_le_k : (K : ℝ) ≤ k := by exact_mod_cast not_lt.mp hge
          have : (K : ℝ) * τ ≤ t := (mul_le_mul_of_nonneg_right hK_le_k hτ.le).trans hkt
          linarith
        have hk1_le_K : k + 1 ≤ K := hk_lt_K
        have hk1_tau_le : ((k + 1 : ℕ) : ℝ) * τ ≤ T :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hk1_le_K) hτ.le).trans hKT
        have hv_cont_step : ContinuousOn (fun s ↦ delayStepSol τ f h k (s - τ))
            (Icc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :=
          hk_sol.continuousOn.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
            ⟨by linarith [hs.1, mul_nonneg (Nat.cast_nonneg k) hτ.le],
              by have := htk; push_cast at hs ⊢; linarith [hs.2]⟩
        obtain ⟨hFk_cont_step, Kf_step, hFk_lip_step⟩ :=
          hf.exists_nonautFlow_hyp (fun s hs ↦
            ⟨by linarith [hs.1, mul_nonneg (Nat.cast_nonneg k) hτ.le],
              hs.2.trans hk1_tau_le⟩) hv_cont_step
        have heq_step := nonautFlowGlobal_eq_nonautFlow
          (F := fun s x ↦ f s x (delayStepSol τ f h k (s - τ)))
          (a := (k : ℝ) * τ) (b := ((k + 1 : ℕ) : ℝ) * τ) (t₀ := (k : ℝ) * τ) (t := t)
          ⟨le_rfl, mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hτ.le⟩
          ⟨hkt, htk.le⟩ hFk_cont_step hFk_lip_step (delayStepSol τ f h k ((k : ℝ) * τ))
        rw [heq_step, ← delayStepSol_succ_of_ge hτ.le f h k hkt,
          delayStepSol_eq_of_le hτ.le f h hk1_le_K htk.le]
    · have hK_lt_t : (K : ℝ) * τ < t := not_le.mp htK
      have hk_eq : k = K := by
        dsimp only [k]
        refine Nat.floor_eq_iff (div_nonneg ht_pos.le hτ.le) |>.mpr ?_
        constructor
        · exact (le_div_iff₀ hτ).mpr hK_lt_t.le
        · have hTK' : T < ((K : ℝ) + 1) * τ := by push_cast at hTK; exact hTK
          exact (div_lt_iff₀ hτ).mpr (ht.2.trans_lt hTK')
      have hv_cont_end : ContinuousOn (fun s ↦ delayStepSol τ f h K (s - τ))
          (Icc ((K : ℝ) * τ) T) :=
        hK_sol.continuousOn.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
          ⟨by linarith [hs.1, mul_nonneg (Nat.cast_nonneg K) hτ.le],
            by push_cast at hTK; linarith [hs.2]⟩
      obtain ⟨hFK_cont_end, Kf_end, hFK_lip_end⟩ :=
        hf.exists_nonautFlow_hyp (fun s hs ↦
          ⟨by linarith [hs.1, mul_nonneg (Nat.cast_nonneg K) hτ.le], hs.2⟩) hv_cont_end
      rw [glueStep]
      split_ifs
      simp only [hk_eq]
      exact nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hKT⟩ ⟨hK_lt_t.le, ht.2⟩
        hFK_cont_end hFK_lip_end _

/-- On `[−τ, k * τ]`, the canonical method-of-steps solution agrees with `delayStepSol τ f h k`. -/
theorem constantDelaySol_eq_delayStepSol_of_mem_Icc [CompleteSpace E] {τ : ℝ}
    {f : ℝ → E → E → E} {h : ℝ → E} (hτ : 0 < τ) (hh : ContinuousOn h (Icc (-τ) 0))
    (k : ℕ) (hf : IsStepLipschitzOn f (Icc 0 ((k : ℝ) * τ))) :
    EqOn (constantDelaySol τ f h) (delayStepSol τ f h k) (Icc (-τ) ((k : ℝ) * τ)) := by
  have heq := constantDelaySol_eq_glueStep_of_le hτ (by positivity) hh hf
  intro t ht
  have hk_floor : Nat.floor (((k : ℝ) * τ) / τ) = k := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]
  have hg := heq ht
  rw [hk_floor] at hg
  exact hg.trans (by simp only [glueStep, ht.2, ↓reduceIte])

/-- For `t > 0`, whenever `f` is step-Lipschitz on `[0, (⌊t / τ⌋ + 1) * τ]` (in particular when
`ODE.IsStepLipschitz f`), `ODE.constantDelaySol` agrees with `delayStepSol` at index
`Nat.floor (t / τ) + 1`. -/
theorem constantDelaySol_eq_delayStepSol [CompleteSpace E] {τ t : ℝ} {f : ℝ → E → E → E}
    {h : ℝ → E} (hτ : 0 < τ) (ht : 0 < t) (hh : ContinuousOn h (Icc (-τ) 0))
    (hf : IsStepLipschitzOn f (Icc 0 (((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ))) :
    constantDelaySol τ f h t = delayStepSol τ f h (Nat.floor (t / τ) + 1) t := by
  have hlt : t < ((Nat.floor (t / τ) + 1 : ℕ) : ℝ) * τ := by
    push_cast
    exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
  exact constantDelaySol_eq_delayStepSol_of_mem_Icc hτ hh (Nat.floor (t / τ) + 1) hf
    ⟨by linarith, hlt.le⟩

/-- **Finite-horizon existence**: on a real Banach space `E`, for any `0 < τ`, `0 ≤ T`, continuous
initial history `h` on `[-τ, 0]`, and `ODE.IsStepLipschitzOn f (Icc 0 T)`, `ODE.constantDelaySol`
is a constant-delay solution on `[-τ, T]`. -/
theorem isConstantDelaySolOn_constantDelaySol [CompleteSpace E] {τ T : ℝ} {f : ℝ → E → E → E}
    {h : ℝ → E} (hτ : 0 < τ) (hT : 0 ≤ T) (hh : ContinuousOn h (Icc (-τ) 0))
    (hf : IsStepLipschitzOn f (Icc 0 T)) :
    IsConstantDelaySolOn τ T f h (constantDelaySol τ f h) := by
  let K : ℕ := Nat.floor (T / τ)
  have hKT : (K : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hT hτ.le))
  have hTK : T ≤ (K : ℝ) * τ + τ := by
    have hlt := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (T / τ))
    linarith
  have hK_sol := isConstantDelaySolOn_delayStepSol hτ hh K (hf.mono (Icc_subset_Icc_right hKT))
  have hglue_sol := isConstantDelaySolOn_glueStep hτ (by positivity) hKT hTK hf hK_sol
  have heq := constantDelaySol_eq_glueStep_of_le hτ hT hh hf
  exact hglue_sol.congr hτ.le hT heq.symm

/-- **Finite-horizon uniqueness**: on any real normed space `E`, for `0 < τ`, `0 ≤ T`, and
`ODE.IsStepLipschitzOn f (Icc 0 T)`, any two constant-delay solutions on `[-τ, T]` from the same
initial history `h` coincide on `[-τ, T]`. -/
theorem eqOn_of_isConstantDelaySolOn {τ T : ℝ} {f : ℝ → E → E → E} {h u₁ u₂ : ℝ → E}
    (hτ : 0 < τ) (hT : 0 ≤ T) (hf : IsStepLipschitzOn f (Icc 0 T))
    (hu₁ : IsConstantDelaySolOn τ T f h u₁) (hu₂ : IsConstantDelaySolOn τ T f h u₂) :
    EqOn u₁ u₂ (Icc (-τ) T) := by
  have hstep : ∀ k : ℕ, EqOn u₁ u₂ (Icc (-τ) (min T ((k : ℝ) * τ))) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT]
      exact fun t ht ↦ (hu₁.eqOn ht).trans (hu₂.eqOn ht).symm
    | succ k ih =>
      let a : ℝ := (k : ℝ) * τ
      let b : ℝ := min T (((k + 1 : ℕ) : ℝ) * τ)
      by_cases hba : b ≤ a
      · have hmin_eq : min T ((k : ℝ) * τ) = b := by
          have hk_le : (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hτ.le
          exact le_antisymm
            (le_min (min_le_left _ _) ((min_le_right _ _).trans hk_le))
            (le_min (min_le_left _ _) hba)
        intro t ht
        exact ih ⟨ht.1, ht.2.trans_eq hmin_eq.symm⟩
      · have hab : a < b := not_le.mp hba
        have haT : a ≤ T := hab.le.trans (min_le_left _ _)
        have hmin_a : min T a = a := min_eq_right haT
        have ih_a : EqOn u₁ u₂ (Icc (-τ) a) := fun t ht ↦ ih ⟨ht.1, ht.2.trans_eq hmin_a.symm⟩
        have ha_mem : a ∈ Icc (-τ) a :=
          ⟨by linarith [hτ, mul_nonneg (Nat.cast_nonneg k) hτ.le], le_rfl⟩
        have hdelay_maps : MapsTo (fun s ↦ s - τ) (Icc a b) (Icc (-τ) a) := fun s hs ↦
          ⟨by linarith [hs.1, mul_nonneg (Nat.cast_nonneg k) hτ.le], by
            have hb_le : b ≤ ((k + 1 : ℕ) : ℝ) * τ := min_le_right _ _
            push_cast at hb_le
            linarith [hs.2]⟩
        have hab_sub : Icc a b ⊆ Icc 0 T := fun s hs ↦
          ⟨(mul_nonneg (Nat.cast_nonneg k) hτ.le).trans hs.1, hs.2.trans (min_le_left _ _)⟩
        obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hu₁.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
            (hdelay_maps.mono_right (Icc_subset_Icc_right haT)))
        obtain ⟨K, hK⟩ := hf.exists_lipschitzOn_Icc hab_sub (le_max_right R 0)
        have hsub1 : Icc a b ⊆ Icc (-τ) T := Icc_subset_Icc
          (by linarith [hτ, mul_nonneg (Nat.cast_nonneg k) hτ.le]) (min_le_left _ _)
        have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
          (f := fun s ↦ u₁ s - u₂ s)
          (f' := fun s ↦ f s (u₁ s) (u₁ (s - τ)) - f s (u₂ s) (u₂ (s - τ)))
          (a := a) (b := b) (t₀ := a) (δ := 0) (K := K) (ε := 0) ⟨le_rfl, hab.le⟩
          ((hu₁.continuousOn.mono hsub1).sub (hu₂.continuousOn.mono hsub1))
          (fun s hs ↦ (hu₁.hasDerivAt ⟨(mul_nonneg (Nat.cast_nonneg k) hτ.le).trans_lt hs.1,
            hs.2.trans_le (min_le_left _ _)⟩).sub
            (hu₂.hasDerivAt ⟨(mul_nonneg (Nat.cast_nonneg k) hτ.le).trans_lt hs.1,
              hs.2.trans_le (min_le_left _ _)⟩))
          (by simp [ih_a ha_mem])
          (fun s hs ↦ by
            have hs_ab : s ∈ Icc a b := Ioo_subset_Icc_self hs
            have hdel_eq : u₁ (s - τ) = u₂ (s - τ) := ih_a (hdelay_maps hs_ab)
            rw [← hdel_eq, add_zero]
            exact hK s hs_ab (u₁ (s - τ)) ((hR s hs_ab).trans (le_max_left R 0)) (u₁ s) (u₂ s))
        intro t ht
        by_cases hta : t ≤ a
        · exact ih_a ⟨ht.1, hta⟩
        · have ht_ab : t ∈ Icc a b := ⟨(not_le.mp hta).le, ht.2⟩
          have hnorm := hgr t ht_ab
          rw [gronwallBound_ε0_δ0] at hnorm
          exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  obtain ⟨k, hk⟩ := exists_nat_gt (T / τ)
  have hTk : T ≤ (k : ℝ) * τ := ((div_lt_iff₀ hτ).mp hk).le
  intro t ht
  exact hstep k ⟨ht.1, le_min ht.2 (ht.2.trans hTk)⟩

/-- **Finite-horizon well-posedness**: on a real Banach space `E`, for `0 < τ`, `0 ≤ T`,
continuous initial history `h` on `[-τ, 0]`, and `ODE.IsStepLipschitzOn f (Icc 0 T)`, there
exists a constant-delay solution on `[-τ, T]`, and every solution coincides with it on
`[-τ, T]`. -/
theorem existsUnique_isConstantDelaySolOn [CompleteSpace E] {τ T : ℝ} {f : ℝ → E → E → E}
    {h : ℝ → E} (hτ : 0 < τ) (hT : 0 ≤ T) (hh : ContinuousOn h (Icc (-τ) 0))
    (hf : IsStepLipschitzOn f (Icc 0 T)) :
    ∃ u : ℝ → E, IsConstantDelaySolOn τ T f h u ∧
      ∀ v : ℝ → E, IsConstantDelaySolOn τ T f h v → EqOn v u (Icc (-τ) T) :=
  ⟨constantDelaySol τ f h, isConstantDelaySolOn_constantDelaySol hτ hT hh hf,
    fun _ hv ↦ eqOn_of_isConstantDelaySolOn hτ hT hf hv
      (isConstantDelaySolOn_constantDelaySol hτ hT hh hf)⟩

/-- **Global existence**: on a real Banach space `E`, for `0 < τ`, continuous initial history `h`
on `[-τ, 0]`, and `ODE.IsStepLipschitzOn f (Ici 0)`, `ODE.constantDelaySol τ f h` is a global
constant-delay solution on `[-τ, ∞)`. -/
theorem isGlobalConstantDelaySol_constantDelaySol [CompleteSpace E] {τ : ℝ} {f : ℝ → E → E → E}
    {h : ℝ → E} (hτ : 0 < τ) (hh : ContinuousOn h (Icc (-τ) 0))
    (hf : IsStepLipschitzOn f (Ici 0)) :
    IsGlobalConstantDelaySol τ f h (constantDelaySol τ f h) :=
  isGlobalConstantDelaySol_of_forall_isConstantDelaySolOn fun _ hT ↦
    isConstantDelaySolOn_constantDelaySol hτ hT hh (hf.mono Icc_subset_Ici_self)

/-- **Global uniqueness**: on any real normed space `E`, for `0 < τ` and
`ODE.IsStepLipschitzOn f (Ici 0)`, any two global constant-delay solutions from the same initial
history `h` coincide on `[-τ, ∞)`. -/
theorem eqOn_of_isGlobalConstantDelaySol {τ : ℝ} {f : ℝ → E → E → E} {h u₁ u₂ : ℝ → E}
    (hτ : 0 < τ) (hf : IsStepLipschitzOn f (Ici 0))
    (hu₁ : IsGlobalConstantDelaySol τ f h u₁) (hu₂ : IsGlobalConstantDelaySol τ f h u₂) :
    EqOn u₁ u₂ (Ici (-τ)) := by
  intro t ht
  let T : ℝ := max t 0
  have hT : 0 ≤ T := le_max_right t 0
  exact eqOn_of_isConstantDelaySolOn hτ hT (hf.mono Icc_subset_Ici_self)
    (hu₁.isConstantDelaySolOn T) (hu₂.isConstantDelaySolOn T) ⟨ht, le_max_left t 0⟩

/-- **Global well-posedness**: on a real Banach space `E`, for `0 < τ`, continuous initial history
`h` on `[-τ, 0]`, and `ODE.IsStepLipschitzOn f (Ici 0)`, there exists a global constant-delay
solution, and every global solution coincides with it on `[-τ, ∞)`. -/
theorem existsUnique_isGlobalConstantDelaySol [CompleteSpace E] {τ : ℝ} {f : ℝ → E → E → E}
    {h : ℝ → E} (hτ : 0 < τ) (hh : ContinuousOn h (Icc (-τ) 0))
    (hf : IsStepLipschitzOn f (Ici 0)) :
    ∃ u : ℝ → E, IsGlobalConstantDelaySol τ f h u ∧
      ∀ v : ℝ → E, IsGlobalConstantDelaySol τ f h v → EqOn v u (Ici (-τ)) :=
  ⟨constantDelaySol τ f h, isGlobalConstantDelaySol_constantDelaySol hτ hh hf,
    fun _ hv ↦ eqOn_of_isGlobalConstantDelaySol hτ hf hv
      (isGlobalConstantDelaySol_constantDelaySol hτ hh hf)⟩

end MethodOfSteps

/-! ### 4. Non-Vacuity, Logistic Separation, and Sharpness Witnesses -/

section Witnesses

/-- Positive step-Lipschitz witness: the delayed logistic field `f t u v = u * (1 - v)` on `ℝ`
satisfies `ODE.IsStepLipschitzOn _ (Set.Ici 0)`. -/
theorem isStepLipschitzOn_logisticField :
    IsStepLipschitzOn (fun (_ : ℝ) (u v : ℝ) ↦ u * (1 - v)) (Ici 0) := by
  refine ⟨Continuous.continuousOn (by fun_prop), fun _ _ _ R hR ↦ ?_⟩
  refine ⟨1 + R, fun _ _ v hv x y ↦ ?_⟩
  rw [← sub_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm |x - y|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (x - y))
  have hv_abs : |v| ≤ R := by simpa only [Real.norm_eq_abs] using hv
  calc |1 - v| = |1 + (-v)| := by ring_nf
    _ ≤ |1| + |-v| := abs_add_le 1 (-v)
    _ = 1 + |v| := by rw [abs_one, abs_neg]
    _ ≤ 1 + R := by linarith

/-- Negative history-Lipschitz witness: the autonomous delayed logistic functional
`φ ↦ φ 0 * (1 - φ (-τ))` fails `ODE.IsRetardedLipschitz` for all `τ, L : ℝ`. -/
theorem not_isRetardedLipschitz_logistic (τ L : ℝ) :
    ¬ IsRetardedLipschitz (fun φ : ℝ → ℝ ↦ φ 0 * (1 - φ (-τ))) τ L := by
  intro hf
  let c : ℝ := max L 0 + 2
  have hc_pos : 0 < c := by positivity
  have hlip := hf.norm_sub_le (φ₁ := fun _ ↦ c) (φ₂ := 0) continuousOn_const continuousOn_const
  simp only [Pi.zero_apply, sub_zero, mul_one] at hlip
  have hsup : historySupNorm τ (fun _ : ℝ ↦ c) ≤ c := by
    rcases lt_or_ge τ 0 with hτ | hτ
    · rw [historySupNorm_of_neg hτ]; exact hc_pos.le
    · exact historySupNorm_le_of_forall_le hτ fun _ _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos hc_pos]
  have hLHS : ‖c * (1 - c)‖ = c * (c - 1) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos,
      abs_of_neg (by linarith [le_max_right L 0] : 1 - c < 0), neg_sub]
  rw [hLHS] at hlip
  have hRHS : L * historySupNorm τ (fun _ : ℝ ↦ c) ≤ max L 0 * c :=
    mul_le_mul (le_max_left L 0) hsup (historySupNorm_nonneg _ _) (le_max_right L 0)
  have hchain : c * (c - 1) ≤ max L 0 * c := hlip.trans hRHS
  nlinarith [le_max_right L 0]

/-- Global existence witness for the delayed logistic equation `u'(t) = u(t) * (1 - u(t - τ))`:
even though `φ ↦ φ 0 * (1 - φ (-τ))` is not `ODE.IsRetardedLipschitz`, `ODE.constantDelaySol` yields
the unique global constant-delay solution for every `τ > 0` and continuous history `h`. -/
theorem isGlobalConstantDelaySol_logistic {τ : ℝ} (hτ : 0 < τ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-τ) 0)) :
    IsGlobalConstantDelaySol τ (fun _ u v ↦ u * (1 - v)) h
      (constantDelaySol τ (fun _ u v ↦ u * (1 - v)) h) :=
  isGlobalConstantDelaySol_constantDelaySol hτ hh isStepLipschitzOn_logisticField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nontrivial two-step smoothing witness on any `[Nontrivial E]`: with `τ = 1`, constant history
`h ≡ c` (`c ≠ 0`), and `f t u v = -v`, the explicit piecewise curve solves
`ODE.IsConstantDelaySolOn 1 2` with two-sided derivative `-c` at the interior knot `t = 1`. -/
theorem isConstantDelaySolOn_neg_delay_witness [Nontrivial E] :
    ∃ c : E, ∃ u : ℝ → E, c ≠ 0 ∧
      IsConstantDelaySolOn 1 2 (fun _ _ v ↦ -v) (fun _ ↦ c) u ∧
      HasDerivAt u (-c) 1 ∧ u 0 = c ∧ u 1 = 0 ∧ u 2 = -(1 / 2 : ℝ) • c := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  let u : ℝ → E := fun t ↦
    if t ≤ 0 then c
    else if t ≤ 1 then (1 - t) • c
    else (1 / 2 * (t - 1) ^ 2 - (t - 1)) • c
  have hderiv1 (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (1 - r) • c) (-c) s := by
    have hp : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s :=
      (hasDerivAt_id' s).const_sub (1 : ℝ)
    simpa using hp.smul_const c
  have hderiv2 (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ (1 / 2 * (r - 1) ^ 2 - (r - 1)) • c) ((s - 2) • c) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - 1) 1 s := by
      simpa using (hasDerivAt_id' s).sub_const 1
    have hp : HasDerivAt (fun r : ℝ ↦ 1 / 2 * (r - 1) ^ 2 - (r - 1)) (s - 2) s := by
      convert ((h1.pow 2).const_mul (1 / 2 : ℝ)).sub h1 using 1
      ring
    exact hp.smul_const c
  have hu_knot : HasDerivAt u (-c) 1 := by
    have hleft : HasDerivWithinAt u (-c) (Iic 1) 1 := by
      have hmem : Icc 0 1 ∈ 𝓝[Iic 1] (1 : ℝ) := by
        rw [← Ici_inter_Iic]
        exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds one_pos)) self_mem_nhdsWithin
      refine (((hderiv1 1).hasDerivWithinAt (s := Icc 0 1)).congr ?_
        (by simp [u])).mono_of_mem_nhdsWithin hmem
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp [u]
      · simp [u, not_le.mpr hs0, hs.2]
    have hright : HasDerivWithinAt u (-c) (Ici 1) 1 := by
      have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 * (r - 1) ^ 2 - (r - 1)) • c) (-c) 1 :=
        (hderiv2 1).congr_deriv (by rw [show (1 : ℝ) - 2 = -1 by norm_num, neg_one_smul])
      refine h2.hasDerivWithinAt.congr ?_ (by simp [u])
      intro s hs
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs1
      · dsimp only [u]; norm_num
      · simp [u, not_le.mpr (by linarith : 0 < s), not_le.mpr hs1]
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hleft.union hright)
  refine ⟨c, u, hc, ⟨?_, ?_, fun t ht ↦ ?_⟩, hu_knot, ?_, ?_, ?_⟩
  · intro t ht
    simp only [u, ht.2, ↓reduceIte]
  · have h1 : ContinuousOn u (Icc (-1) 0) :=
      (continuousOn_const (c := c)).congr fun t ht ↦ by simp [u, ht.2]
    have h2 : ContinuousOn u (Icc 0 1) :=
      (Continuous.continuousOn (f := fun t : ℝ ↦ (1 - t) • c) (by fun_prop)).congr fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp [u]
        · simp [u, not_le.mpr ht0, ht.2]
    have h3 : ContinuousOn u (Icc 1 2) :=
      (Continuous.continuousOn (f := fun t : ℝ ↦ (1 / 2 * (t - 1) ^ 2 - (t - 1)) • c)
        (by fun_prop)).congr fun t ht ↦ by
          rcases eq_or_lt_of_le ht.1 with rfl | ht1
          · simp [u]
          · simp [u, not_le.mpr (by linarith : 0 < t), not_le.mpr ht1]
    rw [show Icc (-1 : ℝ) 2 = (Icc (-1) 0 ∪ Icc 0 1) ∪ Icc 1 2 by
      rw [Icc_union_Icc_eq_Icc (by norm_num) zero_le_one,
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]]
    exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed h3
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hu_eq : u =ᶠ[𝓝 t] fun s ↦ (1 - s) • c := by
        filter_upwards [Ioo_mem_nhds ht.1 ht1] with s hs
        simp [u, not_le.mpr hs.1, hs.2.le]
      have hu_del : u (t - 1) = c := by simp [u, show t - 1 ≤ 0 by linarith]
      rw [hu_del]
      exact ((hderiv1 t).congr_of_eventuallyEq hu_eq).hasDerivWithinAt
    · have hu_del : u (1 - 1) = c := by simp [u]
      rw [hu_del]
      exact hu_knot.hasDerivWithinAt
    · have hu_eq : u =ᶠ[𝓝 t] fun s ↦ (1 / 2 * (s - 1) ^ 2 - (s - 1)) • c := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        simp [u, not_le.mpr (by linarith [mem_Ioi.mp hs] : 0 < s),
          not_le.mpr (mem_Ioi.mp hs)]
      have hu_del : u (t - 1) = (2 - t) • c := by
        have h1 : ¬ t - 1 ≤ 0 := by linarith
        have h2 : t - 1 ≤ 1 := by linarith [ht.2]
        simp only [u, h1, h2, ↓reduceIte]
        congr 1; ring
      dsimp only
      rw [hu_del, ← neg_smul, neg_sub]
      exact ((hderiv2 t).congr_of_eventuallyEq hu_eq).hasDerivWithinAt
  · simp [u]
  · simp [u]
  · simp only [u, show ¬ (2 : ℝ) ≤ 0 by norm_num, show ¬ (2 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    norm_num

/-- Genuine time-varying nonautonomous witness on any `[Nontrivial E]`: with `τ = 1`, constant
history `h ≡ c` (`c ≠ 0`), and `f t u v = (2 * t) • v`, `u t = if t ≤ 0 then c else (1 + t ^ 2) • c`
solves `ODE.IsConstantDelaySolOn 1 1` with `u 0 = c` and `u 1 = (2 : ℝ) • c`. -/
theorem isConstantDelaySolOn_nonaut_delay_witness [Nontrivial E] :
    ∃ c : E, ∃ u : ℝ → E, c ≠ 0 ∧
      IsConstantDelaySolOn 1 1 (fun t _ v ↦ (2 * t) • v) (fun _ ↦ c) u ∧
      u 0 = c ∧ u 1 = (2 : ℝ) • c := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  let u : ℝ → E := fun t ↦ if t ≤ 0 then c else (1 + t ^ 2) • c
  refine ⟨c, u, hc, ⟨?_, ?_, fun t ht ↦ ?_⟩, ?_, ?_⟩
  · intro t ht
    simp only [u, ht.2, ↓reduceIte]
  · have h1 : ContinuousOn u (Icc (-1) 0) :=
      (continuousOn_const (c := c)).congr fun t ht ↦ by simp [u, ht.2]
    have h2 : ContinuousOn u (Icc 0 1) :=
      (Continuous.continuousOn (f := fun t : ℝ ↦ (1 + t ^ 2) • c) (by fun_prop)).congr
        fun t ht ↦ by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simp [u]
          · simp [u, not_le.mpr ht0]
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  · have hu_del : u (t - 1) = c := by simp [u, show t - 1 ≤ 0 by linarith [ht.2]]
    rw [hu_del]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) • c) ((2 * t) • c) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_id' t).pow 2).const_add 1
      exact hp.smul_const c
    refine hd.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [u, not_le.mpr ht.1])
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [u]
    · simp [u, not_le.mpr hs0]
  · simp [u]
  · simp [u]; norm_num

/-- Sharpness counterexample: on `ℝ`, the quadratic field `f t u v = u ^ 2` fails
`ODE.IsStepLipschitzOn _ (Icc 0 T)` for every `T ≥ 0`. -/
theorem not_isStepLipschitzOn_sq {T : ℝ} (hT : 0 ≤ T) :
    ¬ IsStepLipschitzOn (fun (_ : ℝ) (u _ : ℝ) ↦ u ^ 2) (Icc 0 T) := by
  intro hf
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOn_Icc (a := 0) (b := 0)
    (fun t ht ↦ ⟨ht.1, ht.2.trans hT⟩) le_rfl
  let x : ℝ := max K 0 + 1
  have hx_pos : 0 < x := by positivity
  have hlip := hK 0 ⟨le_rfl, le_rfl⟩ 0 (by simp) x 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.norm_eq_abs,
    abs_sq, abs_of_pos hx_pos] at hlip
  nlinarith [le_max_left K 0]

/-- Sharpness counterexample (initial-value mismatch): on any `[Nontrivial E]`, for `0 ≤ τ` and
`0 ≤ T`, the zero curve fails to solve `ODE.IsConstantDelaySolOn τ T` from a nonzero constant
history. -/
theorem not_isConstantDelaySolOn_zero_of_ne_zero [Nontrivial E] {τ T : ℝ} (hτ : 0 ≤ τ)
    (f : ℝ → E → E → E) : ∃ h : ℝ → E, ¬ IsConstantDelaySolOn τ T f h 0 := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ c, fun hu ↦ hc (by simpa using (hu.apply_zero hτ).symm)⟩

/-- Sharpness counterexample (discontinuous history): on any `[Nontrivial E]`, for `0 < τ` and
`0 ≤ T`, an initial history with a jump at `0` admits no `ODE.IsConstantDelaySolOn τ T` solution
for any vector field `f`. -/
theorem not_exists_isConstantDelaySolOn_of_discontinuous_history [Nontrivial E] {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 ≤ T) (f : ℝ → E → E → E) :
    ∃ h : ℝ → E, ¬ ∃ u : ℝ → E, IsConstantDelaySolOn τ T f h u := by
  classical
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  let h : ℝ → E := fun θ ↦ if θ = 0 then c else 0
  refine ⟨h, fun ⟨u, hu⟩ ↦ hc ?_⟩
  have hh_cont : ContinuousOn h (Icc (-τ) 0) :=
    (hu.continuousOn.mono (Icc_subset_Icc_right hT)).congr fun θ hθ ↦ (hu.eqOn hθ).symm
  have hcwa : ContinuousWithinAt h (Icc (-τ) 0) 0 := hh_cont 0 ⟨neg_nonpos.mpr hτ.le, le_rfl⟩
  let seq : ℕ → ℝ := fun n ↦ -τ / ((n : ℝ) + 2)
  have hmem : ∀ n : ℕ, seq n ∈ Icc (-τ) 0 := fun n ↦ by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) hpos.le⟩
    rw [neg_le, ← neg_div, neg_neg]
    exact div_le_self hτ.le hn
  have hval : ∀ n : ℕ, h (seq n) = 0 := fun n ↦ by
    have hne : seq n ≠ 0 := div_ne_zero (neg_ne_zero.mpr hτ.ne') (by positivity)
    dsimp only [h]
    split_ifs with h0
    · exact absurd h0 hne
    · rfl
  have htend_seq : Tendsto seq atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [seq] using tendsto_const_nhds.div_atTop hadd
  have htend_within : Tendsto seq atTop (𝓝[Icc (-τ) 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend_seq
      (Eventually.of_forall hmem)
  have hlim0 : Tendsto (fun n : ℕ ↦ h (seq n)) atTop (𝓝 0) := by
    simpa only [hval] using tendsto_const_nhds
  have hlimc : Tendsto (fun n : ℕ ↦ h (seq n)) atTop (𝓝 c) := by
    have h0 : h 0 = c := by simp [h]
    rw [← h0]
    exact hcwa.tendsto.comp htend_within
  exact tendsto_nhds_unique hlimc hlim0

/-- Sharpness counterexample (autonomous RFDE bridge): on `ℝ`, a discontinuous autonomous field
`g` can admit a global constant-delay solution `u` with smooth initial history `h` that fails
`ODE.IsGlobalRetardedSol` at `t = 0`, showing continuity of `g` is required in
`ODE.isGlobalRetardedSol_of_isGlobalConstantDelaySol`. -/
theorem exists_isGlobalConstantDelaySol_not_isGlobalRetardedSol_of_discontinuous :
    ∃ (g : ℝ → ℝ → ℝ) (h u : ℝ → ℝ),
      IsGlobalConstantDelaySol 1 (fun _ ↦ g) h u ∧
        ¬ IsGlobalRetardedSol 1 (fun φ ↦ g (φ 0) (φ (-1))) h u := by
  classical
  let g : ℝ → ℝ → ℝ := fun _ y ↦ if y = 0 then 0 else 1
  let h : ℝ → ℝ := fun θ ↦ θ + 1
  let u : ℝ → ℝ := fun t ↦ t + 1
  refine ⟨g, h, u, ⟨eqOn_refl _ _, Continuous.continuousOn (by fun_prop), fun t ht ↦ ?_⟩, ?_⟩
  · have hu_del : u (t - 1) ≠ 0 := by
      have ht_pos : 0 < t := mem_Ioi.mp ht
      dsimp only [u]
      linarith
    have hg_eq : g (u t) (u (t - 1)) = 1 := by
      dsimp only [g]
      split_ifs with h0
      · exact absurd h0 hu_del
      · rfl
    dsimp only
    rw [hg_eq]
    simpa [u] using (hasDerivAt_id' t).add_const 1
  · intro hret
    have hd0 := hret.hasDerivWithinAt 0 le_rfl
    have hval0 : (fun φ : ℝ → ℝ ↦ g (φ 0) (φ (-1))) (historySegment u 0) = 0 := by
      simp [g, u]
    rw [show g (historySegment u 0 0) (historySegment u 0 (-1)) =
      (fun φ : ℝ → ℝ ↦ g (φ 0) (φ (-1))) (historySegment u 0) from rfl, hval0] at hd0
    have hd1 : HasDerivWithinAt u 1 (Ici 0) 0 := by
      simpa [u] using ((hasDerivAt_id' (0 : ℝ)).add_const 1).hasDerivWithinAt
    have hcontra := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd1 hd0
    exact one_ne_zero hcontra

end Witnesses

end ODE
