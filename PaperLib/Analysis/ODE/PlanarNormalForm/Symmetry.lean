/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Linear Conjugacy, Space-Time Rescaling, Reversing Symmetries, and Orbit Segments

Reusable theory for symmetries of autonomous ordinary differential equations
$\dot{x} = f(x)$ on real normed and Banach spaces, with specialized planar monodromy and
implicit-function continuation results:

1. **Linear conjugacy & periodic orbits**: `ODE.IsPeriodicOrbit` with `_def`/`_iff` and
   invariance of derivatives, periodic orbits, Fréchet derivatives, and `ODE.globalSolution` under
   continuous linear equivalences `e : E ≃L[ℝ] F` (`ODE.hasDerivAt_conj_iff`,
   `ODE.isPeriodicOrbit_conj_iff`, `ODE.fderiv_conj_apply`, `ODE.lipschitzWith_conj`,
   `ODE.globalSolution_conj`).
2. **Isotropic space-time rescaling**: trajectory derivative equivalences (`ODE.hasDerivAt_rescale`,
   `ODE.hasDerivAt_rescale_iff`, `ODE.hasDerivAt_rescale_sq_iff`) and forward global solution
   equivalences (`ODE.isGlobalForwardODESol_rescale_iff`,
   `ODE.isGlobalForwardODESol_rescale_univ_iff`) under `f (ρ • y) = c • g y`.
3. **Time-reversal / reversing symmetries**: `ODE.IsReversingSymmetry` (`R² = id`,
   `f ∘ R = -R ∘ f`), reversed-time trajectory transformation (`ODE.hasDerivAt_reversing_rev`),
   linearization anticommutation (`ODE.fderiv_reversing_comm`), zero-trace obstruction on `Fix R`
   (`ODE.trace_eq_zero_of_isReversingSymmetry`, `ODE.trace_eq_zero_of_isReversingSymmetry_pi`),
   failure of local asymptotic stability at fixed equilibria
   (`ODE.not_isLocallyAsymptoticallyStable_of_isReversingSymmetry_fixed`), and forward-to-backward
   stability transfer (`ODE.isLyapunovStable_reversing_iff`,
   `ODE.isLocallyAsymptoticallyStable_reversing_iff`).
4. **Planar reversing-symmetric periodic orbits, monodromy, and IFT families**:
   symmetry of orbits crossing `Fix R` (`ODE.periodic_reversing_symm_of_fixed`), vanishing
   trace integral (`ODE.integral_trace_eq_zero_of_isReversingSymmetry`), unimodular monodromy
   (`ODE.det_monodromyOp_eq_one_of_isReversingSymmetry`), unit Floquet multiplier and trace `2`
   (`ODE.exists_ne_zero_monodromyOp_mulVec_of_isReversingSymmetry`,
   `ODE.trace_monodromyOp_eq_two_of_isReversingSymmetry`), and local `C¹` continuation of symmetric
   periodic orbits (`ODE.exists_periodicOrbit_family_of_isReversingSymmetry_of_fixed`,
   `ODE.exists_periodicOrbit_family_of_isReversingSymmetry`).
5. **`[0, 1]` orbit segments**: `ODE.IsOrbitSegment` and boundary-value equivalences with
   `ODE.globalSolution` (`ODE.isOrbitSegment_iff_globalSolution`) and locally Lipschitz ODE
   trajectories (`ODE.isOrbitSegment_iff_hasDerivWithinAt_on_Icc`,
   `ODE.isOrbitSegment_iff_hasDerivAt_on_Icc`).
6. **Active and sharpness witnesses**: the reversing-symmetric harmonic oscillator
   `ODE.harmonicField` with reflection `ODE.reflectionFstNeg`
   (`ODE.harmonicField_reversing_witness`) versus the non-reversing damped oscillator
   `ODE.dampedOscillatorField` (`ODE.dampedOscillatorField_witness`).

## Main declarations

* `ODE.IsPeriodicOrbit`, `ODE.isPeriodicOrbit_def`, `ODE.isPeriodicOrbit_iff`,
  `ODE.hasDerivAt_conj_iff`, `ODE.isPeriodicOrbit_conj_iff`, `ODE.fderiv_conj_apply`,
  `ODE.lipschitzWith_conj`, `ODE.globalSolution_conj`.
* `ODE.hasDerivAt_rescale`, `ODE.hasDerivAt_rescale_iff`, `ODE.hasDerivAt_rescale_sq_iff`,
  `ODE.isGlobalForwardODESol_rescale_iff`, `ODE.isGlobalForwardODESol_rescale_univ_iff`.
* `ODE.IsReversingSymmetry`, `ODE.isReversingSymmetry_def`, `ODE.isReversingSymmetry_iff`,
  `ODE.hasDerivAt_reversing_rev`, `ODE.fderiv_reversing_comm`, `ODE.prodCLMMatrix`,
  `ODE.prodFDerivMatrix`, `ODE.trace_eq_zero_of_isReversingSymmetry`,
  `ODE.trace_eq_zero_of_isReversingSymmetry_pi`,
  `ODE.not_isLocallyAsymptoticallyStable_of_isReversingSymmetry_fixed`,
  `ODE.isLyapunovStable_reversing_iff`, `ODE.isLocallyAsymptoticallyStable_reversing_iff`.
* `ODE.periodic_reversing_symm_of_fixed`, `ODE.integral_trace_eq_zero_of_isReversingSymmetry`,
  `ODE.det_monodromyOp_eq_one_of_isReversingSymmetry`,
  `ODE.exists_ne_zero_monodromyOp_mulVec_of_isReversingSymmetry`,
  `ODE.trace_monodromyOp_eq_two_of_isReversingSymmetry`,
  `ODE.exists_periodicOrbit_family_of_isReversingSymmetry_of_fixed`,
  `ODE.exists_periodicOrbit_family_of_isReversingSymmetry`.
* `ODE.IsOrbitSegment`, `ODE.isOrbitSegment_def`, `ODE.isOrbitSegment_iff`,
  `ODE.isOrbitSegment_iff_globalSolution`, `ODE.isOrbitSegment_iff_hasDerivWithinAt_on_Icc`,
  `ODE.isOrbitSegment_iff_hasDerivAt_on_Icc`.
* `ODE.harmonicField`, `ODE.reflectionFstNeg`, `ODE.dampedOscillatorField`,
  `ODE.harmonicField_reversing_witness`, `ODE.dampedOscillatorField_witness`.

## References

* Peter Ashwin, Claire Postlethwaite, Jan Sieber, *Local interaction of two systems with
  saddle-node bifurcations: mutualistic and mixed cases*, arXiv:2605.03557 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped ContDiff Matrix.Norms.Operator NNReal

namespace ODE

/-! ### 1. Linear Conjugacy and Periodic Orbits -/

section PeriodicOrbitAndConj

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A curve `γ : ℝ → E` is a **`T`-periodic orbit** of an autonomous vector field `f : E → E` if
`0 < T`, `γ` is `T`-periodic, and `HasDerivAt γ (f (γ t)) t` holds for all `t : ℝ`. -/
def IsPeriodicOrbit (f : E → E) (T : ℝ) (γ : ℝ → E) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ ∀ t, HasDerivAt γ (f (γ t)) t

/-- Defining equality for `ODE.IsPeriodicOrbit`. -/
theorem isPeriodicOrbit_def (f : E → E) (T : ℝ) (γ : ℝ → E) :
    IsPeriodicOrbit f T γ = (0 < T ∧ Function.Periodic γ T ∧ ∀ t, HasDerivAt γ (f (γ t)) t) :=
  rfl

/-- Characterization of `ODE.IsPeriodicOrbit`. -/
@[simp, grind =]
theorem isPeriodicOrbit_iff {f : E → E} {T : ℝ} {γ : ℝ → E} :
    IsPeriodicOrbit f T γ ↔ 0 < T ∧ Function.Periodic γ T ∧ ∀ t, HasDerivAt γ (f (γ t)) t :=
  Iff.rfl

theorem IsPeriodicOrbit.pos {f : E → E} {T : ℝ} {γ : ℝ → E} (h : IsPeriodicOrbit f T γ) :
    0 < T := h.1

theorem IsPeriodicOrbit.periodic {f : E → E} {T : ℝ} {γ : ℝ → E} (h : IsPeriodicOrbit f T γ) :
    Function.Periodic γ T := h.2.1

theorem IsPeriodicOrbit.hasDerivAt {f : E → E} {T : ℝ} {γ : ℝ → E} (h : IsPeriodicOrbit f T γ)
    (t : ℝ) : HasDerivAt γ (f (γ t)) t := h.2.2 t

theorem IsPeriodicOrbit.continuous {f : E → E} {T : ℝ} {γ : ℝ → E} (h : IsPeriodicOrbit f T γ) :
    Continuous γ :=
  continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt t).continuousAt

/-- Every periodic orbit restricts to a global forward ODE solution on `[0, ∞)` in `Set.univ`. -/
theorem IsPeriodicOrbit.isGlobalForwardODESol {f : E → E} {T : ℝ} {γ : ℝ → E}
    (h : IsPeriodicOrbit f T γ) : IsGlobalForwardODESol f univ (γ 0) γ :=
  ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ (h.hasDerivAt t).hasDerivWithinAt⟩

/-- A continuous linear equivalence `e : E ≃L[ℝ] F` preserves and reflects `HasDerivAt` along
`t ↦ e (γ t)`. -/
theorem hasDerivAt_conj_iff (e : E ≃L[ℝ] F) {γ : ℝ → E} {v : E} {t : ℝ} :
    HasDerivAt (fun s ↦ e (γ s)) (e v) t ↔ HasDerivAt γ v t := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.hasFDerivAt.comp_hasDerivAt t h⟩
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using e.symm.hasFDerivAt.comp_hasDerivAt t h

/-- Periodic orbits of `f` correspond bijectively under `e : E ≃L[ℝ] F` to periodic orbits of the
conjugated vector field `fun y ↦ e (f (e.symm y))`. -/
theorem isPeriodicOrbit_conj_iff (e : E ≃L[ℝ] F) (f : E → E) (T : ℝ) (γ : ℝ → E) :
    IsPeriodicOrbit (fun y ↦ e (f (e.symm y))) T (fun t ↦ e (γ t)) ↔ IsPeriodicOrbit f T γ := by
  simp only [isPeriodicOrbit_iff, Function.Periodic, e.injective.eq_iff,
    ContinuousLinearEquiv.symm_apply_apply, hasDerivAt_conj_iff]

/-- Conjugation formula for the Fréchet derivative: `fderiv ℝ (fun y ↦ e (f (e.symm y))) (e x)`
equals `(e : E →L[ℝ] F) ∘L fderiv ℝ f x ∘L (e.symm : F →L[ℝ] E)`, unconditionally. -/
theorem fderiv_conj_apply (e : E ≃L[ℝ] F) (f : E → E) (x : E) :
    fderiv ℝ (fun y ↦ e (f (e.symm y))) (e x) =
      (e : E →L[ℝ] F) ∘L fderiv ℝ f x ∘L (e.symm : F →L[ℝ] E) := by
  by_cases hdiff : DifferentiableAt ℝ f x
  · have hdiff' : DifferentiableAt ℝ f (e.symm (e x)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hdiff
    have h2 : HasFDerivAt (fun y ↦ e (f (e.symm y)))
        ((e : E →L[ℝ] F) ∘L (fderiv ℝ f (e.symm (e x)) ∘L (e.symm : F →L[ℝ] E))) (e x) :=
      e.hasFDerivAt.comp (e x) (hdiff'.hasFDerivAt.comp (e x) e.symm.hasFDerivAt)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h2.fderiv
  · have hndiff : ¬ DifferentiableAt ℝ (fun y ↦ e (f (e.symm y))) (e x) := by
      intro hc
      have hrec : DifferentiableAt ℝ (fun z ↦ e.symm (e (f (e.symm (e z))))) x :=
        e.symm.differentiableAt.comp x (hc.comp x e.differentiableAt)
      exact hdiff (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hrec)
    rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hndiff,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- Conjugating a globally `K`-Lipschitz field `v` by `e : E ≃L[ℝ] F` yields a globally Lipschitz
field with constant `‖(e : E →L[ℝ] F)‖₊ * K * ‖(e.symm : F →L[ℝ] E)‖₊`. -/
theorem lipschitzWith_conj (e : E ≃L[ℝ] F) {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) :
    LipschitzWith (‖(e : E →L[ℝ] F)‖₊ * K * ‖(e.symm : F →L[ℝ] E)‖₊)
      (fun y ↦ e (v (e.symm y))) :=
  ((e : E →L[ℝ] F).lipschitzWith.comp hv).comp (e.symm : F →L[ℝ] E).lipschitzWith

/-- Conjugation of `ODE.globalSolution` by a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem globalSolution_conj [CompleteSpace E] [CompleteSpace F] (e : E ≃L[ℝ] F)
    {v : E → E} {K K' : ℝ≥0} (hv : LipschitzWith K v)
    (hv' : LipschitzWith K' (fun y ↦ e (v (e.symm y)))) (x : E) (t : ℝ) :
    globalSolution (fun y ↦ e (v (e.symm y))) hv' (e x) t = e (globalSolution v hv x t) := by
  have hsol : ∀ s : ℝ, HasDerivAt (fun r ↦ e (globalSolution v hv x r))
      ((fun y ↦ e (v (e.symm y))) (e (globalSolution v hv x s))) s := fun s ↦ by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (hasDerivAt_conj_iff e).mpr (hasDerivAt_globalSolution v hv x s)
  have heq := eq_globalSolution (fun y ↦ e (v (e.symm y))) hv' hsol
  simpa only [globalSolution_zero] using (congrFun heq t).symm

end PeriodicOrbitAndConj

/-! ### 2. Isotropic Space-Time Rescaling -/

section Rescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sufficient derivative rule for isotropic space-time rescaling `t ↦ ρ • y ((c / ρ) * t)` when
`f (ρ • z) = c • g z` and `ρ ≠ 0`. -/
theorem hasDerivAt_rescale {f g : E → E} {ρ c : ℝ} (hρ : ρ ≠ 0)
    (hscale : ∀ z, f (ρ • z) = c • g z) {y : ℝ → E} {t : ℝ}
    (hy : HasDerivAt y (g (y ((c / ρ) * t))) ((c / ρ) * t)) :
    HasDerivAt (fun s ↦ ρ • y ((c / ρ) * s)) (f (ρ • y ((c / ρ) * t))) t := by
  have hcomp : HasDerivAt (fun s ↦ y ((c / ρ) * s)) ((c / ρ) • g (y ((c / ρ) * t))) t := by
    simpa only [Function.comp_def, mul_one] using
      hy.scomp t ((hasDerivAt_id t).const_mul (c / ρ))
  refine (hcomp.const_smul ρ).congr_deriv ?_
  rw [hscale, smul_smul, mul_div_cancel₀ c hρ]

/-- Exact derivative equivalence for isotropic space-time rescaling when `ρ ≠ 0` and `c ≠ 0`:
`t ↦ ρ • y ((c / ρ) * t)` solves `f` at `t` if and only if `y` solves `g` at `(c / ρ) * t`. -/
theorem hasDerivAt_rescale_iff {f g : E → E} {ρ c : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0)
    (hscale : ∀ z, f (ρ • z) = c • g z) (y : ℝ → E) (t : ℝ) :
    HasDerivAt (fun s ↦ ρ • y ((c / ρ) * s)) (f (ρ • y ((c / ρ) * t))) t ↔
      HasDerivAt y (g (y ((c / ρ) * t))) ((c / ρ) * t) := by
  refine ⟨fun hz ↦ ?_, hasDerivAt_rescale hρ hscale⟩
  set a : ℝ := c / ρ
  have ha : a ≠ 0 := div_ne_zero hc hρ
  have hfun : y = fun u ↦ ρ⁻¹ • (fun s ↦ ρ • y (a * s)) (a⁻¹ * u) := by
    ext u; simp only [← mul_assoc, mul_inv_cancel₀ ha, one_mul, smul_smul, inv_mul_cancel₀ hρ,
      one_smul]
  have hz' : HasDerivAt (fun s ↦ ρ • y (a * s)) (f (ρ • y (a * t))) (a⁻¹ * (a * t)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ ha, one_mul] using hz
  have hcomp : HasDerivAt (fun u ↦ (fun s ↦ ρ • y (a * s)) (a⁻¹ * u))
      (a⁻¹ • f (ρ • y (a * t))) (a * t) := by
    simpa only [Function.comp_def, mul_one] using
      hz'.scomp (a * t) ((hasDerivAt_id (a * t)).const_mul a⁻¹)
  have hderiv : HasDerivAt (fun u ↦ ρ⁻¹ • (fun s ↦ ρ • y (a * s)) (a⁻¹ * u))
      (g (y (a * t))) (a * t) := by
    refine (hcomp.const_smul ρ⁻¹).congr_deriv ?_
    rw [hscale, smul_smul, smul_smul]
    have hcoef : ρ⁻¹ * a⁻¹ * c = 1 := by dsimp [a]; field_simp [hρ, hc]
    rw [hcoef, one_smul]
  exact hderiv.congr_of_eventuallyEq (.of_forall fun u ↦ congrFun hfun u)

/-- Quadratic-scaling specialization (`c = ρ ^ 2`, `(c / ρ) * t = ρ * t`) of
`ODE.hasDerivAt_rescale_iff`. -/
theorem hasDerivAt_rescale_sq_iff {f g : E → E} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hscale : ∀ z, f (ρ • z) = ρ ^ 2 • g z) (y : ℝ → E) (t : ℝ) :
    HasDerivAt (fun s ↦ ρ • y (ρ * s)) (f (ρ • y (ρ * t))) t ↔
      HasDerivAt y (g (y (ρ * t))) (ρ * t) := by
  simpa only [sq, mul_div_cancel_left₀ ρ hρ] using
    hasDerivAt_rescale_iff hρ (pow_ne_zero 2 hρ) hscale y t

private lemma smul_mem_smul_image_iff {ρ : ℝ} (hρ : ρ ≠ 0) (Ω : Set E) (z : E) :
    ρ • z ∈ (fun w ↦ ρ • w) '' Ω ↔ z ∈ Ω :=
  ⟨fun ⟨w, hw, hwz⟩ ↦ by
    dsimp only at hwz
    have : w = z := by
      calc w = ρ⁻¹ • (ρ • w) := by rw [smul_smul, inv_mul_cancel₀ hρ, one_smul]
        _ = ρ⁻¹ • (ρ • z) := by rw [hwz]
        _ = z := by rw [smul_smul, inv_mul_cancel₀ hρ, one_smul]
    rwa [← this], fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- Forward global ODE solution equivalence under positive isotropic space-time rescaling
(`0 < ρ`, `0 < c`). -/
theorem isGlobalForwardODESol_rescale_iff {f g : E → E} {Ω : Set E} {ρ c : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hscale : ∀ z, f (ρ • z) = c • g z) (y₀ : E) (y : ℝ → E) :
    IsGlobalForwardODESol f ((fun z ↦ ρ • z) '' Ω) (ρ • y₀)
        (fun t ↦ ρ • y ((c / ρ) * t)) ↔
      IsGlobalForwardODESol g Ω y₀ y := by
  set a : ℝ := c / ρ
  have ha : 0 < a := div_pos hc hρ
  have hmaps_fwd : MapsTo (fun s : ℝ ↦ a * s) (Ici 0) (Ici 0) :=
    fun _ hs ↦ mul_nonneg ha.le hs
  have hmaps_bwd : MapsTo (fun u : ℝ ↦ a⁻¹ * u) (Ici 0) (Ici 0) :=
    fun _ hu ↦ mul_nonneg (inv_nonneg.mpr ha.le) hu
  have hinit : ρ • y ((c / ρ) * 0) = ρ • y₀ ↔ y 0 = y₀ := by
    rw [mul_zero]
    exact ⟨fun h ↦ by
      simpa only [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul] using congrArg (ρ⁻¹ • ·) h,
      fun h ↦ by rw [h]⟩
  constructor
  · rintro ⟨hz0, hz_mem, hz_deriv⟩
    refine ⟨hinit.mp hz0, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have ht := hz_mem (a⁻¹ * u) (hmaps_bwd hu)
      dsimp only at ht
      rw [show a * (a⁻¹ * u) = u by dsimp [a]; field_simp [hc.ne', hρ.ne']] at ht
      exact (smul_mem_smul_image_iff hρ.ne' Ω (y u)).mp ht
    · have hfun : y = fun v ↦ ρ⁻¹ • (fun s ↦ ρ • y (a * s)) (a⁻¹ * v) := by
        ext v; simp only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, smul_smul,
          inv_mul_cancel₀ hρ.ne', one_smul]
      have hz_at : HasDerivWithinAt (fun s ↦ ρ • y (a * s)) (f (ρ • y u)) (Ici 0) (a⁻¹ * u) := by
        have ht := hz_deriv (a⁻¹ * u) (hmaps_bwd hu)
        dsimp only at ht
        rwa [show a * (a⁻¹ * u) = u by dsimp [a]; field_simp [hc.ne', hρ.ne']] at ht
      have hcomp : HasDerivWithinAt (fun v ↦ (fun s ↦ ρ • y (a * s)) (a⁻¹ * v))
          (a⁻¹ • f (ρ • y u)) (Ici 0) u := by
        simpa only [Function.comp_def, mul_one] using
          hz_at.scomp u ((hasDerivAt_id u).const_mul a⁻¹).hasDerivWithinAt hmaps_bwd
      have hderiv : HasDerivWithinAt (fun v ↦ ρ⁻¹ • (fun s ↦ ρ • y (a * s)) (a⁻¹ * v))
          (g (y u)) (Ici 0) u := by
        refine (hcomp.const_smul ρ⁻¹).congr_deriv ?_
        rw [hscale, smul_smul, smul_smul]
        have hcoef : ρ⁻¹ * a⁻¹ * c = 1 := by dsimp [a]; field_simp [hρ.ne', hc.ne']
        rw [hcoef, one_smul]
      exact hderiv.congr (fun v _ ↦ congrFun hfun v) (congrFun hfun u)
  · rintro ⟨hy0, hy_mem, hy_deriv⟩
    refine ⟨hinit.mpr hy0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (smul_mem_smul_image_iff hρ.ne' Ω (y (a * t))).mpr (hy_mem (a * t) (hmaps_fwd ht))
    · have hcomp : HasDerivWithinAt (fun s ↦ y (a * s)) (a • g (y (a * t))) (Ici 0) t := by
        simpa only [Function.comp_def, mul_one] using
          (hy_deriv (a * t) (hmaps_fwd ht)).scomp t
            ((hasDerivAt_id t).const_mul a).hasDerivWithinAt hmaps_fwd
      refine (hcomp.const_smul ρ).congr_deriv ?_
      rw [hscale, smul_smul, mul_div_cancel₀ c hρ.ne']

/-- Full-space (`Set.univ`) specialization of `ODE.isGlobalForwardODESol_rescale_iff`. -/
theorem isGlobalForwardODESol_rescale_univ_iff {f g : E → E} {ρ c : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hscale : ∀ z, f (ρ • z) = c • g z) (y₀ : E) (y : ℝ → E) :
    IsGlobalForwardODESol f univ (ρ • y₀) (fun t ↦ ρ • y ((c / ρ) * t)) ↔
      IsGlobalForwardODESol g univ y₀ y := by
  have huniv : (fun z : E ↦ ρ • z) '' univ = univ :=
    eq_univ_iff_forall.mpr fun z ↦ ⟨ρ⁻¹ • z, mem_univ _, by simp [smul_smul, hρ.ne']⟩
  simpa only [huniv] using isGlobalForwardODESol_rescale_iff (Ω := univ) hρ hc hscale y₀ y

end Rescaling

/-! ### 3. Time-Reversal Symmetries, Linearization, and Stability Obstructions -/

section ReversingSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear operator `R : E →L[ℝ] E` is a **reversing symmetry** (time-reversal
symmetry) for an autonomous vector field `f : E → E` if `R` is an involution (`∀ p, R (R p) = p`)
and `f (R p) = -R (f p)` everywhere on `E`. -/
def IsReversingSymmetry (f : E → E) (R : E →L[ℝ] E) : Prop :=
  (∀ p, R (R p) = p) ∧ (∀ p, f (R p) = -R (f p))

/-- Defining equality for `ODE.IsReversingSymmetry`. -/
theorem isReversingSymmetry_def (f : E → E) (R : E →L[ℝ] E) :
    IsReversingSymmetry f R = ((∀ p, R (R p) = p) ∧ (∀ p, f (R p) = -R (f p))) := rfl

/-- Characterization of `ODE.IsReversingSymmetry`. -/
@[simp, grind =]
theorem isReversingSymmetry_iff {f : E → E} {R : E →L[ℝ] E} :
    IsReversingSymmetry f R ↔ (∀ p, R (R p) = p) ∧ (∀ p, f (R p) = -R (f p)) := Iff.rfl

theorem IsReversingSymmetry.involutive {f : E → E} {R : E →L[ℝ] E}
    (h : IsReversingSymmetry f R) (p : E) : R (R p) = p := h.1 p

theorem IsReversingSymmetry.map_apply {f : E → E} {R : E →L[ℝ] E}
    (h : IsReversingSymmetry f R) (p : E) : f (R p) = -R (f p) := h.2 p

theorem IsReversingSymmetry.neg {f : E → E} {R : E →L[ℝ] E}
    (h : IsReversingSymmetry f R) : IsReversingSymmetry (-f) R :=
  ⟨h.1, fun p ↦ by simp [h.2 p]⟩

theorem IsReversingSymmetry.map_fixed_neg {f : E → E} {R : E →L[ℝ] E}
    (h : IsReversingSymmetry f R) {p : E} (hp : R p = p) : R (f p) = -f p := by
  have := h.2 p; rw [hp] at this
  simpa only [h.1 (f p), map_neg] using congrArg R this

/-- Reversing time and applying `R` turns a solution at `-t` into a solution at `t`. -/
theorem hasDerivAt_reversing_rev {f : E → E} {R : E →L[ℝ] E}
    (hR : IsReversingSymmetry f R) {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (f (γ (-t))) (-t)) :
    HasDerivAt (fun s ↦ R (γ (-s))) (f (R (γ (-t)))) t := by
  have hcomp : HasDerivAt (fun s ↦ γ (-s)) (-f (γ (-t))) t := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      hγ.scomp t (hasDerivAt_neg t)
  refine (R.hasFDerivAt.comp_hasDerivAt t hcomp).congr_deriv ?_
  rw [map_neg, hR.2 (γ (-t))]

/-- At any fixed point `R p = p`, the Fréchet derivative `fderiv ℝ f p` anticommutes with `R`:
`fderiv ℝ f p ∘L R = -(R ∘L fderiv ℝ f p)`. -/
theorem fderiv_reversing_comm {f : E → E} {R : E →L[ℝ] E} {p : E}
    (hR : IsReversingSymmetry f R) (hp : R p = p) :
    fderiv ℝ f p ∘L R = -(R ∘L fderiv ℝ f p) := by
  by_cases hdiff : DifferentiableAt ℝ f p
  · have h1 : HasFDerivAt (fun x ↦ f (R x)) (fderiv ℝ f p ∘L R) p := by
      have hfd : HasFDerivAt f (fderiv ℝ f p) (R p) := by rw [hp]; exact hdiff.hasFDerivAt
      exact hfd.comp p R.hasFDerivAt
    have h2 : HasFDerivAt (fun x ↦ -R (f x)) (-(R ∘L fderiv ℝ f p)) p :=
      (R.hasFDerivAt.comp p hdiff.hasFDerivAt).neg
    have heq : (fun x ↦ f (R x)) = (fun x ↦ -R (f x)) := funext hR.2
    rw [heq] at h1
    exact h1.unique h2
  · simp only [fderiv_zero_of_not_differentiableAt hdiff, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, neg_zero]

private def reversingEquiv {f : E → E} {R : E →L[ℝ] E} (hR : IsReversingSymmetry f R) :
    E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap R R
    (ContinuousLinearMap.ext hR.1) (ContinuousLinearMap.ext hR.1)

private lemma reversingEquiv_conj {f : E → E} {R : E →L[ℝ] E} (hR : IsReversingSymmetry f R) :
    (fun y ↦ reversingEquiv hR (f ((reversingEquiv hR).symm y))) = -f := by
  ext y
  change R (f (R y)) = -f y
  rw [hR.2 y, map_neg, hR.1 (f y)]

/-- Reversing symmetry swaps Lyapunov stability between `f` at `R p` and `-f` at `p`. -/
theorem isLyapunovStable_reversing_iff {f : E → E} {R : E →L[ℝ] E}
    (hR : IsReversingSymmetry f R) (p : E) :
    IsLyapunovStable f (R p) ↔ IsLyapunovStable (-f) p := by
  have h := isLyapunovStable_conj_iff (reversingEquiv hR) f (R p)
  rw [reversingEquiv_conj hR] at h
  change IsLyapunovStable (-f) (R (R p)) ↔ IsLyapunovStable f (R p) at h
  rw [hR.1 p] at h
  exact h.symm

/-- Reversing symmetry swaps local asymptotic stability between `f` at `R p` and `-f` at `p`. -/
theorem isLocallyAsymptoticallyStable_reversing_iff {f : E → E} {R : E →L[ℝ] E}
    (hR : IsReversingSymmetry f R) (p : E) :
    IsLocallyAsymptoticallyStable f (R p) ↔ IsLocallyAsymptoticallyStable (-f) p := by
  have h := isLocallyAsymptoticallyStable_conj_iff (reversingEquiv hR) f (R p)
  rw [reversingEquiv_conj hR] at h
  change IsLocallyAsymptoticallyStable (-f) (R (R p)) ↔ IsLocallyAsymptoticallyStable f (R p)
    at h
  rw [hR.1 p] at h
  exact h.symm

private lemma not_isLocallyAsymptoticallyStable_of_isReversingSymmetry_fixed_aux
    [ProperSpace E] [Nontrivial E] {f : E → E} {R : E →L[ℝ] E} {p₀ : E}
    (hf_lip : LocallyLipschitzOn univ f) (hR : IsReversingSymmetry f R) (hp₀ : R p₀ = p₀) :
    ¬ IsLocallyAsymptoticallyStable f p₀ := by
  intro hstab
  have hlyap := hstab.1
  obtain ⟨δ₀, hδ₀, hattr⟩ := hstab.2
  obtain ⟨δ₁, hδ₁, htrap₁⟩ := hlyap.2 1 zero_lt_one
  let r : ℝ := min (min (δ₀ / 2) (δ₁ / 2)) (1 / 2)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hδ₀) (half_pos hδ₁)) (by norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let q : E := p₀ + (r / ‖v‖) • v
  have hq_norm : ‖q - p₀‖ = r := by
    simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr_pos (norm_pos_iff.mpr hv))]
    exact div_mul_cancel₀ r hv_norm
  have hq_mem : q ∈ closedBall p₀ 1 := by
    rw [mem_closedBall, dist_eq_norm, hq_norm]
    exact (min_le_right _ _).trans (by norm_num)
  have htrap : ∀ T ≥ 0, ∀ y : ℝ → E, IsLocalForwardODESol f univ q T y →
      ∀ t ∈ Icc 0 T, y t ∈ closedBall p₀ 1 := fun T hT y hy t ht ↦ by
    have hlt := htrap₁ T hT y (by rw [hy.apply_zero]; exact hy)
      (by
        rw [hy.apply_zero, hq_norm]
        exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁)))
      t ht
    rw [mem_closedBall, dist_eq_norm]; exact hlt.le
  obtain ⟨x, hx_sol, _⟩ := exists_globalForwardODESol_of_compact_trap isOpen_univ hf_lip
    (isCompact_closedBall p₀ 1) (subset_univ _) hq_mem htrap
  have hx_tend : Tendsto x atTop (𝓝 p₀) := hattr x (by rw [hx_sol.apply_zero]; exact hx_sol)
    (by
      rw [hx_sol.apply_zero, hq_norm]
      exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀)))
  have hRq_ne : R q - p₀ ≠ 0 := fun h0 ↦ by
    have hdiff : R (q - p₀) = 0 := by rw [map_sub, hp₀, h0]
    have hqp : q - p₀ = 0 := by simpa only [hR.1 (q - p₀), map_zero] using congrArg R hdiff
    have hr0 : r = 0 := by rw [← hq_norm, hqp, norm_zero]
    exact hr_pos.ne' hr0
  let ε : ℝ := ‖R q - p₀‖
  have hε : 0 < ε := norm_pos_iff.mpr hRq_ne
  obtain ⟨δ₂, hδ₂, hstab₂⟩ := hlyap.2 ε hε
  have hRx_tend : Tendsto (fun t ↦ R (x t)) atTop (𝓝 p₀) := by
    simpa only [Function.comp_def, hp₀] using (R.continuous.tendsto p₀).comp hx_tend
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hRx_tend δ₂ hδ₂
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hRT_close : ‖R (x T) - p₀‖ < δ₂ := by
    simpa only [dist_eq_norm] using hT₀ T (le_max_left _ _)
  let y : ℝ → E := fun t ↦ R (x (T - t))
  have hy_sol : IsLocalForwardODESol f univ (R (x T)) T y := by
    refine ⟨hT_nonneg, by simp [y], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Ici 0) :=
      fun _ hs ↦ sub_nonneg.mpr hs.2
    have hsub : HasDerivWithinAt (fun s : ℝ ↦ T - s) (-1) (Icc 0 T) t :=
      ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun s ↦ x (T - s)) (-f (x (T - t))) (Icc 0 T) t := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hx_sol.hasDerivWithinAt (hmaps ht)).scomp t hsub hmaps
    refine (R.hasFDerivAt.comp_hasDerivWithinAt t hcomp).congr_deriv ?_
    rw [map_neg, hR.2 (x (T - t))]
  have hbad := hstab₂ T hT_nonneg y (by simpa only [y, sub_zero] using hy_sol)
    (by simpa only [y, sub_zero] using hRT_close) T ⟨hT_nonneg, le_rfl⟩
  simp only [y, sub_self, hx_sol.apply_zero] at hbad
  exact lt_irrefl ε hbad

/-- **Reversing symmetry obstruction to asymptotic stability**: on a nontrivial proper real
normed space, an equilibrium `p₀` fixed by a reversing symmetry `R` of a locally Lipschitz field
`f` is locally asymptotically stable for neither `f` nor `-f`. -/
theorem not_isLocallyAsymptoticallyStable_of_isReversingSymmetry_fixed
    [ProperSpace E] [Nontrivial E] {f : E → E} {R : E →L[ℝ] E} {p₀ : E}
    (hf_lip : LocallyLipschitzOn univ f) (hR : IsReversingSymmetry f R) (hp₀ : R p₀ = p₀) :
    ¬ IsLocallyAsymptoticallyStable f p₀ ∧ ¬ IsLocallyAsymptoticallyStable (-f) p₀ :=
  ⟨not_isLocallyAsymptoticallyStable_of_isReversingSymmetry_fixed_aux hf_lip hR hp₀,
    not_isLocallyAsymptoticallyStable_of_isReversingSymmetry_fixed_aux
      hf_lip.neg hR.neg hp₀⟩

end ReversingSymmetry

section ReversingTrace

/-- Matrix representation of a continuous linear endomorphism `L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
def prodCLMMatrix (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (L (1, 0)).1 else (L (0, 1)).1)
    else (if j = 0 then (L (1, 0)).2 else (L (0, 1)).2)

theorem prodCLMMatrix_def (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    prodCLMMatrix L = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (L (1, 0)).1 else (L (0, 1)).1)
      else (if j = 0 then (L (1, 0)).2 else (L (0, 1)).2) := rfl

@[simp, grind =]
theorem prodCLMMatrix_apply (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (i j : Fin 2) :
    prodCLMMatrix L i j =
      if i = 0 then (if j = 0 then (L (1, 0)).1 else (L (0, 1)).1)
      else (if j = 0 then (L (1, 0)).2 else (L (0, 1)).2) := rfl

@[simp]
theorem prodMatrixCLM_prodCLMMatrix (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    prodMatrixCLM (prodCLMMatrix L) = L := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hp, map_add, map_smul, map_smul]
  ext <;> simp [mul_comm]

@[simp]
theorem prodCLMMatrix_prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    prodCLMMatrix (prodMatrixCLM M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Injectivity of `ODE.prodMatrixCLM`. -/
theorem prodMatrixCLM_injective : Function.Injective prodMatrixCLM := fun _ _ h ↦ by
  simpa only [prodCLMMatrix_prodMatrixCLM] using congrArg prodCLMMatrix h

/-- Multiplicativity of `ODE.prodMatrixCLM` with respect to matrix multiplication and operator
composition. -/
theorem prodMatrixCLM_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatrixCLM (M * N) = (prodMatrixCLM M).comp (prodMatrixCLM N) := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Negation compatibility of `ODE.prodMatrixCLM`. -/
theorem prodMatrixCLM_neg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatrixCLM (-M) = -prodMatrixCLM M := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  ext <;> simp <;> ring

private lemma continuous_prodCLMMatrix_comp {X : Type*} [TopologicalSpace X]
    {L : X → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hL : Continuous L) :
    Continuous (fun x ↦ prodCLMMatrix (L x)) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_fst.comp (hL.clm_apply continuous_const)
  · exact continuous_fst.comp (hL.clm_apply continuous_const)
  · exact continuous_snd.comp (hL.clm_apply continuous_const)
  · exact continuous_snd.comp (hL.clm_apply continuous_const)

/-- `2 × 2` matrix representing the Fréchet derivative of `f : (ℝ × ℝ) → (ℝ × ℝ)` at `p`. -/
noncomputable def prodFDerivMatrix (f : (ℝ × ℝ) → (ℝ × ℝ)) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  prodCLMMatrix (fderiv ℝ f p)

theorem prodFDerivMatrix_def (f : (ℝ × ℝ) → (ℝ × ℝ)) (p : ℝ × ℝ) :
    prodFDerivMatrix f p = prodCLMMatrix (fderiv ℝ f p) := rfl

/-- For a `C¹` planar field `f`, `ODE.prodMatrixCLM (ODE.prodFDerivMatrix f p)` is the Fréchet
derivative of `f` at every `p : ℝ × ℝ`. -/
theorem hasFDerivAt_prodFDerivMatrix {f : (ℝ × ℝ) → (ℝ × ℝ)} (hf : ContDiff ℝ 1 f)
    (p : ℝ × ℝ) : HasFDerivAt f (prodMatrixCLM (prodFDerivMatrix f p)) p := by
  rw [prodFDerivMatrix_def, prodMatrixCLM_prodCLMMatrix]
  exact (hf.differentiable one_ne_zero p).hasFDerivAt

private lemma trace_eq_zero_of_sq_eq_one_mul_anticomm {n : Type*} [Fintype n] [DecidableEq n]
    {A M : Matrix n n ℝ} (hA : A * A = 1) (hMA : M * A = -(A * M)) : M.trace = 0 := by
  have hconj : A * M * A = -M := by
    calc A * M * A = A * (M * A) := Matrix.mul_assoc A M A
      _ = A * (-(A * M)) := by rw [hMA]
      _ = -((A * A) * M) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -M := by rw [hA, Matrix.one_mul]
  have htr : M.trace = -M.trace := by
    calc M.trace = (M * (A * A)).trace := by rw [hA, Matrix.mul_one]
      _ = ((M * A) * A).trace := by rw [Matrix.mul_assoc]
      _ = (A * (M * A)).trace := Matrix.trace_mul_comm (M * A) A
      _ = (A * M * A).trace := by rw [Matrix.mul_assoc]
      _ = (-M).trace := by rw [hconj]
      _ = -M.trace := Matrix.trace_neg M
  linarith

/-- **Zero-trace obstruction on `Fix R` (planar `prodMatrixCLM` form)**: if `R` is a reversing
symmetry of `f` fixing `p` (`R p = p`) and `HasFDerivAt f (prodMatrixCLM M) p`, then
`M.trace = 0`. -/
theorem trace_eq_zero_of_isReversingSymmetry {f : (ℝ × ℝ) → (ℝ × ℝ)}
    {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ × ℝ}
    (hR : IsReversingSymmetry f R) (hp : R p = p)
    (hf : HasFDerivAt f (prodMatrixCLM M) p) : M.trace = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := prodCLMMatrix R
  have hAR : prodMatrixCLM A = R := prodMatrixCLM_prodCLMMatrix R
  have hA2 : A * A = 1 := prodMatrixCLM_injective <| by
    rw [prodMatrixCLM_mul, hAR, prodMatrixCLM_one]
    exact ContinuousLinearMap.ext fun q ↦ hR.1 q
  have hcomm := fderiv_reversing_comm hR hp
  rw [hf.fderiv] at hcomm
  have hMA : M * A = -(A * M) := prodMatrixCLM_injective <| by
    rw [prodMatrixCLM_mul, prodMatrixCLM_neg, prodMatrixCLM_mul, hAR]
    exact hcomm
  exact trace_eq_zero_of_sq_eq_one_mul_anticomm hA2 hMA

/-- **Zero-trace obstruction on `Fix R` (`ι → ℝ` matrix form)**: if `R` is a reversing symmetry
of `f : (ι → ℝ) → (ι → ℝ)` fixing `p` (`R p = p`) and
`HasFDerivAt f M.mulVecLin.toContinuousLinearMap p`, then `M.trace = 0`. -/
theorem trace_eq_zero_of_isReversingSymmetry_pi {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {R : (ι → ℝ) →L[ℝ] (ι → ℝ)} {M : Matrix ι ι ℝ} {p : ι → ℝ}
    (hR : IsReversingSymmetry f R) (hp : R p = p)
    (hf : HasFDerivAt f M.mulVecLin.toContinuousLinearMap p) : M.trace = 0 := by
  classical
  let A : Matrix ι ι ℝ := Matrix.of fun i j ↦ R (Pi.single j 1) i
  have hbasis : ∀ v : ι → ℝ, v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := fun v ↦ by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hAR : ∀ v : ι → ℝ, A *ᵥ v = R v := fun v ↦ by
    ext i
    calc (A *ᵥ v) i = ∑ j : ι, v j * R (Pi.single j 1) i := by
          simp [Matrix.mulVec, dotProduct, A, mul_comm]
      _ = (∑ j : ι, v j • R (Pi.single j 1)) i := by simp [Finset.sum_apply, smul_eq_mul]
      _ = R (∑ j : ι, v j • Pi.single j 1) i := by
          rw [map_sum]; simp [Finset.sum_apply, map_smul]
      _ = R v i := by rw [← hbasis v]
  have hA2 : A * A = 1 := by
    ext i j
    have hmul : ((A * A) *ᵥ Pi.single j (1 : ℝ)) i = ((1 : Matrix ι ι ℝ) *ᵥ Pi.single j 1) i := by
      rw [← Matrix.mulVec_mulVec, hAR, hAR, hR.1, Matrix.one_mulVec]
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hmul
  have hcomm := fderiv_reversing_comm hR hp
  rw [hf.fderiv] at hcomm
  have hMA : M * A = -(A * M) := by
    ext i j
    have hv := congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ L (Pi.single j (1 : ℝ))) hcomm
    have hmul : ((M * A) *ᵥ Pi.single j (1 : ℝ)) i = ((-(A * M)) *ᵥ Pi.single j 1) i := by
      rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hAR]
      simpa only [ContinuousLinearMap.comp_apply, neg_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hAR] using congrFun hv i
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hmul
  exact trace_eq_zero_of_sq_eq_one_mul_anticomm hA2 hMA

end ReversingTrace

/-! ### 4. Planar Reversing-Symmetric Periodic Orbits, Monodromy, and IFT Family -/

section ReversingPeriodicAndIFT

private lemma locallyLipschitzOn_univ_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} (hf : ContDiff ℝ 1 f) : LocallyLipschitzOn univ f := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := hf.contDiffAt.exists_lipschitzOnWith; ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- **Time-reversal symmetry of periodic orbits crossing `Fix R`**: if a locally Lipschitz field
`f` admits a reversing symmetry `R` and a `T`-periodic orbit `γ` starting in `Fix R`
(`R (γ 0) = γ 0`), then `γ (-t) = R (γ t)` for all `t : ℝ` and `γ (T / 2) ∈ Fix R`. -/
theorem periodic_reversing_symm_of_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {R : E →L[ℝ] E} {T : ℝ} {γ : ℝ → E}
    (hf_lip : LocallyLipschitzOn univ f) (hR : IsReversingSymmetry f R)
    (hγ : IsPeriodicOrbit f T γ) (hfix : R (γ 0) = γ 0) :
    (∀ t, γ (-t) = R (γ t)) ∧ R (γ (T / 2)) = γ (T / 2) := by
  let η : ℝ → E := fun t ↦ R (γ (-t))
  have hη_sol : IsGlobalForwardODESol f univ (γ 0) η := by
    refine ⟨by simpa only [η, neg_zero] using hfix, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    exact (hasDerivAt_reversing_rev hR (hγ.hasDerivAt (-t))).hasDerivWithinAt
  have heq_pos : ∀ t ≥ 0, η t = γ t := fun t ht ↦
    eqOn_Ici_of_locallyLipschitzOn hf_lip hη_sol hγ.isGlobalForwardODESol ht
  have hsymm : ∀ t, γ (-t) = R (γ t) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · have h := heq_pos t ht
      dsimp only [η] at h
      simpa only [hR.1 (γ (-t))] using congrArg R h
    · have h := heq_pos (-t) (neg_nonneg.mpr ht)
      dsimp only [η] at h
      rw [neg_neg] at h
      exact h.symm
  refine ⟨hsymm, ?_⟩
  have hper := hγ.periodic (-(T / 2))
  rw [show -(T / 2) + T = T / 2 by ring] at hper
  rw [← hsymm (T / 2), hper]

private lemma prodFinTwoCLE_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then (prodMatrixCLM M p).1 else (prodMatrixCLM M p).2
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then p.1 else p.2
    v = M *ᵥ w := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, prodMatrixCLM_apply]

private lemma periodic_fderiv_continuous {f : (ℝ × ℝ) → (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hγ : IsPeriodicOrbit f T γ) {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t, HasFDerivAt f (prodMatrixCLM (A t)) (γ t)) :
    Continuous A ∧ Function.Periodic A T := by
  have hA_eq : A = fun t ↦ prodCLMMatrix (fderiv ℝ f (γ t)) := funext fun t ↦ by
    rw [(hA t).fderiv, prodCLMMatrix_prodMatrixCLM]
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [hA_eq]
    exact continuous_prodCLMMatrix_comp ((hf.continuous_fderiv one_ne_zero).comp hγ.continuous)
  · rw [hA_eq]; simp only [hγ.periodic t]

/-- **Vanishing trace integral along symmetric planar periodic orbits**: for a `C¹` planar system
with reversing symmetry `R` and a `T`-periodic orbit crossing `Fix R` at `t = 0`, the trace of the
linearization along `γ` integrates to `0` over `[0, T]`. -/
theorem integral_trace_eq_zero_of_isReversingSymmetry {f : (ℝ × ℝ) → (ℝ × ℝ)}
    {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hR : IsReversingSymmetry f R) (hγ : IsPeriodicOrbit f T γ)
    (hfix : R (γ 0) = γ 0) {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t, HasFDerivAt f (prodMatrixCLM (A t)) (γ t)) :
    ∫ t in (0 : ℝ)..T, (A t).trace = 0 := by
  have hsymm := (periodic_reversing_symm_of_fixed (locallyLipschitzOn_univ_of_contDiff hf) hR hγ
    hfix).1
  obtain ⟨_, hA_per⟩ := periodic_fderiv_continuous hf hγ hA
  let B : Matrix (Fin 2) (Fin 2) ℝ := prodCLMMatrix R
  have hBR : prodMatrixCLM B = R := prodMatrixCLM_prodCLMMatrix R
  have hB2 : B * B = 1 := prodMatrixCLM_injective <| by
    rw [prodMatrixCLM_mul, hBR, prodMatrixCLM_one]
    exact ContinuousLinearMap.ext hR.1
  have htr_odd : ∀ t : ℝ, (A (-t)).trace = -(A t).trace := fun t ↦ by
    have hdiff_R : HasFDerivAt (fun x ↦ f (R x)) (prodMatrixCLM (A (-t)) ∘L R) (γ t) := by
      have hfd := hA (-t)
      rw [hsymm t] at hfd
      exact hfd.comp (γ t) R.hasFDerivAt
    have hdiff_neg : HasFDerivAt (fun x ↦ -R (f x)) (-(R ∘L prodMatrixCLM (A t))) (γ t) :=
      (R.hasFDerivAt.comp (γ t) (hA t)).neg
    have hfun : (fun x ↦ f (R x)) = (fun x ↦ -R (f x)) := funext hR.2
    rw [hfun] at hdiff_R
    have hcomm := hdiff_R.unique hdiff_neg
    have hmat : A (-t) * B = -(B * A t) := prodMatrixCLM_injective <| by
      rw [prodMatrixCLM_mul, prodMatrixCLM_neg, prodMatrixCLM_mul, hBR]
      exact hcomm
    have hconj : A (-t) = -(B * A t * B) := by
      calc A (-t) = A (-t) * (B * B) := by rw [hB2, Matrix.mul_one]
        _ = (A (-t) * B) * B := by rw [Matrix.mul_assoc]
        _ = -(B * A t) * B := by rw [hmat]
        _ = -(B * A t * B) := Matrix.neg_mul _ _
    rw [hconj, Matrix.trace_neg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB2, Matrix.one_mul]
  have hint_neg : ∫ t in (0 : ℝ)..T, (A (-t)).trace = ∫ t in (-T)..(0 : ℝ), (A t).trace := by
    simpa only [neg_zero] using intervalIntegral.integral_comp_neg (fun t ↦ (A t).trace) (a := 0)
      (b := T)
  have hint_shift : ∫ t in (-T)..(0 : ℝ), (A t).trace = ∫ t in (0 : ℝ)..T, (A t).trace := by
    calc ∫ t in (-T)..(0 : ℝ), (A t).trace
        = ∫ t in (-T)..(0 : ℝ), (A (t + T)).trace :=
            intervalIntegral.integral_congr fun t _ ↦ by rw [hA_per t]
      _ = ∫ t in (0 : ℝ)..T, (A t).trace := by
            simpa only [neg_add_cancel, zero_add] using
              intervalIntegral.integral_comp_add_right (fun t ↦ (A t).trace) T (a := -T) (b := 0)
  have hneg_eq : ∫ t in (0 : ℝ)..T, (A t).trace = -∫ t in (0 : ℝ)..T, (A t).trace := by
    calc ∫ t in (0 : ℝ)..T, (A t).trace = ∫ t in (-T)..(0 : ℝ), (A t).trace := hint_shift.symm
      _ = ∫ t in (0 : ℝ)..T, (A (-t)).trace := hint_neg.symm
      _ = ∫ t in (0 : ℝ)..T, -(A t).trace := intervalIntegral.integral_congr (fun t _ ↦ htr_odd t)
      _ = -∫ t in (0 : ℝ)..T, (A t).trace := intervalIntegral.integral_neg
  linarith

/-- **Unimodular monodromy**: under the hypotheses of
`ODE.integral_trace_eq_zero_of_isReversingSymmetry`, the monodromy matrix
`TauCeti.monodromyOp A T 0` has determinant `1`. -/
theorem det_monodromyOp_eq_one_of_isReversingSymmetry {f : (ℝ × ℝ) → (ℝ × ℝ)}
    {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hR : IsReversingSymmetry f R) (hγ : IsPeriodicOrbit f T γ)
    (hfix : R (γ 0) = γ 0) {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t, HasFDerivAt f (prodMatrixCLM (A t)) (γ t)) :
    (TauCeti.monodromyOp A T 0).det = 1 := by
  obtain ⟨hA_cont, hA_per⟩ := periodic_fderiv_continuous hf hγ hA
  rw [TauCeti.det_monodromyOp_eq_exp_integral_trace hA_cont hA_per 0,
    integral_trace_eq_zero_of_isReversingSymmetry hf hR hγ hfix hA, Real.exp_zero]

private lemma exists_periodic_vel_sol {f : (ℝ × ℝ) → (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsPeriodicOrbit f T γ) (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ t, HasFDerivAt f (prodMatrixCLM (A t)) (γ t)) :
    let w : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then (f (γ t)).1 else (f (γ t)).2
    w ≠ 0 ∧ (∀ t, HasDerivAt w (A t *ᵥ w t) t) ∧ Function.Periodic w T := by
  let toFinTwo : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
    if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  let w : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then (f (γ t)).1 else (f (γ t)).2
  have hw_eq : w = fun t ↦ toFinTwo (f (γ t)) := by
    ext t i; fin_cases i <;> simp [w, toFinTwo]
  have hw_ne : w ≠ 0 := by
    intro h0
    have hf0 : ∀ t, f (γ t) = 0 := fun t ↦ by
      have ht := congrFun h0 t
      ext <;> [simpa [w] using congrFun ht 0; simpa [w] using congrFun ht 1]
    have hconst : ∀ t, γ t = γ 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hγ.hasDerivAt s).differentiableAt)
        (fun s ↦ by rw [(hγ.hasDerivAt s).deriv, hf0 s]) t 0
    obtain ⟨t₁, t₂, hne⟩ := hnc
    exact hne ((hconst t₁).trans (hconst t₂).symm)
  have hw_deriv : ∀ t, HasDerivAt w (A t *ᵥ w t) t := fun t ↦ by
    have hfg : HasDerivAt (fun s ↦ f (γ s)) (prodMatrixCLM (A t) (f (γ t))) t :=
      (hA t).comp_hasDerivAt t (hγ.hasDerivAt t)
    have hd : HasDerivAt (fun s ↦ toFinTwo (f (γ s)))
        (toFinTwo (prodMatrixCLM (A t) (f (γ t)))) t :=
      toFinTwo.hasFDerivAt.comp_hasDerivAt t hfg
    rw [← hw_eq] at hd
    refine hd.congr_deriv ?_
    ext i; fin_cases i <;>
      simp [toFinTwo, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, prodMatrixCLM_apply]
  refine ⟨hw_ne, hw_deriv, fun t ↦ ?_⟩
  ext i; fin_cases i <;> simp [hγ.periodic t]

/-- **Unit Floquet multiplier along nonconstant periodic orbits**: for any nonconstant `T`-periodic
orbit `γ` of a `C¹` planar system, `1` is an eigenvalue of `TauCeti.monodromyOp A T 0`. -/
theorem exists_ne_zero_monodromyOp_mulVec_of_isReversingSymmetry {f : (ℝ × ℝ) → (ℝ × ℝ)}
    {T : ℝ} {γ : ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) (hγ : IsPeriodicOrbit f T γ)
    (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂) {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ t, HasFDerivAt f (prodMatrixCLM (A t)) (γ t)) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ TauCeti.monodromyOp A T 0 *ᵥ v = v := by
  obtain ⟨hA_cont, hA_per⟩ := periodic_fderiv_continuous hf hγ hA
  obtain ⟨hw_ne, hw_deriv, hw_per⟩ := exists_periodic_vel_sol hγ hnc hA
  simpa only [TauCeti.monodromyOp_zero_right, one_smul] using
    (TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA_cont hA_per 1).mp
      ⟨_, hw_ne, hw_deriv, fun t ↦ by simpa only [one_smul] using hw_per t⟩

/-- **Monodromy trace `2`**: along a nonconstant `T`-periodic orbit crossing `Fix R` of a `C¹`
reversing-symmetric planar system, `(TauCeti.monodromyOp A T 0).trace = 2`. -/
theorem trace_monodromyOp_eq_two_of_isReversingSymmetry {f : (ℝ × ℝ) → (ℝ × ℝ)}
    {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hR : IsReversingSymmetry f R) (hγ : IsPeriodicOrbit f T γ)
    (hfix : R (γ 0) = γ 0) (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ t, HasFDerivAt f (prodMatrixCLM (A t)) (γ t)) :
    (TauCeti.monodromyOp A T 0).trace = 2 := by
  obtain ⟨hA_cont, hA_per⟩ := periodic_fderiv_continuous hf hγ hA
  obtain ⟨hw_ne, hw_deriv, hw_per⟩ := exists_periodic_vel_sol hγ hnc hA
  have htr := integral_trace_eq_zero_of_isReversingSymmetry hf hR hγ hfix hA
  rw [TauCeti.monodromyOp_zero_right, ← TauCeti.hillDiscriminant_def]
  exact (TauCeti.hillDiscriminant_eq_two_iff hA_cont hA_per htr).mpr ⟨_, hw_ne, hw_deriv, hw_per⟩

private lemma prod_three_vectors_rel (v₁ v₂ v₃ : ℝ × ℝ) :
    (v₂.1 * v₃.2 - v₃.1 * v₂.2) • v₁ + (v₃.1 * v₁.2 - v₁.1 * v₃.2) • v₂ +
      (v₁.1 * v₂.2 - v₂.1 * v₁.2) • v₃ = 0 := by
  ext <;> simp <;> ring

private lemma one_dim_eigenspace_of_involution {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {ePos eNeg w : ℝ × ℝ} (hePos_ne : ePos ≠ 0) (hePos : R ePos = ePos)
    (heNeg_ne : eNeg ≠ 0) (heNeg : R eNeg = -eNeg) (hw : R w = w) :
    ∃ s : ℝ, w = s • ePos := by
  have hrel := prod_three_vectors_rel ePos w eNeg
  set c₁ : ℝ := w.1 * eNeg.2 - eNeg.1 * w.2
  set c₂ : ℝ := eNeg.1 * ePos.2 - ePos.1 * eNeg.2
  set c₃ : ℝ := ePos.1 * w.2 - w.1 * ePos.2
  have hRrel : c₁ • ePos + c₂ • w - c₃ • eNeg = 0 := by
    have h := congrArg R hrel
    simpa only [map_add, map_smul, map_zero, hePos, hw, heNeg, smul_neg, ← sub_eq_add_neg] using h
  have hc3_vec : (2 * c₃) • eNeg = 0 := by
    have hsub := congrArg₂ (· - ·) hrel hRrel
    rw [sub_zero] at hsub
    convert hsub using 1
    ext <;> simp <;> ring
  have hc3 : c₃ = 0 := by
    rcases smul_eq_zero.mp hc3_vec with h | h
    · linarith
    · exact absurd h heNeg_ne
  have hdet : ePos.1 * w.2 = w.1 * ePos.2 := sub_eq_zero.mp hc3
  by_cases h1 : ePos.1 = 0
  · have h2 : ePos.2 ≠ 0 := fun h2 ↦ hePos_ne (Prod.ext h1 h2)
    refine ⟨w.2 / ePos.2, Prod.ext ?_ ?_⟩
    · rw [h1, zero_mul] at hdet
      simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
      exact (mul_eq_zero.mp hdet.symm).resolve_right h2
    · simp [div_mul_cancel₀ _ h2]
  · refine ⟨w.1 / ePos.1, Prod.ext ?_ ?_⟩
    · simp [div_mul_cancel₀ _ h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← hdet, mul_div_cancel_left₀ _ h1]

private lemma involution_splitting {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hinv : ∀ p, R (R p) = p) (hne_id : R ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hne_neg : R ≠ -ContinuousLinearMap.id ℝ (ℝ × ℝ)) :
    ∃ (ePos eNeg : ℝ × ℝ) (piNeg : (ℝ × ℝ) →L[ℝ] ℝ),
      ePos ≠ 0 ∧ R ePos = ePos ∧ eNeg ≠ 0 ∧ R eNeg = -eNeg ∧
      (∀ p, R p = p → ∃ s : ℝ, p = s • ePos) ∧
      (∀ p, piNeg p = 0 ↔ R p = p) ∧
      (∀ w, w ≠ 0 → R w = -w → piNeg w ≠ 0) := by
  let PPos : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (ℝ × ℝ) + R)
  let PNeg : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (ℝ × ℝ) - R)
  have hPPos_ne : PPos ≠ 0 := fun h0 ↦ hne_neg <| ContinuousLinearMap.ext fun p ↦ by
    have h := congrArg ((2 : ℝ) • ·) (DFunLike.congr_fun h0 p)
    simp only [PPos, smul_apply, add_apply, ContinuousLinearMap.id_apply, zero_apply,
      smul_zero] at h
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  have hPNeg_ne : PNeg ≠ 0 := fun h0 ↦ hne_id <| ContinuousLinearMap.ext fun p ↦ by
    have h := congrArg ((2 : ℝ) • ·) (DFunLike.congr_fun h0 p)
    simp only [PNeg, smul_apply, sub_apply, ContinuousLinearMap.id_apply, zero_apply,
      smul_zero] at h
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h
    exact (sub_eq_zero.mp h).symm
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, PPos u₁ ≠ 0 := by
    by_contra h; push Not at h; exact hPPos_ne (ContinuousLinearMap.ext h)
  obtain ⟨u₂, hu₂⟩ : ∃ u₂, PNeg u₂ ≠ 0 := by
    by_contra h; push Not at h; exact hPNeg_ne (ContinuousLinearMap.ext h)
  let ePos := PPos u₁
  let eNeg := PNeg u₂
  have hePos : R ePos = ePos := by
    simp only [ePos, PPos, smul_apply, add_apply, ContinuousLinearMap.id_apply, map_smul, map_add,
      hinv, add_comm]
  have heNeg : R eNeg = -eNeg := by
    simp only [eNeg, PNeg, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
      hinv, ← smul_neg, neg_sub]
  have hPNeg_anti : ∀ p, R (PNeg p) = -PNeg p := fun p ↦ by
    simp only [PNeg, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub,
      hinv, ← smul_neg, neg_sub]
  have hPNeg_span : ∀ p, ∃ c : ℝ, PNeg p = c • eNeg := fun p ↦
    one_dim_eigenspace_of_involution (R := -R)
      hu₂ (by change -R eNeg = eNeg; rw [heNeg, neg_neg])
      hu₁ (by change -R ePos = -ePos; rw [hePos])
      (by change -R (PNeg p) = PNeg p; rw [hPNeg_anti p, neg_neg])
  have hnorm_pos : 0 < eNeg.1 ^ 2 + eNeg.2 ^ 2 := by
    by_contra hle; push Not at hle
    have h1 : eNeg.1 = 0 := by nlinarith [sq_nonneg eNeg.1, sq_nonneg eNeg.2]
    have h2 : eNeg.2 = 0 := by nlinarith [sq_nonneg eNeg.1, sq_nonneg eNeg.2]
    exact hu₂ (Prod.ext h1 h2)
  let ℓ : (ℝ × ℝ) →L[ℝ] ℝ :=
    (eNeg.1 ^ 2 + eNeg.2 ^ 2)⁻¹ •
      (eNeg.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + eNeg.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hℓ_eNeg : ℓ eNeg = 1 := by
    simp only [ℓ, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [show eNeg.1 * eNeg.1 + eNeg.2 * eNeg.2 = eNeg.1 ^ 2 + eNeg.2 ^ 2 by ring]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  let piNeg : (ℝ × ℝ) →L[ℝ] ℝ := ℓ.comp PNeg
  have hpi_zero : ∀ p, piNeg p = 0 ↔ R p = p := fun p ↦ by
    obtain ⟨c, hc⟩ := hPNeg_span p
    have hpic : piNeg p = c := by simp [piNeg, hc, hℓ_eNeg]
    rw [hpic]
    constructor
    · intro hc0
      have h0 : PNeg p = 0 := by rw [hc, hc0, zero_smul]
      have h := congrArg ((2 : ℝ) • ·) h0
      simp only [PNeg, smul_apply, sub_apply, ContinuousLinearMap.id_apply, smul_zero] at h
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h
      exact (sub_eq_zero.mp h).symm
    · intro hp
      have hP0 : PNeg p = 0 := by simp [PNeg, hp]
      rw [hP0] at hc
      exact (smul_eq_zero.mp hc.symm).resolve_right hu₂
  refine ⟨ePos, eNeg, piNeg, hu₁, hePos, hu₂, heNeg,
    fun p hp ↦ one_dim_eigenspace_of_involution hu₁ hePos hu₂ heNeg hp, hpi_zero,
    fun w hw_ne hw ↦ fun h0 ↦ hw_ne ?_⟩
  have hfix := (hpi_zero w).mp h0
  have h2w : (2 : ℝ) • w = 0 := by
    have hsum : w + w = 0 := by
      conv_lhs => rhs; rw [← hfix, hw]
      exact add_neg_cancel w
    simpa [two_smul] using hsum
  exact (smul_eq_zero.mp h2w).resolve_left (by norm_num)

private lemma exists_isPeriodicOrbit_of_eq_endpoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {P : ℝ} (hP : 0 < P) {x : ℝ → E}
    (hx_eq : x P = x 0) (hx_sol : ∀ t ∈ Icc 0 P, HasDerivAt x (f (x t)) t) :
    ∃ γ : ℝ → E, IsPeriodicOrbit f P γ ∧ EqOn γ x (Icc 0 P) := by
  let γ : ℝ → E := fun t ↦ x (t - (⌊t / P⌋ : ℝ) * P)
  have hfl_Ico : ∀ (k : ℤ) {s : ℝ}, s ∈ Ico ((k : ℝ) * P) (((k : ℝ) + 1) * P) → ⌊s / P⌋ = k :=
    fun k s hs ↦ Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hP).mpr hs.1, (div_lt_iff₀ hP).mpr hs.2⟩
  have hγ_per : Function.Periodic γ P := fun t ↦ by
    dsimp only [γ]
    rw [show (t + P) / P = t / P + 1 by field_simp [hP.ne'], Int.floor_add_one]
    push_cast; congr 1; ring
  have hγ_eq : EqOn γ x (Icc 0 P) := fun t ht ↦ by
    rcases ht.2.eq_or_lt with heq | hlt
    · have hfl : ⌊P / P⌋ = 1 := by rw [div_self hP.ne', Int.floor_one]
      simp only [γ, heq, hfl, Int.cast_one, one_mul, sub_self, hx_eq]
    · have hfl : ⌊t / P⌋ = 0 := hfl_Ico 0 ⟨by simpa using ht.1, by simpa using hlt⟩
      simp only [γ, hfl, Int.cast_zero, zero_mul, sub_zero]
  refine ⟨γ, ⟨hP, hγ_per, fun t ↦ ?_⟩, hγ_eq⟩
  set k : ℤ := ⌊t / P⌋
  have hfl : (k : ℝ) ≤ t / P := Int.floor_le _
  have hlt : t / P < (k : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hP] at hfl; rw [div_lt_iff₀ hP] at hlt
  have hmem_right : t - (k : ℝ) * P ∈ Icc 0 P := ⟨by linarith, by linarith⟩
  have hev_right : γ =ᶠ[𝓝[Ici t] t] fun s ↦ x (s - (k : ℝ) * P) := by
    filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds hlt)] with s ⟨hs1, hs2⟩
    dsimp only [γ]
    rw [hfl_Ico k ⟨hfl.trans hs1, hs2⟩]
  have hd_right : HasDerivWithinAt γ (f (γ t)) (Ici t) t := by
    have hshift : HasDerivAt (fun s ↦ x (s - (k : ℝ) * P)) (f (x (t - (k : ℝ) * P))) t := by
      simpa only [Function.comp_def, one_smul] using
        (hx_sol _ hmem_right).scomp t ((hasDerivAt_id' t).sub_const ((k : ℝ) * P))
    have hγt : γ t = x (t - (k : ℝ) * P) := by simp [γ, k]
    rw [hγt]
    exact hshift.hasDerivWithinAt.congr_of_eventuallyEq hev_right hγt
  rcases hfl.eq_or_lt with hteq | hklt
  · have hlt' : ((k - 1 : ℤ) : ℝ) * P < t := by push_cast; linarith
    have harg : t - ((k - 1 : ℤ) : ℝ) * P = P := by push_cast; linarith
    have hev_left : γ =ᶠ[𝓝[Iic t] t] fun s ↦ x (s - ((k - 1 : ℤ) : ℝ) * P) := by
      filter_upwards [inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hlt')] with s ⟨hs1, hs2⟩
      rcases hs1.eq_or_lt with heq | hslt
      · have hdiv : t / P = k := by rw [← hteq, mul_div_cancel_right₀ _ hP.ne']
        dsimp only [γ]
        rw [heq, hdiv, Int.floor_intCast]
        conv_lhs => rw [← hteq, sub_self]
        rw [harg, hx_eq]
      · dsimp only [γ]
        rw [hfl_Ico (k - 1) ⟨hs2.le, by push_cast; linarith⟩]
    have hd_left : HasDerivWithinAt γ (f (γ t)) (Iic t) t := by
      have hx_P : HasDerivAt x (f (x (t - ((k - 1 : ℤ) : ℝ) * P)))
          (t - ((k - 1 : ℤ) : ℝ) * P) := by
        rw [harg]; exact hx_sol P ⟨hP.le, le_rfl⟩
      have hshift : HasDerivAt (fun s ↦ x (s - ((k - 1 : ℤ) : ℝ) * P))
          (f (x (t - ((k - 1 : ℤ) : ℝ) * P))) t := by
        simpa only [Function.comp_def, one_smul] using
          hx_P.scomp t ((hasDerivAt_id' t).sub_const (((k - 1 : ℤ) : ℝ) * P))
      have hγt : γ t = x (t - ((k - 1 : ℤ) : ℝ) * P) := by
        dsimp only [γ]
        have hdiv : t / P = k := by rw [← hteq, mul_div_cancel_right₀ _ hP.ne']
        rw [hdiv, Int.floor_intCast]
        conv_lhs => rw [← hteq, sub_self]
        rw [harg, hx_eq]
      rw [hγt]
      exact hshift.hasDerivWithinAt.congr_of_eventuallyEq hev_left hγt
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hd_left.union hd_right
  · have hev : γ =ᶠ[𝓝 t] fun s ↦ x (s - (k : ℝ) * P) := by
      filter_upwards [Ioo_mem_nhds hklt hlt] with s hs
      dsimp only [γ]; rw [hfl_Ico k ⟨hs.1.le, hs.2⟩]
    have hshift : HasDerivAt (fun s ↦ x (s - (k : ℝ) * P)) (f (x (t - (k : ℝ) * P))) t := by
      simpa only [Function.comp_def, one_smul] using
        (hx_sol _ hmem_right).scomp t ((hasDerivAt_id' t).sub_const ((k : ℝ) * P))
    have hγt : γ t = x (t - (k : ℝ) * P) := by simp [γ, k]
    rw [hγt]
    exact hshift.congr_of_eventuallyEq hev

private lemma nonconst_periodic_field_ne_zero {f : (ℝ × ℝ) → (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf : LocallyLipschitzOn univ f) (hγ : IsPeriodicOrbit f T γ) (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂)
    (t₀ : ℝ) : f (γ t₀) ≠ 0 := by
  intro hf0
  have hshift : IsGlobalForwardODESol f univ (γ t₀) (fun t ↦ γ (t + t₀)) :=
    ⟨by simp, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      simpa only [Function.comp_def, one_smul] using
        ((hγ.hasDerivAt (t + t₀)).scomp t ((hasDerivAt_id' t).add_const t₀)).hasDerivWithinAt⟩
  have heq : EqOn (fun t ↦ γ (t + t₀)) (fun _ ↦ γ t₀) (Ici 0) :=
    eqOn_Ici_of_locallyLipschitzOn hf hshift
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
        simpa [hf0] using hasDerivWithinAt_const s (Ici (0 : ℝ)) (γ t₀)⟩
  have hconst : ∀ t, γ t = γ t₀ := fun t ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt ((t₀ - t) / T)
    have hnn : 0 ≤ t + (k : ℝ) * T - t₀ := by
      have hm := (div_lt_iff₀ hγ.pos).mp hk
      linarith
    have hper := hγ.periodic.nat_mul k t
    have h := heq hnn
    dsimp only at h
    rw [sub_add_cancel, hper] at h
    exact h
  obtain ⟨t₁, t₂, hne⟩ := hnc
  exact hne ((hconst t₁).trans (hconst t₂).symm)

private lemma periodicOrbit_cutoff_localization
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hγ : IsPeriodicOrbit f T γ) :
    ∃ (W : Set (ℝ × ℝ)) (floc : (ℝ × ℝ) → (ℝ × ℝ)) (K_lip : ℝ≥0)
      (hfloc_lip : LipschitzWith K_lip floc),
      IsOpen W ∧ ContDiff ℝ 1 floc ∧ (∀ t, γ t ∈ W) ∧ (∀ p ∈ W, floc p = f p) ∧
        ∀ t, γ t = globalSolution floc hfloc_lip (γ 0) t := by
  have hK₀_cpt : IsCompact (γ '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn hγ.continuous.continuousOn
  obtain ⟨R₀, hR₀⟩ := hK₀_cpt.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R₁ : ℝ := max R₀ 1 + 1
  have hK₀_ball : γ '' Icc 0 T ⊆ ball 0 R₁ := fun p hp ↦
    mem_ball.mpr ((mem_closedBall.mp (hR₀ hp)).trans_lt (by
      dsimp [R₁]; linarith [le_max_left R₀ 1]))
  obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_cpt, _⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) R₁).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (lt_add_one R₁))
  let W : Set (ℝ × ℝ) := interior (ψ ⁻¹' {1})
  have hK₀_W : γ '' Icc 0 T ⊆ W := hK₀_ball.trans (ball_subset_closedBall.trans hψ_one)
  have hγ_W : ∀ t : ℝ, γ t ∈ W := fun t ↦ by
    apply hK₀_W
    let k : ℤ := ⌊t / T⌋
    refine ⟨t - (k : ℝ) * T, ⟨?_, ?_⟩, hγ.periodic.sub_int_mul_eq k⟩
    · have := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hγ.pos.le
      rw [div_mul_cancel₀ _ hγ.pos.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hγ.pos
      rw [div_mul_cancel₀ _ hγ.pos.ne'] at this; linarith
  let floc : (ℝ × ℝ) → (ℝ × ℝ) := fun p ↦ ψ p • f p
  have hfloc_cd : ContDiff ℝ 1 floc := (hψ_cd.of_le (by simp)).smul hf
  have hfloc_cpt : HasCompactSupport floc :=
    HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact
      fun p hp ↦ subset_tsupport ψ fun h0 ↦ hp (by simp [floc, h0])
  obtain ⟨K_lip, hfloc_lip⟩ := hfloc_cd.lipschitzWith_of_hasCompactSupport hfloc_cpt one_ne_zero
  have hfloc_eq : ∀ p ∈ W, floc p = f p := fun p hp ↦ by
    have h1 : ψ p = 1 := interior_subset hp
    simp [floc, h1]
  refine ⟨W, floc, K_lip, hfloc_lip, isOpen_interior, hfloc_cd, hγ_W, hfloc_eq, fun t ↦ ?_⟩
  exact congrFun (eq_globalSolution floc hfloc_lip fun s ↦ by
    rw [hfloc_eq (γ s) (hγ_W s)]; exact hγ.hasDerivAt s) t

private lemma build_symm_periodicOrbit_from_flow
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hf_lip : LocallyLipschitzOn univ f) (hR : IsReversingSymmetry f R)
    {ePos : ℝ × ℝ} (hePos_fix : R ePos = ePos) {s τ : ℝ} (hτ_pos : 0 < τ)
    {x : ℝ → ℝ × ℝ} (hx0 : x 0 = s • ePos) (hx_half : R (x τ) = x τ)
    (hx_sol : ∀ t ∈ Icc 0 (2 * τ), HasDerivAt x (f (x t)) t) (hf_ne : f (s • ePos) ≠ 0) :
    ∃ γs : ℝ → ℝ × ℝ, γs 0 = s • ePos ∧ R (γs τ) = γs τ ∧
      IsPeriodicOrbit f (2 * τ) γs ∧ ∃ t₁ t₂, γs t₁ ≠ γs t₂ := by
  have hx_symm : EqOn (fun t ↦ x (τ + t)) (fun t ↦ R (x (τ - t))) (Icc 0 τ) := by
    refine eqOn_Icc_of_locallyLipschitzOn (x₀ := x τ) hf_lip ?_ ?_
    · refine ⟨hτ_pos.le, by simp, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      have hmem : τ + t ∈ Icc 0 (2 * τ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa only [Function.comp_def, one_smul] using
        ((hx_sol _ hmem).scomp t ((hasDerivAt_id' t).const_add τ)).hasDerivWithinAt
    · refine ⟨hτ_pos.le, by simpa using hx_half, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      have hmem : τ - t ∈ Icc 0 (2 * τ) := ⟨by linarith [ht.2], by linarith [ht.1, hτ_pos]⟩
      have hrev : HasDerivAt (fun u ↦ x (τ - u)) (-f (x (τ - t))) t := by
        simpa only [Function.comp_def, neg_smul, one_smul] using
          (hx_sol _ hmem).scomp t ((hasDerivAt_id' t).const_sub τ)
      exact ((R.hasFDerivAt.comp_hasDerivAt t hrev).congr_deriv (by
        rw [map_neg, hR.2 (x (τ - t))])).hasDerivWithinAt
  have hx_end : x (2 * τ) = x 0 := by
    have h := hx_symm ⟨hτ_pos.le, le_rfl⟩
    dsimp only at h
    rw [two_mul, h, sub_self, hx0, map_smul, hePos_fix]
  obtain ⟨γs, hγs_per, hγs_eq⟩ :=
    exists_isPeriodicOrbit_of_eq_endpoint (by positivity) hx_end hx_sol
  have hγs_0 : γs 0 = s • ePos := by rw [hγs_eq ⟨le_rfl, by positivity⟩, hx0]
  have hγs_half : R (γs τ) = γs τ := by rw [hγs_eq ⟨hτ_pos.le, by linarith⟩]; exact hx_half
  have hγs_nc : ∃ t₁ t₂, γs t₁ ≠ γs t₂ := by
    by_contra hconst; push Not at hconst
    have h0 := (hasDerivAt_const 0 (γs 0)).unique
      ((hγs_per.hasDerivAt 0).congr_of_eventuallyEq (.of_forall fun t ↦ (hconst t 0).symm))
    rw [hγs_0] at h0; exact hf_ne h0.symm
  exact ⟨γs, hγs_0, hγs_half, hγs_per, hγs_nc⟩

/-- **Symmetric periodic orbit family via IFT (fixed vector `ePos`)**: given a nontrivial
linear involution `R` (`R² = id`, `R ≠ ±id`) reversing a `C¹` planar vector field `f`, and a
nonconstant `T`-periodic orbit `γ` with `γ 0 = s₀ • ePos` (`R ePos = ePos`), there exists a local
`C¹` family of nonconstant symmetric periodic orbits `Γ s` starting at `s • ePos` and crossing
`Fix R` at half-period `τ s`, with `τ s₀ = T / 2` and `ContDiffAt ℝ 1 τ s₀`. -/
theorem exists_periodicOrbit_family_of_isReversingSymmetry_of_fixed
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {T s₀ : ℝ}
    {γ : ℝ → ℝ × ℝ} {ePos : ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hR : IsReversingSymmetry f R)
    (hR_id : R ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hR_neg : R ≠ -ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hγ : IsPeriodicOrbit f T γ) (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂)
    (hePos_fix : R ePos = ePos) (hs₀ : γ 0 = s₀ • ePos) :
    ∃ ε > 0, ∃ τ : ℝ → ℝ, ∃ Γ : ℝ → ℝ → ℝ × ℝ,
      τ s₀ = T / 2 ∧ ContDiffAt ℝ 1 τ s₀ ∧
      ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε),
        0 < τ s ∧ Γ s 0 = s • ePos ∧ R (Γ s (τ s)) = Γ s (τ s) ∧
          IsPeriodicOrbit f (2 * τ s) (Γ s) ∧ ∃ t₁ t₂, Γ s t₁ ≠ Γ s t₂ := by
  obtain ⟨_, _, piNeg, _, _, _, _, _, hpi_zero, hpi_neg⟩ :=
    involution_splitting hR.1 hR_id hR_neg
  have hf_lip := locallyLipschitzOn_univ_of_contDiff hf
  have hfix0 : R (γ 0) = γ 0 := by rw [hs₀, map_smul, hePos_fix]
  have hhalf_fix : R (γ (T / 2)) = γ (T / 2) :=
    (periodic_reversing_symm_of_fixed hf_lip hR hγ hfix0).2
  obtain ⟨W, floc, K_lip, hfloc_lip, hW_open, hfloc_cd, hγ_W, hfloc_eq, hγ_sol⟩ :=
    periodicOrbit_cutoff_localization hf hγ
  let Φ : (ℝ × ℝ) → ℝ → ℝ × ℝ := fun p t ↦ globalSolution floc hfloc_lip p t
  have hΦ_cd : ContDiff ℝ (1 : ℕ∞ω) (fun q : (ℝ × ℝ) × ℝ ↦ Φ q.1 q.2) := by
    exact_mod_cast contDiff_globalSolution (n := (0 : ℕ∞)) floc hfloc_lip
      (by exact_mod_cast hfloc_cd)
  let F : ℝ × ℝ → ℝ := fun q ↦ piNeg (Φ (q.1 • ePos) q.2)
  have hF_cd : ContDiff ℝ (1 : ℕ∞ω) F :=
    piNeg.contDiff.comp (hΦ_cd.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd))
  have hF_at : ContDiffAt ℝ (1 : ℕ∞ω) F (s₀, T / 2) := hF_cd.contDiffAt
  have hvel_ne : piNeg (f (γ (T / 2))) ≠ 0 :=
    hpi_neg _ (nonconst_periodic_field_ne_zero hf_lip hγ hnc (T / 2))
      (hR.map_fixed_neg hhalf_fix)
  have hF_deriv_t : HasDerivAt (fun t ↦ F (s₀, t)) (piNeg (f (γ (T / 2)))) (T / 2) := by
    have hΦ_t : HasDerivAt (fun t ↦ Φ (s₀ • ePos) t) (f (γ (T / 2))) (T / 2) := by
      have heq : (fun t ↦ Φ (s₀ • ePos) t) = γ := funext fun t ↦ by
        dsimp only [Φ]; rw [← hs₀, ← hγ_sol t]
      rw [heq]; exact hγ.hasDerivAt (T / 2)
    exact piNeg.hasFDerivAt.comp_hasDerivAt (T / 2) hΦ_t
  have hder_inr : fderiv ℝ F (s₀, T / 2) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (piNeg (f (γ (T / 2)))) := by
    have hcomp := ((hF_at.differentiableAt one_ne_zero).hasFDerivAt.comp (T / 2)
      (hasFDerivAt_prodMk_right s₀ (T / 2))).hasDerivAt
    have heq := hcomp.unique hF_deriv_t
    refine ContinuousLinearMap.ext fun r ↦ ?_
    have : (fderiv ℝ F (s₀, T / 2) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) (r • (1 : ℝ)) =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (piNeg (f (γ (T / 2))))) (r • 1) := by
      rw [map_smul, map_smul]; congr 1
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, one_mul] using heq
    simpa only [smul_eq_mul, mul_one] using this
  have hinv : (fderiv ℝ F (s₀, T / 2) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hder_inr]
    let c := piNeg (f (γ (T / 2)))
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c⁻¹)
      (ContinuousLinearMap.ext fun r ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, ContinuousLinearMap.id_apply, smul_eq_mul]
        dsimp [c]; field_simp [hvel_ne])
      (ContinuousLinearMap.ext fun r ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, ContinuousLinearMap.id_apply, smul_eq_mul]
        dsimp [c]; field_simp [hvel_ne]), ?_⟩
    ext; simp [c]
  let τ : ℝ → ℝ := hF_at.implicitFunction one_ne_zero hinv
  have hτ_self : τ s₀ = T / 2 := hF_at.implicitFunction_apply_self one_ne_zero hinv
  have hτ_cd : ContDiffAt ℝ 1 τ s₀ := hF_at.contDiffAt_implicitFunction one_ne_zero hinv
  have hF_base : F (s₀, T / 2) = 0 := by
    dsimp only [F, Φ]; rw [← hs₀, ← hγ_sol (T / 2)]; exact (hpi_zero _).mpr hhalf_fix
  have hτ_ev : ∀ᶠ s in 𝓝 s₀, F (s, τ s) = 0 := by
    simpa only [hF_base] using hF_at.eventually_apply_implicitFunction one_ne_zero hinv
  have hτ_pos_ev : ∀ᶠ s in 𝓝 s₀, 0 < τ s ∧ τ s < 3 * T / 4 :=
    hτ_cd.continuousAt.eventually (Ioo_mem_nhds (hτ_self ▸ by linarith [hγ.pos] : 0 < τ s₀)
      (hτ_self ▸ by linarith [hγ.pos] : τ s₀ < 3 * T / 4))
  have hΦ_cont : Continuous (fun q : ℝ × ℝ ↦ Φ (q.1 • ePos) q.2) :=
    hΦ_cd.continuous.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)
  have htube : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (0 : ℝ) (2 * T), Φ (s • ePos) t ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    have hmem : Φ (s₀ • ePos) t ∈ W := by
      dsimp only [Φ]; rw [← hs₀, ← hγ_sol t]; exact hγ_W t
    exact (hΦ_cont.tendsto (s₀, t)).eventually (hW_open.mem_nhds hmem)
  have hf_ne_ev : ∀ᶠ s in 𝓝 s₀, f (s • ePos) ≠ 0 := by
    have hne0 : f (s₀ • ePos) ≠ 0 := by
      rw [← hs₀]; exact nonconst_periodic_field_ne_zero hf_lip hγ hnc 0
    exact (hf.continuous.comp (continuous_id.smul continuous_const)).continuousAt.eventually_ne hne0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hτ_ev.and (hτ_pos_ev.and (htube.and hf_ne_ev)))
  have hΓ_build : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε),
      ∃ γs : ℝ → ℝ × ℝ, γs 0 = s • ePos ∧ R (γs (τ s)) = γs (τ s) ∧
        IsPeriodicOrbit f (2 * τ s) γs ∧ ∃ t₁ t₂, γs t₁ ≠ γs t₂ := fun s hs ↦ by
    have hs_ball : s ∈ ball s₀ ε := by
      rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hs.1, hs.2]
    obtain ⟨hFs, ⟨hτ_pos, hτ_lt⟩, hW_all, hf_ne⟩ := hball hs_ball
    exact build_symm_periodicOrbit_from_flow hf_lip hR hePos_fix hτ_pos
      (globalSolution_zero floc hfloc_lip (s • ePos)) ((hpi_zero _).mp hFs)
      (fun t ht ↦ by
        rw [← hfloc_eq _ (hW_all t ⟨ht.1, ht.2.trans (by linarith)⟩)]
        exact hasDerivAt_globalSolution floc hfloc_lip (s • ePos) t) hf_ne
  classical
  let Γ : ℝ → ℝ → ℝ × ℝ := fun s ↦
    if h : s ∈ Ioo (s₀ - ε) (s₀ + ε) then (hΓ_build s h).choose else fun _ ↦ s • ePos
  refine ⟨ε, hε, τ, Γ, hτ_self, hτ_cd, fun s hs ↦ ?_⟩
  have hs_ball : s ∈ ball s₀ ε := by
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hs.1, hs.2]
  refine ⟨(hball hs_ball).2.1.1, ?_⟩
  simpa only [Γ, dite_eq_left hs] using (hΓ_build s hs).choose_spec

/-- **Symmetric periodic orbit family via IFT**: given a nontrivial linear involution `R`
(`R² = id`, `R ≠ ±id`) reversing a `C¹` planar vector field `f` and a nonconstant `T`-periodic
orbit `γ` crossing `Fix R` at `t = 0`, there exist `ePos ≠ 0` in `Fix R` (`γ 0 = s₀ • ePos`),
`ε > 0`, and a `C¹` half-period map `τ` with symmetric periodic orbits `Γ s` for `s` near `s₀`. -/
theorem exists_periodicOrbit_family_of_isReversingSymmetry
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hR : IsReversingSymmetry f R)
    (hR_id : R ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hR_neg : R ≠ -ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hγ : IsPeriodicOrbit f T γ) (hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂)
    (hfix : R (γ 0) = γ 0) :
    ∃ ePos : ℝ × ℝ, ∃ s₀ : ℝ, ePos ≠ 0 ∧ R ePos = ePos ∧ γ 0 = s₀ • ePos ∧
      ∃ ε > 0, ∃ τ : ℝ → ℝ, ∃ Γ : ℝ → ℝ → ℝ × ℝ,
        τ s₀ = T / 2 ∧ ContDiffAt ℝ 1 τ s₀ ∧
        ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε),
          0 < τ s ∧ Γ s 0 = s • ePos ∧ R (Γ s (τ s)) = Γ s (τ s) ∧
            IsPeriodicOrbit f (2 * τ s) (Γ s) ∧ ∃ t₁ t₂, Γ s t₁ ≠ Γ s t₂ := by
  obtain ⟨ePos, _, _, hePos_ne, hePos_fix, _, _, hspan, _, _⟩ :=
    involution_splitting hR.1 hR_id hR_neg
  obtain ⟨s₀, hs₀⟩ := hspan (γ 0) hfix
  exact ⟨ePos, s₀, hePos_ne, hePos_fix, hs₀,
    exists_periodicOrbit_family_of_isReversingSymmetry_of_fixed
      hf hR hR_id hR_neg hγ hnc hePos_fix hs₀⟩

end ReversingPeriodicAndIFT

/-! ### 5. `[0, 1]` Orbit Segment BVP Equivalence -/

section OrbitSegment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `u : ℝ → E` is a **`[0, 1]` orbit segment** of `v : E → E` from `u₀` to `u₁` with
duration `T : ℝ` if `u 0 = u₀`, `u 1 = u₁`, and `HasDerivWithinAt u (T • v (u t)) (Set.Icc 0 1) t`
for all `t ∈ Set.Icc 0 1`. -/
def IsOrbitSegment (v : E → E) (u₀ u₁ : E) (T : ℝ) (u : ℝ → E) : Prop :=
  u 0 = u₀ ∧ u 1 = u₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (T • v (u t)) (Icc 0 1) t

/-- Defining equality for `ODE.IsOrbitSegment`. -/
theorem isOrbitSegment_def (v : E → E) (u₀ u₁ : E) (T : ℝ) (u : ℝ → E) :
    IsOrbitSegment v u₀ u₁ T u = (u 0 = u₀ ∧ u 1 = u₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (T • v (u t)) (Icc 0 1) t) := rfl

/-- Characterization of `ODE.IsOrbitSegment`. -/
@[simp, grind =]
theorem isOrbitSegment_iff {v : E → E} {u₀ u₁ : E} {T : ℝ} {u : ℝ → E} :
    IsOrbitSegment v u₀ u₁ T u ↔ u 0 = u₀ ∧ u 1 = u₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (T • v (u t)) (Icc 0 1) t := Iff.rfl

private lemma locallyLipschitzOn_smul {v : E → E} {Ω : Set E} (hv : LocallyLipschitzOn Ω v)
    (T : ℝ) : LocallyLipschitzOn Ω (fun z ↦ T • v z) := fun _ hz ↦
  let ⟨K, s, hs, hlip⟩ := hv hz
  ⟨‖T‖₊ * K, s, hs, (lipschitzWith_smul T).comp_lipschitzOnWith hlip⟩

private lemma isOrbitSegment_iff_of_localSol {v : E → E}
    (hv : LocallyLipschitzOn univ v) {u₀ u₁ : E} {T : ℝ} {w u : ℝ → E}
    (hw_sol : IsLocalForwardODESol (fun z ↦ T • v z) univ u₀ 1 w) :
    IsOrbitSegment v u₀ u₁ T u ↔ u₁ = w 1 ∧ EqOn u w (Icc 0 1) := by
  constructor
  · rintro ⟨hu0, hu1, hud⟩
    have heq : EqOn u w (Icc 0 1) :=
      eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_smul hv T)
        ⟨zero_le_one, hu0, fun _ _ ↦ mem_univ _, hud⟩ hw_sol
    exact ⟨by rw [← hu1, heq ⟨zero_le_one, le_rfl⟩], heq⟩
  · rintro ⟨hu₁, heq⟩
    refine ⟨by simpa [hw_sol.apply_zero] using heq ⟨le_rfl, zero_le_one⟩,
      by simpa [hu₁] using heq ⟨zero_le_one, le_rfl⟩, fun t ht ↦ ?_⟩
    rw [heq ht]
    exact (hw_sol.hasDerivWithinAt ht).congr heq (heq ht)

/-- **Global-solution BVP equivalence**: for a globally `K`-Lipschitz field `v` on a Banach space
`E`, `u` is a `[0, 1]` orbit segment from `u₀` to `u₁` with time `T` if and only if
`u₁ = ODE.globalSolution v hv u₀ T` and `u` agrees with `t ↦ ODE.globalSolution v hv u₀ (T * t)`
on `[0, 1]`. -/
theorem isOrbitSegment_iff_globalSolution [CompleteSpace E] {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (u₀ u₁ : E) (T : ℝ) (u : ℝ → E) :
    IsOrbitSegment v u₀ u₁ T u ↔
      u₁ = globalSolution v hv u₀ T ∧
        EqOn u (fun t ↦ globalSolution v hv u₀ (T * t)) (Icc 0 1) := by
  let w : ℝ → E := fun t ↦ globalSolution v hv u₀ (T * t)
  have hw_sol : IsLocalForwardODESol (fun z ↦ T • v z) univ u₀ 1 w :=
    ⟨zero_le_one, by simp [w], fun _ _ ↦ mem_univ _, fun t _ ↦ by
      simpa only [Function.comp_def, mul_one] using
        ((hasDerivAt_globalSolution v hv u₀ (T * t)).scomp t
          ((hasDerivAt_id t).const_mul T)).hasDerivWithinAt⟩
  simpa only [w, mul_one] using
    isOrbitSegment_iff_of_localSol hv.locallyLipschitz.locallyLipschitzOn (u₁ := u₁) hw_sol

/-- **Local-solution `[0, 1]` orbit segment equivalence (`HasDerivWithinAt` on `[0, T]`)**: for
`0 < T` and locally Lipschitz `v` on `Set.univ`, if `γ 0 = u₀` and `γ` solves `γ' = v ∘ γ` within
`[0, T]`, then `IsOrbitSegment v u₀ u₁ T u` if and only if `u₁ = γ T` and
`EqOn u (fun t ↦ γ (T * t)) (Icc 0 1)`. -/
theorem isOrbitSegment_iff_hasDerivWithinAt_on_Icc {v : E → E} (hv : LocallyLipschitzOn univ v)
    {u₀ u₁ : E} {T : ℝ} (hT : 0 < T) {γ : ℝ → E} (hγ0 : γ 0 = u₀)
    (hγ : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (v (γ s)) (Icc 0 T) s) (u : ℝ → E) :
    IsOrbitSegment v u₀ u₁ T u ↔
      u₁ = γ T ∧ EqOn u (fun t ↦ γ (T * t)) (Icc 0 1) := by
  let w : ℝ → E := fun t ↦ γ (T * t)
  have hmaps : MapsTo (fun t : ℝ ↦ T * t) (Icc 0 1) (Icc 0 T) := fun t ht ↦
    ⟨mul_nonneg hT.le ht.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hT.le⟩
  have hw_sol : IsLocalForwardODESol (fun z ↦ T • v z) univ u₀ 1 w :=
    ⟨zero_le_one, by simp [w, hγ0], fun _ _ ↦ mem_univ _, fun t ht ↦ by
      simpa only [Function.comp_def, mul_one] using
        (hγ (T * t) (hmaps ht)).scomp t ((hasDerivAt_id t).const_mul T).hasDerivWithinAt hmaps⟩
  simpa only [w, mul_one] using isOrbitSegment_iff_of_localSol hv (u₁ := u₁) hw_sol

/-- **Local-solution `[0, 1]` orbit segment equivalence (`HasDerivAt` on `[0, T]`)**: for `0 < T`,
locally Lipschitz `v` on `Set.univ`, `γ 0 = u₀`, and `∀ s ∈ Icc 0 T, HasDerivAt γ (v (γ s)) s`,
`IsOrbitSegment v u₀ u₁ T u` if and only if `u₁ = γ T` and
`EqOn u (fun t ↦ γ (T * t)) (Icc 0 1)`. -/
theorem isOrbitSegment_iff_hasDerivAt_on_Icc {v : E → E} (hv : LocallyLipschitzOn univ v)
    {u₀ u₁ : E} {T : ℝ} (hT : 0 < T) {γ : ℝ → E} (hγ0 : γ 0 = u₀)
    (hγ : ∀ s ∈ Icc 0 T, HasDerivAt γ (v (γ s)) s) (u : ℝ → E) :
    IsOrbitSegment v u₀ u₁ T u ↔
      u₁ = γ T ∧ EqOn u (fun t ↦ γ (T * t)) (Icc 0 1) :=
  isOrbitSegment_iff_hasDerivWithinAt_on_Icc hv hT hγ0
    (fun s hs ↦ (hγ s hs).hasDerivWithinAt) u

end OrbitSegment

/-! ### 6. Active and Sharpness Witnesses -/

section Witnesses

/-- Planar harmonic oscillator vector field `f (x, y) = (y, -x)`. -/
def harmonicField (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -p.1)

theorem harmonicField_def (p : ℝ × ℝ) : harmonicField p = (p.2, -p.1) := rfl

@[simp, grind =]
theorem harmonicField_apply (x y : ℝ) : harmonicField (x, y) = (y, -x) := rfl

/-- Planar reflection `(x, y) ↦ (-x, y)` across the `y`-axis. -/
def reflectionFstNeg : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem reflectionFstNeg_def :
    reflectionFstNeg = (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

@[simp, grind =]
theorem reflectionFstNeg_apply (x y : ℝ) : reflectionFstNeg (x, y) = (-x, y) := rfl

/-- Non-reversing damped planar oscillator vector field `f (x, y) = (y, -x - y)`. -/
def dampedOscillatorField (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -p.1 - p.2)

theorem dampedOscillatorField_def (p : ℝ × ℝ) : dampedOscillatorField p = (p.2, -p.1 - p.2) := rfl

@[simp, grind =]
theorem dampedOscillatorField_apply (x y : ℝ) : dampedOscillatorField (x, y) = (y, -x - y) := rfl

/-- **Active reversing-symmetry witness**: the harmonic oscillator `f (x, y) = (y, -x)` with
reflection `R (x, y) = (-x, y)` satisfies:
1. `IsReversingSymmetry harmonicField reflectionFstNeg`;
2. its linearization matrix `M = [[0, 1], [-1, 0]]` has `M.trace = 0`;
3. along the `2π`-periodic orbit `γ t = (sin t, cos t)` crossing `Fix R = {x = 0}` at `t = 0`, the
   monodromy matrix has `det = 1` and `trace = 2`;
4. `t ↦ (s * sin t, s * cos t)` gives a continuous family of `2π`-periodic orbits crossing `Fix R`;
5. `(0, 0)` is locally asymptotically stable for neither `harmonicField` nor `-harmonicField`. -/
theorem harmonicField_reversing_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
    IsReversingSymmetry harmonicField reflectionFstNeg ∧
    M.trace = 0 ∧
    (TauCeti.monodromyOp (fun _ ↦ M) (2 * Real.pi) 0).det = 1 ∧
    (TauCeti.monodromyOp (fun _ ↦ M) (2 * Real.pi) 0).trace = 2 ∧
    (∀ s : ℝ, IsPeriodicOrbit harmonicField (2 * Real.pi)
        (fun t ↦ (s * Real.sin t, s * Real.cos t)) ∧
      reflectionFstNeg (s * Real.sin 0, s * Real.cos 0) = (s * Real.sin 0, s * Real.cos 0)) ∧
    ¬ IsLocallyAsymptoticallyStable harmonicField (0, 0) ∧
    ¬ IsLocallyAsymptoticallyStable (-harmonicField) (0, 0) ∧
    reflectionFstNeg ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
    reflectionFstNeg ≠ -ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
    (∃ ePos : ℝ × ℝ, ∃ s₀ : ℝ, ePos ≠ 0 ∧ reflectionFstNeg ePos = ePos ∧
      (0, 1) = s₀ • ePos ∧
      ∃ ε > 0, ∃ τ : ℝ → ℝ, ∃ Γ : ℝ → ℝ → ℝ × ℝ,
        τ s₀ = Real.pi ∧ ContDiffAt ℝ 1 τ s₀ ∧
        ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε),
          0 < τ s ∧ Γ s 0 = s • ePos ∧ reflectionFstNeg (Γ s (τ s)) = Γ s (τ s) ∧
            IsPeriodicOrbit harmonicField (2 * τ s) (Γ s) ∧ ∃ t₁ t₂, Γ s t₁ ≠ Γ s t₂) := by
  intro M
  let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.sin t, Real.cos t)
  have hR : IsReversingSymmetry harmonicField reflectionFstNeg :=
    ⟨fun ⟨x, y⟩ ↦ by simp, fun ⟨x, y⟩ ↦ by simp⟩
  have hclm : harmonicField = prodMatrixCLM M := by
    ext ⟨x, y⟩ <;> simp [M]
  have hf_cd : ContDiff ℝ 1 harmonicField := by
    rw [hclm]; exact (prodMatrixCLM M).contDiff
  have hf_fderiv : ∀ p, HasFDerivAt harmonicField (prodMatrixCLM M) p := fun p ↦ by
    rw [hclm]; exact (prodMatrixCLM M).hasFDerivAt
  have htr : M.trace = 0 :=
    trace_eq_zero_of_isReversingSymmetry hR (by simp) (hf_fderiv (0, 0))
  have hfam : ∀ s : ℝ, IsPeriodicOrbit harmonicField (2 * Real.pi)
      (fun t ↦ (s * Real.sin t, s * Real.cos t)) ∧
      reflectionFstNeg (s * Real.sin 0, s * Real.cos 0) = (s * Real.sin 0, s * Real.cos 0) := by
    intro s
    refine ⟨⟨by positivity, fun t ↦ by simp [Real.sin_add, Real.cos_add], fun t ↦ ?_⟩,
      by simp⟩
    have h1 : HasDerivAt (fun r ↦ s * Real.sin r) (s * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul s
    have h2 : HasDerivAt (fun r ↦ s * Real.cos r) (-(s * Real.sin t)) t := by
      simpa only [mul_neg] using (Real.hasDerivAt_cos t).const_mul s
    simpa only [harmonicField_apply] using h1.prodMk h2
  have hγ : IsPeriodicOrbit harmonicField (2 * Real.pi) γ := by
    simpa only [γ, one_mul] using (hfam 1).1
  have hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂ := ⟨0, Real.pi / 2, fun h ↦ by
    have h1 := congrArg Prod.fst h; simp [γ] at h1⟩
  have hdet : (TauCeti.monodromyOp (fun _ ↦ M) (2 * Real.pi) 0).det = 1 :=
    det_monodromyOp_eq_one_of_isReversingSymmetry hf_cd hR hγ (by simp [γ])
      (fun t ↦ hf_fderiv (γ t))
  have hmon_tr : (TauCeti.monodromyOp (fun _ ↦ M) (2 * Real.pi) 0).trace = 2 :=
    trace_monodromyOp_eq_two_of_isReversingSymmetry hf_cd hR hγ (by simp [γ]) hnc
      (fun t ↦ hf_fderiv (γ t))
  have hnostab := not_isLocallyAsymptoticallyStable_of_isReversingSymmetry_fixed
    (locallyLipschitzOn_univ_of_contDiff hf_cd) hR (map_zero reflectionFstNeg)
  have hR_id : reflectionFstNeg ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) := fun h ↦ by
    have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (L (1, 0)).1) h
    norm_num at h1
  have hR_neg : reflectionFstNeg ≠ -ContinuousLinearMap.id ℝ (ℝ × ℝ) := fun h ↦ by
    have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (L (0, 1)).2) h
    norm_num at h1
  have hift := exists_periodicOrbit_family_of_isReversingSymmetry hf_cd hR hR_id hR_neg hγ hnc
    (by simp [γ])
  have hγ0 : γ 0 = (0, 1) := by simp [γ]
  have hhalf : (2 * Real.pi) / 2 = Real.pi := by ring
  rw [hγ0, hhalf] at hift
  exact ⟨hR, htr, hdet, hmon_tr, hfam, hnostab.1, hnostab.2, hR_id, hR_neg, hift⟩

/-- **Sharpness witness (non-reversing damped oscillator)**: `f (x, y) = (y, -x - y)` has
Jacobian matrix `M₁ = [[0, 1], [-1, -1]]` with `M₁.trace = -1 < 0` and `M₁.det = 1 > 0`, so `(0, 0)`
IS locally asymptotically stable and `dampedOscillatorField` admits **no** linear reversing symmetry
`R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
theorem dampedOscillatorField_witness :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else -1
    M₁.trace = -1 ∧ M₁.det = 1 ∧
    IsLocallyAsymptoticallyStable dampedOscillatorField (0, 0) ∧
    ¬ ∃ R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), IsReversingSymmetry dampedOscillatorField R := by
  intro M₁
  have hclm : dampedOscillatorField = prodMatrixCLM M₁ := by
    ext ⟨x, y⟩ <;> [simp [M₁]; (simp [M₁]; ring)]
  have hf_fderiv : HasFDerivAt dampedOscillatorField (prodMatrixCLM M₁) (0, 0) := by
    rw [hclm]; exact (prodMatrixCLM M₁).hasFDerivAt
  have htr : M₁.trace = -1 := by norm_num [M₁, Matrix.trace_fin_two]
  have hdet : M₁.det = 1 := by norm_num [M₁, Matrix.det_fin_two]
  refine ⟨htr, hdet,
    isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (by simp) hf_fderiv
      (by linarith) (by linarith),
    fun ⟨R, hR⟩ ↦ ?_⟩
  have htr0 := trace_eq_zero_of_isReversingSymmetry hR (map_zero R) hf_fderiv
  linarith

end Witnesses

end ODE

end
