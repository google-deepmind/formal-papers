module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicCurveImpulse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Rotation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Periodic Da Rios Binormal Flow: Conservation Laws, Equivariance, and Circular Filaments

Solution predicate `IsPeriodicBinormalSolution` for the periodic Da Rios binormal curvature
flow $\partial_t x = \partial_s x \wedge \partial_s^2 x$ on $\mathbb{T}_L$ in the regularity
class $C([0, \infty); H^2(\mathbb{T}_L, \mathbb{R}^3)) \cap L^\infty_{\mathrm{loc}}([0, \infty);
H^4(\mathbb{T}_L, \mathbb{R}^3)) \cap C^1((0, \infty); H^2(\mathbb{T}_L, \mathbb{R}^3))$,
together with unconditional proofs under standard Lean axioms of arclength preservation, fluid
impulse conservation, curvature $L^2$-energy conservation, relative energy conservation around the
translating circular filament `circularEvolution` at $L = 2\pi R$, $\mathrm{SO}(3)$ / shift /
translation equivariance, explicit circular filament solutions, and sharpness counterexamples.

## Main declarations

- **Flow predicate and $L^2$ integral bridge**:
  `VortexFilament.IsPeriodicBinormalSolution`, `VortexFilament.isPeriodicBinormalSolution_iff`,
  `VortexFilament.l2Inner_eq_intervalIntegral`.
- **Unconditional conservation laws**:
  `VortexFilament.IsPeriodicBinormalSolution.isArclengthPeriodicCurve`,
  `VortexFilament.IsPeriodicBinormalSolution.fluidImpulse_eq`,
  `VortexFilament.IsPeriodicBinormalSolution.l2Norm_deriv2_eq`.
- **Relative energy and circular vortex filament evolution**:
  `VortexFilament.relativeEnergyBil`, `VortexFilament.relativeEnergy`,
  `VortexFilament.relativeEnergy_eq_tsum`, `VortexFilament.relativeEnergy_nonneg`,
  `VortexFilament.relativeEnergy_projHigh_two`, `VortexFilament.circularEvolution`,
  `VortexFilament.IsPeriodicBinormalSolution.l2Norm_deriv2_sq_eq_add_relativeEnergy`,
  `VortexFilament.IsPeriodicBinormalSolution.relativeEnergy_eq`.
- **Equivariance, circular base case, and sharpness counterexamples**:
  `VortexFilament.IsPeriodicBinormalSolution.matMulSobolevC3_rotate_add`,
  `VortexFilament.isPeriodicBinormalSolution_circularEvolution`,
  `VortexFilament.not_isPeriodicBinormalSolution_reflection_circularEvolution`,
  `VortexFilament.not_isArclengthPeriodicCurve_two_smul_circularProfile`,
  `VortexFilament.not_isPeriodicBinormalSolution_two_smul_circularEvolution`.

## References

* Masashi Aiki, Mitsuo Higaki, *Stability of the Shape for Circular Vortex Filaments under
  Non-Symmetric Perturbations*, arXiv:2602.18155 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Periodic Binormal Flow Predicate and Normalized $L^2$ Integral Bridge -/

section FlowDefinition

/-- Solution predicate for the periodic Da Rios binormal curvature flow
$\partial_t x = \partial_s x \wedge \partial_s^2 x$ on $\mathbb{T}_L$ in
$C([0,\infty);H^2) \cap L^\infty_{\mathrm{loc}}([0,\infty);H^4) \cap C^1((0,\infty);H^2)$
for real-valued curves $x(t) \in H^4(\mathbb{T}_L, \mathbb{R}^3)$ with initial datum $x_0$. -/
def IsPeriodicBinormalSolution (L : ℝ) [Fact (0 < L)]
    (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃) : Prop :=
  (∀ t : ℝ, 0 ≤ t → IsRealPeriodic (x t)) ∧
    x 0 = x₀ ∧
    ContinuousOn (fun t ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t))
      (Set.Ici (0 : ℝ)) ∧
    (∀ T : ℝ, 0 ≤ T → BddAbove ((fun t ↦ ‖x t‖) '' Set.Icc 0 T)) ∧
    (∀ t : ℝ, 0 < t →
      HasDerivAt
        (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ))
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)))
        t)

theorem isPeriodicBinormalSolution_def (L : ℝ) [Fact (0 < L)]
    (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃) :
    IsPeriodicBinormalSolution L x x₀ ↔
      (∀ t : ℝ, 0 ≤ t → IsRealPeriodic (x t)) ∧
        x 0 = x₀ ∧
        ContinuousOn (fun t ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t))
          (Set.Ici (0 : ℝ)) ∧
        (∀ T : ℝ, 0 ≤ T → BddAbove ((fun t ↦ ‖x t‖) '' Set.Icc 0 T)) ∧
        (∀ t : ℝ, 0 < t →
          HasDerivAt
            (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ))
            (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
              (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)))
            t) := by
  rfl

@[simp] theorem isPeriodicBinormalSolution_iff (L : ℝ) [Fact (0 < L)]
    (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃) :
    IsPeriodicBinormalSolution L x x₀ ↔
      (∀ t : ℝ, 0 ≤ t → IsRealPeriodic (x t)) ∧
        x 0 = x₀ ∧
        ContinuousOn (fun t ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t))
          (Set.Ici (0 : ℝ)) ∧
        (∀ T : ℝ, 0 ≤ T → BddAbove ((fun t ↦ ‖x t‖) '' Set.Icc 0 T)) ∧
        (∀ t : ℝ, 0 < t →
          HasDerivAt
            (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ))
            (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
              (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)))
            t) := by
  rfl

theorem IsPeriodicBinormalSolution.isRealPeriodic {L : ℝ} [Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (h : IsPeriodicBinormalSolution L x x₀) {t : ℝ} (ht : 0 ≤ t) :
    IsRealPeriodic (x t) :=
  (isPeriodicBinormalSolution_iff L x x₀).mp h |>.1 t ht

theorem IsPeriodicBinormalSolution.at_zero {L : ℝ} [Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (h : IsPeriodicBinormalSolution L x x₀) : x 0 = x₀ :=
  (isPeriodicBinormalSolution_iff L x x₀).mp h |>.2.1

theorem IsPeriodicBinormalSolution.continuousOn_h2 {L : ℝ} [Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (h : IsPeriodicBinormalSolution L x x₀) :
    ContinuousOn (fun t ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t))
      (Set.Ici (0 : ℝ)) :=
  (isPeriodicBinormalSolution_iff L x x₀).mp h |>.2.2.1

theorem IsPeriodicBinormalSolution.bddAbove_h4 {L : ℝ} [Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (h : IsPeriodicBinormalSolution L x x₀) {T : ℝ} (hT : 0 ≤ T) :
    BddAbove ((fun t ↦ ‖x t‖) '' Set.Icc 0 T) :=
  (isPeriodicBinormalSolution_iff L x x₀).mp h |>.2.2.2.1 T hT

theorem IsPeriodicBinormalSolution.hasDerivAt_h2 {L : ℝ} [Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (h : IsPeriodicBinormalSolution L x x₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ))
      (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)))
      t :=
  (isPeriodicBinormalSolution_iff L x x₀).mp h |>.2.2.2.2 t ht

theorem IsPeriodicBinormalSolution.isRealPeriodic_init {L : ℝ} [Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (h : IsPeriodicBinormalSolution L x x₀) : IsRealPeriodic x₀ := by
  rw [← h.at_zero]; exact h.isRealPeriodic le_rfl

/-- Normalized $L^2(\mathbb{T}_L)$ inner product equals the interval integral of the pointwise
inner product on $(0, L)$ for $s > 1/2$. -/
theorem l2Inner_eq_intervalIntegral (L : ℝ) [hL : Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u v : CircleSobolev s E₃) :
    l2Inner L (CircleSobolev.inclusion (by linarith) u)
        (CircleSobolev.inclusion (by linarith) v) =
      ∫ x in (0 : ℝ)..L, inner ℂ (toContinuousMap L hs u x) (toContinuousMap L hs v x) := by
  let F := toContinuousMap L hs u
  let G := toContinuousMap L hs v
  have hcomp (i : Fin 3) :
      HasSum (fun n : ℤ ↦ inner ℂ (u.coeff n i) (v.coeff n i))
        (∫ θ : AddCircle L, inner ℂ (F θ i) (G θ i) ∂AddCircle.haarAddCircle) := by
    let pᵢ := EuclideanSpace.proj (𝕜 := ℂ) i
    let fᵢ : C(AddCircle L, ℂ) := ⟨fun θ ↦ pᵢ (F θ), pᵢ.continuous.comp F.continuous⟩
    let gᵢ : C(AddCircle L, ℂ) := ⟨fun θ ↦ pᵢ (G θ), pᵢ.continuous.comp G.continuous⟩
    let Fᵢ := ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := L)) ℂ fᵢ
    let Gᵢ := ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := L)) ℂ gᵢ
    have hparseval := lp.hasSum_inner (𝕜 := ℂ)
      (AddCircle.fourierBasis.repr Fᵢ) (AddCircle.fourierBasis.repr Gᵢ)
    rw [LinearIsometryEquiv.inner_map_map] at hparseval
    have hreprF (n : ℤ) : AddCircle.fourierBasis.repr Fᵢ n = u.coeff n i := by
      rw [AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp]
      exact (pᵢ.fourierCoeff_comp (F.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) n).trans
        (congrArg (fun z : E₃ ↦ z i) (fourierCoeff_toContinuousMap L hs u n))
    have hreprG (n : ℤ) : AddCircle.fourierBasis.repr Gᵢ n = v.coeff n i := by
      rw [AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp]
      exact (pᵢ.fourierCoeff_comp (G.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) n).trans
        (congrArg (fun z : E₃ ↦ z i) (fourierCoeff_toContinuousMap L hs v n))
    have hint_eq : inner ℂ Fᵢ Gᵢ =
        ∫ θ : AddCircle L, inner ℂ (F θ i) (G θ i) ∂AddCircle.haarAddCircle := by
      rw [MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toAEEqFun (AddCircle.haarAddCircle (T := L)) fᵢ,
        ContinuousMap.coeFn_toAEEqFun (AddCircle.haarAddCircle (T := L)) gᵢ] with θ hθf hθg
      change inner ℂ ((ContinuousMap.toAEEqFun AddCircle.haarAddCircle fᵢ) θ)
        ((ContinuousMap.toAEEqFun AddCircle.haarAddCircle gᵢ) θ) = inner ℂ (F θ i) (G θ i)
      rw [hθf, hθg]; rfl
    rw [hint_eq] at hparseval
    exact hparseval.congr_fun fun n ↦ by simp only [hreprF n, hreprG n]
  have hsum := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦ hcomp i
  have hint_sum :
      (∑ i : Fin 3, ∫ θ : AddCircle L, inner ℂ (F θ i) (G θ i) ∂AddCircle.haarAddCircle) =
        ∫ θ : AddCircle L, inner ℂ (F θ) (G θ) ∂AddCircle.haarAddCircle := by
    rw [← MeasureTheory.integral_finsetSum]
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [PiLp.inner_apply]
    · intro i _
      exact (((PiLp.continuous_apply 2 _ i).comp F.continuous).inner
        ((PiLp.continuous_apply 2 _ i).comp G.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hint_sum] at hsum
  have hsobolev := CircleSobolev.hasSum_inner
    (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) u)
    (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) v)
  have hinner_eq : inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) u)
        (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) v) =
      ∫ θ : AddCircle L, inner ℂ (F θ) (G θ) ∂AddCircle.haarAddCircle := by
    refine hsobolev.unique (hsum.congr_fun fun n ↦ ?_)
    simp only [mul_zero, weight_zero_left, Complex.ofReal_one, one_mul, coeff_inclusion,
      PiLp.inner_apply]
  rw [l2Inner_def, hinner_eq, AddCircle.integral_haarAddCircle, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hL.out.ne', Complex.ofReal_one, one_mul,
    ← AddCircle.intervalIntegral_preimage L 0, zero_add]

end FlowDefinition

/-! ### 2. Unconditional Conservation Laws for Periodic Binormal Flow -/

section ConservationLaws

private lemma clm_comp_hasDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ T (f τ)) (T f') t :=
  ((T.restrictScalars ℝ).hasFDerivAt (x := f t)).comp_hasDerivAt t hf

private lemma eq_of_continuousOn_Ici_of_hasDerivAt_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → F} (hcont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hIcc : ContinuousOn f (Set.Icc 0 t) := hcont.mono (fun s hs ↦ hs.1)
  have hint := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ ↦ 0)
    ht Set.countable_empty hIcc (fun s hs ↦ hderiv s hs.1.1) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  exact sub_eq_zero.mp hint.symm

private lemma derivative_cross_rhs (L : ℝ) [Fact (0 < L)] (x : CircleSobolev 4 E₃) :
    CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x)) =
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) x)
        (derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) x) := by
  have hle := derivative_crossPeriodic L (s := 1) (t := 2) (by norm_num) (by norm_num)
    (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x)
    (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x)
  have h1 : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x) =
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x) :=
    CircleSobolev.ext (funext fun n ↦ by simp [sq, mul_smul])
  have h2 : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x) =
      CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) x :=
    CircleSobolev.ext (funext fun n ↦ by simp)
  have h3 : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x) =
      derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) x :=
    CircleSobolev.ext (funext fun n ↦ by simp [pow_succ', mul_smul])
  have hzero : crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x))
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x)) = 0 := by
    refine toContinuousMap_injective L (by norm_num : (1 / 2 : ℝ) < 1)
      (ContinuousMap.ext fun θ ↦ ?_)
    simp [toContinuousMap_crossPeriodic]
  rw [hle, h1, hzero, zero_add, h2, h3]

/-- **Arclength preservation**: every periodic binormal flow solution starting from an
arclength-parametrized curve remains arclength-parametrized for all $t \ge 0$. -/
theorem IsPeriodicBinormalSolution.isArclengthPeriodicCurve (L : ℝ) [Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution L x x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) (x t) := by
  rw [isArclengthPeriodicCurve_iff]
  intro θ
  let evalDeriv1 : CircleSobolev 2 E₃ →L[ℂ] E₃ :=
    (ContinuousMap.evalCLM ℂ θ).comp
      ((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)).comp
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)))
  let f : ℝ → E₃ :=
    fun τ ↦ evalDeriv1 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ))
  have hf_val (τ : ℝ) :
      f τ = toContinuousMap L (by linarith)
        (CircleSobolev.derivative L (by linarith : (4 - 1 : ℝ) + 1 ≤ 4) (x τ)) θ := by
    dsimp [f, evalDeriv1]
    have hinc : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ)) =
        CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4 - 1)
          (CircleSobolev.derivative L (by linarith : (4 - 1 : ℝ) + 1 ≤ 4) (x τ)) :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rw [hinc, ContinuousMap.evalCLM_apply,
      toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) ≤ 4 - 1)]
  have hcont : ContinuousOn (fun τ ↦ inner ℂ (f τ) (f τ)) (Set.Ici (0 : ℝ)) :=
    (evalDeriv1.continuous.comp_continuousOn hsol.continuousOn_h2).inner
      (evalDeriv1.continuous.comp_continuousOn hsol.continuousOn_h2)
  have hderiv : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun s ↦ inner ℂ (f s) (f s)) 0 τ := by
    intro τ hτ
    have hfτ : HasDerivAt f
        (evalDeriv1 (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ)))) τ :=
      clm_comp_hasDerivAt evalDeriv1 (hsol.hasDerivAt_h2 hτ)
    have hinner := hfτ.inner ℂ hfτ
    have hrhs_eq :
        evalDeriv1 (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ))) =
          crossC3
            (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
              (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (x τ)) θ)
            (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
              (derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) (x τ)) θ) := by
      dsimp [evalDeriv1]
      rw [derivative_cross_rhs L (x τ), ContinuousMap.evalCLM_apply,
        toContinuousMap_crossPeriodic]
    have hx1 : IsRealPeriodic
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (x τ)) :=
      (hsol.isRealPeriodic hτ.le).derivative L _
    have hx3 : IsRealPeriodic (derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) (x τ)) :=
      derivIter_isRealPeriodic L 3 _ (hsol.isRealPeriodic hτ.le)
    let u1 := realRep L (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (x τ)) θ
    let u3 := realRep L (by norm_num : (1 / 2 : ℝ) < 1)
      (derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) (x τ)) θ
    have hf_real : f τ = ofRealE3 u1 := by
      rw [hf_val τ, ← toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) ≤ 4 - 1)]
      have hinc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4 - 1)
          (CircleSobolev.derivative L (by linarith : (4 - 1 : ℝ) + 1 ≤ 4) (x τ)) =
          CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (x τ) :=
        CircleSobolev.ext (funext fun n ↦ by simp)
      rw [hinc, toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hx1 θ]
    have hrhs_real :
        evalDeriv1 (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ))) =
          ofRealE3 (crossR3 u1 u3) := by
      rw [hrhs_eq, toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hx1 θ,
        toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hx3 θ, crossC3_ofRealE3]
    rw [hrhs_real, hf_real, inner_ofRealE3, inner_ofRealE3, inner_self_crossR3_left,
      inner_crossR3_self_left, Complex.ofReal_zero, add_zero] at hinner
    exact hinner
  have hconst := eq_of_continuousOn_Ici_of_hasDerivAt_zero hcont hderiv ht
  have h0 : ‖f 0‖ = 1 := by
    rw [hf_val 0, hsol.at_zero]
    exact (isArclengthPeriodicCurve_iff L (by norm_num : (3 / 2 : ℝ) < 4) x₀).mp harc θ
  have hsq : (‖f t‖ ^ 2 : ℂ) = (‖f 0‖ ^ 2 : ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K] using hconst
  have hsqR : ‖f t‖ ^ 2 = 1 := by
    norm_cast at hsq
    rw [h0, one_pow] at hsq
    exact hsq
  rw [← hf_val t, ← Real.sqrt_sq (norm_nonneg (f t)), hsqR, Real.sqrt_one]

private lemma isBoundedBilinearMap_fluidImpulseBilC (L : ℝ) [Fact (0 < L)] :
    IsBoundedBilinearMap ℝ
      (fun p : CircleSobolev 1 E₃ × CircleSobolev 1 E₃ ↦ fluidImpulseBilC L p.1 p.2) where
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp [← Complex.coe_smul]
  add_right _ _ _ := by simp
  smul_right _ _ _ := by simp [← Complex.coe_smul]
  bound := ⟨max ‖fluidImpulseBilC L‖ 1, by positivity, fun u v ↦ by
    have h1 := ((fluidImpulseBilC L u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((fluidImpulseBilC L).le_opNorm u) (norm_nonneg v))
    calc ‖fluidImpulseBilC L u v‖ ≤ ‖fluidImpulseBilC L‖ * ‖u‖ * ‖v‖ := by
          simpa [mul_assoc] using h1
      _ ≤ max ‖fluidImpulseBilC L‖ 1 * ‖u‖ * ‖v‖ := by
          gcongr; exact le_max_left _ _⟩

/-- **Fluid impulse conservation**: for any periodic binormal flow solution starting from an
arclength-parametrized curve, the fluid impulse vector $\mathbf{P}[x(t)]$ is constant on
$[0, \infty)$. -/
theorem IsPeriodicBinormalSolution.fluidImpulse_eq (L : ℝ) [hL : Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution L x x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    fluidImpulse L (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (x t)) =
      fluidImpulse L (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) := by
  let inc₁₂ : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 1 E₃ :=
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
  let f : ℝ → CircleSobolev 1 E₃ :=
    fun τ ↦ inc₁₂ (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ))
  have hf_eq (τ : ℝ) : f τ = CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (x τ) :=
    inclusion_inclusion _ _ (x τ)
  have hcont : ContinuousOn (fun τ ↦ fluidImpulse L (f τ)) (Set.Ici (0 : ℝ)) := by
    have hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)) :=
      inc₁₂.continuous.comp_continuousOn hsol.continuousOn_h2
    have hC_cont : ContinuousOn (fun τ ↦ fluidImpulseBilC L (f τ) (f τ)) (Set.Ici (0 : ℝ)) :=
      ((fluidImpulseBilC L).continuous.comp_continuousOn hf_cont).clm_apply hf_cont
    exact reE3.continuous.comp_continuousOn hC_cont
  have hderiv : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun s ↦ fluidImpulse L (f s)) 0 τ := by
    intro τ hτ
    have hfτ : HasDerivAt f
        (inc₁₂ (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ)))) τ :=
      clm_comp_hasDerivAt inc₁₂ (hsol.hasDerivAt_h2 hτ)
    have hbil := ((isBoundedBilinearMap_fluidImpulseBilC L).hasFDerivAt
      (f τ, f τ)).comp_hasDerivAt τ (hfτ.prodMk hfτ)
    simp only [IsBoundedBilinearMap.deriv_apply] at hbil
    rw [fluidImpulseBilC_symm L (f τ) _] at hbil
    have hrhs_zero :
        fluidImpulseBilC L
            (inc₁₂ (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
              (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ)))) (f τ) +
          fluidImpulseBilC L
            (inc₁₂ (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
              (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ)))) (f τ) = 0 := by
      let u := CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ)
      let v := derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ)
      have hdup : ∀ z : E₃, z + z = (2 : ℂ) • z := fun z ↦ by rw [two_smul]
      rw [hdup, fluidImpulseBilC_def, smul_smul,
        show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul]
      have hinc0 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (inc₁₂ (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) u v)) =
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (crossPeriodic _ u v) :=
        inclusion_inclusion _ _ _
      have hder0 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) (f τ) =
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u :=
        CircleSobolev.ext (funext fun n ↦ by simp [f, inc₁₂, u])
      rw [hinc0, hder0, l2CrossIntegral_eq_intervalIntegral L (s := 2) (by norm_num)]
      have harcτ := hsol.isArclengthPeriodicCurve L harc hτ.le
      have hu_real : IsRealPeriodic u := (hsol.isRealPeriodic hτ.le).derivative L _
      have hv_real : IsRealPeriodic v :=
        derivIter_isRealPeriodic L 2 _ (hsol.isRealPeriodic hτ.le)
      have hint_eq :
          (∫ s in (0 : ℝ)..L,
            crossC3 (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)
                (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) u v) s)
              (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u s)) =
            ∫ s in (0 : ℝ)..L, toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) v s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [toContinuousMap_crossPeriodic,
          toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hu_real,
          toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hv_real,
          crossC3_ofRealE3, crossC3_ofRealE3]
        let U := realRep L (by norm_num : (1 / 2 : ℝ) < 2) u (s : AddCircle L)
        let V := realRep L (by norm_num : (1 / 2 : ℝ) < 2) v (s : AddCircle L)
        have hUnorm : ‖U‖ = 1 := by
          have h := (isArclengthPeriodicCurve_iff L (by norm_num : (3 / 2 : ℝ) < 4)
            (x τ)).mp harcτ (s : AddCircle L)
          have hu_eq : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4 - 1)
              (CircleSobolev.derivative L (by linarith : (4 - 1 : ℝ) + 1 ≤ 4) (x τ)) = u :=
            CircleSobolev.ext (funext fun n ↦ by simp [u])
          rw [← toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 2)
            (by norm_num : (2 : ℝ) ≤ 4 - 1), hu_eq,
            toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hu_real, norm_ofRealE3] at h
          exact h
        have hUV_orth : inner ℝ U V = 0 := by
          have h := re_inner_deriv_deriv2_eq_zero L (s := 4) (by norm_num) harcτ (s : AddCircle L)
          have h1 : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4 - 1)
              (derivIter (s := 4 - 1) L 1 (by push_cast; rw [sub_add_cancel]) (x τ)) = u :=
            CircleSobolev.ext (funext fun n ↦ by simp [u])
          have h2 : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4 - 2)
              (derivIter (s := 4 - 2) L 2 (by push_cast; rw [sub_add_cancel]) (x τ)) = v :=
            CircleSobolev.ext (funext fun n ↦ by simp [v])
          rw [← toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 2)
              (by norm_num : (2 : ℝ) ≤ 4 - 1),
            ← toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 2)
              (by norm_num : (2 : ℝ) ≤ 4 - 2), h1, h2,
            toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hu_real,
            toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hv_real,
            inner_ofRealE3, Complex.ofReal_re] at h
          exact h
        rw [crossR3_crossR3_self U V, hUnorm, one_pow, one_smul, hUV_orth, zero_smul, sub_zero]
      rw [hint_eq]
      have hf0 := fourierCoeff_toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) v 0
      rw [AddCircle.fourierCoeff_eq_intervalIntegral _ 0 0, zero_add] at hf0
      have hv0 : v.coeff 0 = 0 := by simp [v]
      rw [hv0] at hf0
      simp at hf0
      exact hf0.resolve_left hL.out.ne'
    rw [hrhs_zero] at hbil
    have hre := (reE3.hasFDerivAt (x := _)).comp_hasDerivAt τ hbil
    rw [map_zero] at hre
    exact hre.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [fluidImpulse_def, fluidImpulseC_def])
  have hconst := eq_of_continuousOn_Ici_of_hasDerivAt_zero hcont hderiv ht
  simpa only [hf_eq, hsol.at_zero] using hconst

/-- **Curvature $L^2$-energy conservation**: for every periodic binormal flow solution,
$\|\partial_s^2 x(t)\|_{L^2(\mathbb{T}_L)} = \|\partial_s^2 x_0\|_{L^2(\mathbb{T}_L)}$
for all $t \ge 0$. -/
theorem IsPeriodicBinormalSolution.l2Norm_deriv2_eq (L : ℝ) [hL : Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution L x x₀) {t : ℝ} (ht : 0 ≤ t) :
    l2Norm L (derivIter L 2 (by norm_num : (0 : ℝ) + 2 ≤ 4) (x t)) =
      l2Norm L (derivIter L 2 (by norm_num : (0 : ℝ) + 2 ≤ 4) x₀) := by
  let D2 : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    derivIter L 2 (by norm_num : (0 : ℝ) + 2 ≤ 2)
  let w : ℝ → CircleSobolev 0 E₃ :=
    fun τ ↦ D2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ))
  have hw_eq (τ : ℝ) : w τ = derivIter L 2 (by norm_num : (0 : ℝ) + 2 ≤ 4) (x τ) :=
    derivIter_inclusion L 2 _ _ (x τ)
  have hcont : ContinuousOn (fun τ ↦ inner ℂ (w τ) (w τ)) (Set.Ici (0 : ℝ)) :=
    (D2.continuous.comp_continuousOn hsol.continuousOn_h2).inner
      (D2.continuous.comp_continuousOn hsol.continuousOn_h2)
  have hderiv : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun s ↦ inner ℂ (w s) (w s)) 0 τ := by
    intro τ hτ
    have hwτ : HasDerivAt w
        (D2 (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ)))) τ :=
      clm_comp_hasDerivAt D2 (hsol.hasDerivAt_h2 hτ)
    have hinner := hwτ.inner ℂ hwτ
    let rhs := crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
      (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
      (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ))
    let x2_1 : CircleSobolev 1 E₃ := derivIter L 2 (by norm_num : (1 : ℝ) + 2 ≤ 4) (x τ)
    let x3_1 : CircleSobolev 1 E₃ := derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) (x τ)
    have hw_inc : w τ = CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) x2_1 := by
      rw [hw_eq τ]; exact CircleSobolev.ext (funext fun n ↦ by simp [x2_1])
    have hD2_rhs : D2 rhs =
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) rhs) :=
      CircleSobolev.ext (funext fun n ↦ by simp [D2, sq, mul_smul])
    have hibp := l2Inner_derivative_right L x2_1
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) rhs)
    have hder_x2 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) x2_1 =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) x3_1 :=
      CircleSobolev.ext (funext fun n ↦ by simp [x2_1, x3_1, pow_succ', mul_smul])
    have hLinner_zero : l2Inner L (w τ) (D2 rhs) = 0 := by
      rw [hw_inc, hD2_rhs, hibp, hder_x2, derivative_cross_rhs L (x τ),
        l2Inner_eq_intervalIntegral L (s := 1) (by norm_num), neg_eq_zero]
      have hx1 : IsRealPeriodic
          (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (x τ)) :=
        (hsol.isRealPeriodic hτ.le).derivative L _
      have hx3 : IsRealPeriodic (derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) (x τ)) :=
        derivIter_isRealPeriodic L 3 _ (hsol.isRealPeriodic hτ.le)
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
      dsimp only [x3_1]
      rw [toContinuousMap_crossPeriodic,
        toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hx1,
        toContinuousMap_eq_ofRealE3_realRep L (by norm_num) hx3,
        crossC3_ofRealE3, inner_ofRealE3, inner_self_crossR3_right, Complex.ofReal_zero]
    have hinner_zero : inner ℂ (w τ) (D2 rhs) = 0 := by
      rw [l2Inner_def] at hLinner_zero
      exact (mul_eq_zero.mp hLinner_zero).resolve_left (Complex.ofReal_ne_zero.mpr hL.out.ne')
    have hinner_zero' : inner ℂ (D2 rhs) (w τ) = 0 := by
      rw [← inner_conj_symm, hinner_zero, map_zero]
    rw [hinner_zero, hinner_zero', add_zero] at hinner
    exact hinner
  have hconst := eq_of_continuousOn_Ici_of_hasDerivAt_zero hcont hderiv ht
  have hnorm_sq : ‖w t‖ ^ 2 = ‖w 0‖ ^ 2 := by
    have h := hconst
    simp only [inner_self_eq_norm_sq_to_K] at h
    norm_cast at h
  have hl2_sq : l2Norm L (w t) ^ 2 = l2Norm L (w 0) ^ 2 := by
    rw [l2Norm_sq hL.out.le, l2Norm_sq hL.out.le, hnorm_sq]
  have heq : l2Norm L (w t) = l2Norm L (w 0) :=
    (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hl2_sq
  rw [hw_eq t, hw_eq 0, hsol.at_zero] at heq
  exact heq

end ConservationLaws

/-! ### 3. Relative Energy Around Circular Vortex Filaments ($L = 2\pi R$) -/

section RelativeEnergy

private lemma pos_of_fact_two_pi_mul (R : ℝ) [hL : Fact (0 < 2 * π * R)] : 0 < R :=
  pos_of_mul_pos_right hL.out (by positivity)

private lemma hasSum_l2Norm_derivIter_two_pi_mul (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    (j : ℕ) {s : ℝ} (h : (0 : ℝ) + j ≤ s) (u : CircleSobolev s E₃) :
    HasSum (fun n : ℤ ↦ (2 * π * R) * ((n : ℝ) / R) ^ (2 * j) * ‖u.coeff n‖ ^ 2)
      (l2Norm (2 * π * R) (derivIter (2 * π * R) j h u) ^ 2) := by
  have hR : 0 < R := pos_of_fact_two_pi_mul R
  have h0 := (hasSum_norm_sq (derivIter (2 * π * R) j h u)).mul_left (2 * π * R)
  rw [← l2Norm_sq hL.out.le] at h0
  refine h0.congr_fun fun n ↦ ?_
  simp only [mul_zero, weight_zero_left, one_mul, coeff_derivIter, norm_smul, norm_pow,
    norm_two_pi_I_mul_intCast_div hL.out]
  have hdiv : 2 * π / (2 * π * R) * |(n : ℝ)| = |(n : ℝ)| / R := by
    field_simp [Real.pi_ne_zero, hR.ne']
  have habs : (|(n : ℝ)| / R) ^ 2 = ((n : ℝ) / R) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  rw [hdiv, mul_pow, pow_mul ((n : ℝ) / R) 2 j, ← habs, ← pow_mul, ← pow_mul, mul_comm j 2,
    mul_assoc]

/-- Relative energy bilinear form around the circular vortex filament of radius $R$ on
$H^2(\mathbb{T}_{2\pi R}, \mathbb{C}^3)$:
$\mathrm{Re}\langle u_{ss}, v_{ss}\rangle_{L^2} - R^{-2}\mathrm{Re}\langle u_s, v_s\rangle_{L^2}$.
-/
noncomputable def relativeEnergyBil (R : ℝ) [Fact (0 < 2 * π * R)]
    (u v : CircleSobolev 2 E₃) : ℝ :=
  (l2Inner (2 * π * R)
      (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u)
      (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) v) -
    (1 / (R : ℂ) ^ 2) *
      l2Inner (2 * π * R)
        (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u)
        (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) v)).re

theorem relativeEnergyBil_def (R : ℝ) [Fact (0 < 2 * π * R)] (u v : CircleSobolev 2 E₃) :
    relativeEnergyBil R u v =
      (l2Inner (2 * π * R)
          (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u)
          (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) v) -
        (1 / (R : ℂ) ^ 2) *
          l2Inner (2 * π * R)
            (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u)
            (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) v)).re := by
  rfl

theorem relativeEnergyBil_symm (R : ℝ) [Fact (0 < 2 * π * R)] (u v : CircleSobolev 2 E₃) :
    relativeEnergyBil R u v = relativeEnergyBil R v u := by
  rw [relativeEnergyBil_def, relativeEnergyBil_def]
  simp only [Complex.sub_re, l2Inner_def]
  have h1 : (((2 * π * R : ℝ) : ℂ) * inner ℂ
      (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u)
      (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) v)).re =
      (((2 * π * R : ℝ) : ℂ) * inner ℂ
      (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) v)
      (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u)).re := by
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
  have h2 : ((1 / (R : ℂ) ^ 2) * (((2 * π * R : ℝ) : ℂ) * inner ℂ
      (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u)
      (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) v))).re =
      ((1 / (R : ℂ) ^ 2) * (((2 * π * R : ℝ) : ℂ) * inner ℂ
      (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) v)
      (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u))).re := by
    have hcoeff : (1 / (R : ℂ) ^ 2) * ((2 * π * R : ℝ) : ℂ) =
        (((1 / R ^ 2) * (2 * π * R) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [← mul_assoc, ← mul_assoc, hcoeff, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      ← inner_conj_symm, Complex.conj_re]
  rw [h1, h2]

theorem relativeEnergyBil_add_left (R : ℝ) [Fact (0 < 2 * π * R)]
    (u₁ u₂ v : CircleSobolev 2 E₃) :
    relativeEnergyBil R (u₁ + u₂) v = relativeEnergyBil R u₁ v + relativeEnergyBil R u₂ v := by
  simp only [relativeEnergyBil_def, map_add, l2Inner_def, inner_add_left, mul_add, Complex.add_re,
    Complex.sub_re]
  ring

theorem relativeEnergyBil_add_right (R : ℝ) [Fact (0 < 2 * π * R)]
    (u v₁ v₂ : CircleSobolev 2 E₃) :
    relativeEnergyBil R u (v₁ + v₂) = relativeEnergyBil R u v₁ + relativeEnergyBil R u v₂ := by
  rw [relativeEnergyBil_symm R u (v₁ + v₂), relativeEnergyBil_add_left,
    relativeEnergyBil_symm R v₁ u, relativeEnergyBil_symm R v₂ u]

theorem relativeEnergyBil_smul_left (R : ℝ) [Fact (0 < 2 * π * R)] (c : ℝ)
    (u v : CircleSobolev 2 E₃) :
    relativeEnergyBil R (c • u) v = c * relativeEnergyBil R u v := by
  have hsmul : (c • u : CircleSobolev 2 E₃) = (c : ℂ) • u := rfl
  rw [relativeEnergyBil_def, relativeEnergyBil_def, hsmul, map_smul, map_smul, l2Inner_def,
    l2Inner_def, l2Inner_def, l2Inner_def, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
    Complex.sub_re, Complex.sub_re]
  have hm1 (z : ℂ) : (((2 * π * R : ℝ) : ℂ) * ((c : ℂ) * z)).re =
      c * (((2 * π * R : ℝ) : ℂ) * z).re := by
    rw [show ((2 * π * R : ℝ) : ℂ) * ((c : ℂ) * z) =
        (c : ℂ) * (((2 * π * R : ℝ) : ℂ) * z) by ring,
      Complex.re_ofReal_mul]
  have hm2 (z : ℂ) : ((1 / (R : ℂ) ^ 2) * (((2 * π * R : ℝ) : ℂ) * ((c : ℂ) * z))).re =
      c * ((1 / (R : ℂ) ^ 2) * (((2 * π * R : ℝ) : ℂ) * z)).re := by
    rw [show (1 / (R : ℂ) ^ 2) * (((2 * π * R : ℝ) : ℂ) * ((c : ℂ) * z)) =
        (c : ℂ) * ((1 / (R : ℂ) ^ 2) * (((2 * π * R : ℝ) : ℂ) * z)) by ring,
      Complex.re_ofReal_mul]
  rw [hm1, hm2]; ring

theorem relativeEnergyBil_smul_right (R : ℝ) [Fact (0 < 2 * π * R)] (c : ℝ)
    (u v : CircleSobolev 2 E₃) :
    relativeEnergyBil R u (c • v) = c * relativeEnergyBil R u v := by
  rw [relativeEnergyBil_symm R u (c • v), relativeEnergyBil_smul_left, relativeEnergyBil_symm]

/-- Quadratic relative energy functional around the circular filament of radius $R$ on
$H^2(\mathbb{T}_{2\pi R}, \mathbb{C}^3)$:
$E_R[\varphi] = \|\varphi_{ss}\|_{L^2}^2 - R^{-2}\|\varphi_s\|_{L^2}^2$. -/
noncomputable def relativeEnergy (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) : ℝ :=
  relativeEnergyBil R u u

theorem relativeEnergy_def (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    relativeEnergy R u = relativeEnergyBil R u u := by rfl

theorem relativeEnergy_eq_l2Norm_sq (R : ℝ) [hL : Fact (0 < 2 * π * R)]
    (u : CircleSobolev 2 E₃) :
    relativeEnergy R u =
      l2Norm (2 * π * R) (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + (2 : ℕ) ≤ 2) u) ^ 2 -
        (1 / R ^ 2) *
          l2Norm (2 * π * R)
            (derivIter (2 * π * R) 1 (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u) ^ 2 := by
  rw [relativeEnergy_def, relativeEnergyBil_def, Complex.sub_re]
  have hl2 : ∀ w : CircleSobolev 0 E₃,
      (l2Inner (2 * π * R) w w).re = l2Norm (2 * π * R) w ^ 2 := fun w ↦ by
    rw [l2Inner_def, Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
      l2Norm_sq hL.out.le]
  have hl2' : ∀ w : CircleSobolev 0 E₃,
      ((1 / (R : ℂ) ^ 2) * l2Inner (2 * π * R) w w).re =
        (1 / R ^ 2) * l2Norm (2 * π * R) w ^ 2 := fun w ↦ by
    rw [show (1 / (R : ℂ) ^ 2) = ((1 / R ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, hl2 w]
  rw [hl2, hl2']

theorem hasSum_relativeEnergy (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    HasSum
      (fun n : ℤ ↦ (2 * π / R ^ 3) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ‖u.coeff n‖ ^ 2))
      (relativeEnergy R u) := by
  have hR : 0 < R := pos_of_fact_two_pi_mul R
  have h2 := hasSum_l2Norm_derivIter_two_pi_mul R 2 (by norm_num : (0 : ℝ) + 2 ≤ 2) u
  have h1 := (hasSum_l2Norm_derivIter_two_pi_mul R 1
    (by norm_num : (0 : ℝ) + (1 : ℕ) ≤ 2) u).mul_left (1 / R ^ 2)
  rw [relativeEnergy_eq_l2Norm_sq]
  refine (h2.sub h1).congr_fun fun n ↦ ?_
  rw [div_pow, div_pow]
  field_simp [hR.ne']
  ring

theorem relativeEnergy_eq_tsum (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    relativeEnergy R u =
      (2 * π / R ^ 3) * ∑' n : ℤ, (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ‖u.coeff n‖ ^ 2 := by
  rw [← (hasSum_relativeEnergy R u).tsum_eq, ← tsum_mul_left]

theorem relativeEnergy_nonneg (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    0 ≤ relativeEnergy R u := by
  have hR : 0 < R := pos_of_fact_two_pi_mul R
  refine (hasSum_relativeEnergy R u).nonneg fun n ↦ ?_
  have hcoeff : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnz : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
        have hnr : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hnz
        nlinarith [sq_abs (n : ℝ)]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h1)
  exact mul_nonneg (by positivity) (mul_nonneg hcoeff (sq_nonneg _))

theorem relativeEnergy_projHigh_two (R : ℝ) [Fact (0 < 2 * π * R)] (u : CircleSobolev 2 E₃) :
    relativeEnergy R (projHigh 2 u) = relativeEnergy R u := by
  refine (hasSum_relativeEnergy R (projHigh 2 u)).unique
    ((hasSum_relativeEnergy R u).congr_fun fun n ↦ ?_)
  classical
  simp only [coeff_projHigh, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hn
  · rfl
  · have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp

/-- Explicit translating circular vortex filament solution
$\mathbf{x}^R(s, t) = \mathbf{x}^R_0(s) + (t / R) e_2$ in
$H^4(\mathbb{T}_{2\pi R}, \mathbb{R}^3)$. -/
noncomputable def circularEvolution (R t : ℝ) : CircleSobolev 4 E₃ :=
  circularProfile R 4 + CircleSobolev.single 0 (((t / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2))

theorem circularEvolution_def (R t : ℝ) :
    circularEvolution R t =
      circularProfile R 4 +
        CircleSobolev.single 0 (((t / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2)) := by
  rfl

@[simp] theorem circularEvolution_zero (R : ℝ) : circularEvolution R 0 = circularProfile R 4 := by
  simp [circularEvolution_def]

@[simp] theorem coeff_circularEvolution (R t : ℝ) (n : ℤ) :
    (circularEvolution R t).coeff n =
      if n = 0 then (((t / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2))
      else if n = 1 then circularVecC1 R
      else if n = -1 then conjVec3 (circularVecC1 R)
      else 0 := by
  simp only [circularEvolution_def, coeff_add, Pi.add_apply, coeff_circularProfile, coeff_single,
    Pi.single_apply]
  split_ifs <;> simp_all

theorem isRealPeriodic_circularEvolution (R t : ℝ) : IsRealPeriodic (circularEvolution R t) := by
  rw [circularEvolution_def]
  refine (isRealPeriodic_circularProfile R 4).add ?_
  have hsingle := isRealPeriodic_single_zero_ofRealE3 (s := 4) ((t / R) • e3Basis 2)
  simpa [map_smul, Complex.coe_smul] using hsingle

/-- **Relative energy identity**: along any arclength-parametrized periodic binormal flow
solution at period $L = 2\pi R$,
$\|\partial_s^2 x(t)\|_{L^2}^2 = \frac{2\pi}{R} + E_R[x(t) - \mathbf{x}^R(t)]$. -/
theorem IsPeriodicBinormalSolution.l2Norm_deriv2_sq_eq_add_relativeEnergy (R : ℝ)
    [Fact (0 < 2 * π * R)] {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    l2Norm (2 * π * R) (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + 2 ≤ 4) (x t)) ^ 2 =
      2 * π / R +
        relativeEnergy R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
          (x t - circularEvolution R t)) := by
  have hR : 0 < R := pos_of_fact_two_pi_mul R
  have harc_t := hsol.isArclengthPeriodicCurve (2 * π * R) harc ht
  have h_arclen :
      HasSum (fun n : ℤ ↦ (2 * π / R ^ 3) * ((n : ℝ) ^ 2 * ‖(x t).coeff n‖ ^ 2))
        (2 * π / R) := by
    have h0 := (hasSum_arclength_coeff (2 * π * R)
      (by norm_num : (3 / 2 : ℝ) < 4) harc_t).mul_left (2 * π / R)
    rw [mul_one] at h0
    refine h0.congr_fun fun n ↦ ?_
    have hdiv : 2 * π * (n : ℝ) / (2 * π * R) = (n : ℝ) / R := by
      field_simp [Real.pi_ne_zero, hR.ne']
    rw [hdiv, div_pow]; ring
  have h_deriv2 :
      HasSum (fun n : ℤ ↦ (2 * π / R ^ 3) * ((n : ℝ) ^ 4 * ‖(x t).coeff n‖ ^ 2))
        (l2Norm (2 * π * R)
          (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + 2 ≤ 4) (x t)) ^ 2) := by
    refine (hasSum_l2Norm_derivIter_two_pi_mul R 2
      (by norm_num : (0 : ℝ) + 2 ≤ 4) (x t)).congr_fun fun n ↦ ?_
    rw [show 2 * 2 = 4 by norm_num, div_pow]
    field_simp [hR.ne']
  have h_diff := h_deriv2.sub h_arclen
  have h_rel := hasSum_relativeEnergy R
    (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t - circularEvolution R t))
  have h_eq :
      l2Norm (2 * π * R) (derivIter (2 * π * R) 2 (by norm_num : (0 : ℝ) + 2 ≤ 4) (x t)) ^ 2 -
          2 * π / R =
        relativeEnergy R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
          (x t - circularEvolution R t)) := by
    refine h_diff.unique (h_rel.congr_fun fun n ↦ ?_)
    have halg :
        (2 * π / R ^ 3) * ((n : ℝ) ^ 4 * ‖(x t).coeff n‖ ^ 2) -
            (2 * π / R ^ 3) * ((n : ℝ) ^ 2 * ‖(x t).coeff n‖ ^ 2) =
          (2 * π / R ^ 3) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ‖(x t).coeff n‖ ^ 2) := by
      ring
    rw [halg, coeff_inclusion, coeff_sub, Pi.sub_apply]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · rcases eq_or_ne n (-1) with rfl | hnm1
        · simp
        · simp [coeff_circularEvolution, hn0, hn1, hnm1]
  linarith

/-- **Relative energy conservation**: for any arclength-parametrized periodic binormal flow
solution at period $L = 2\pi R$, the relative energy $E_R[x(t) - \mathbf{x}^R(t)]$ is conserved
for all $t \ge 0$. -/
theorem IsPeriodicBinormalSolution.relativeEnergy_eq (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀)
    (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    relativeEnergy R
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t - circularEvolution R t)) =
      relativeEnergy R
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4)) := by
  have h1 := hsol.l2Norm_deriv2_sq_eq_add_relativeEnergy R harc ht
  have h0 := hsol.l2Norm_deriv2_sq_eq_add_relativeEnergy R harc le_rfl
  have hcons := hsol.l2Norm_deriv2_eq (2 * π * R) ht
  rw [hcons] at h1
  rw [hsol.at_zero, circularEvolution_zero] at h0
  linarith

end RelativeEnergy

/-! ### 4. $\mathrm{SO}(3)$ Equivariance, Explicit Circular Solutions, and Sharpness -/

section EquivarianceAndSharpness

private lemma rotate_crossPeriodic (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (σ : AddCircle L) (u v : CircleSobolev s E₃) :
    CircleSobolev.rotate σ (crossPeriodic hs u v) =
      crossPeriodic hs (CircleSobolev.rotate σ u) (CircleSobolev.rotate σ v) := by
  refine toContinuousMap_injective L hs (ContinuousMap.ext fun θ ↦ ?_)
  rw [toContinuousMap_rotate, toContinuousMap_crossPeriodic, toContinuousMap_crossPeriodic,
    toContinuousMap_rotate, toContinuousMap_rotate]

/-- **$\mathrm{SO}(3)$, phase-shift, and translation equivariance**: if $x$ solves the periodic
binormal curvature flow with initial datum $x_0$, then for every $Q \in \mathrm{SO}(3)$,
$\sigma \in \mathbb{T}_L$, and $c \in \mathbb{R}^3$, $y(t) = Q x(\cdot + \sigma, t) + c$ is also a
periodic binormal flow solution with initial datum $Q x_0(\cdot + \sigma) + c$. -/
theorem IsPeriodicBinormalSolution.matMulSobolevC3_rotate_add (L : ℝ) [Fact (0 < L)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution L x x₀)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (σ : AddCircle L) (c : R₃) :
    IsPeriodicBinormalSolution L
      (fun t ↦ matMulSobolevC3 Q (CircleSobolev.rotate σ (x t)) +
        CircleSobolev.single 0 (ofRealE3 c))
      (matMulSobolevC3 Q (CircleSobolev.rotate σ x₀) +
        CircleSobolev.single 0 (ofRealE3 c)) := by
  let A2 : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 2 E₃ :=
    (matMulSobolevC3 Q).comp (CircleSobolev.rotate σ).toLinearIsometry.toContinuousLinearMap
  have hinc_y (τ : ℝ) :
      CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
          (matMulSobolevC3 Q (CircleSobolev.rotate σ (x τ)) +
            CircleSobolev.single 0 (ofRealE3 c)) =
        A2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ)) +
          CircleSobolev.single 0 (ofRealE3 c) := by
    simp [A2, inclusion_single]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ((hsol.isRealPeriodic ht).rotate σ).matMulSobolevC3 Q |>.add
      (isRealPeriodic_single_zero_ofRealE3 c)
  · dsimp only; rw [hsol.at_zero]
  · have hcontA : ContinuousOn
        (fun τ ↦ A2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ)) +
          CircleSobolev.single 0 (ofRealE3 c)) (Set.Ici (0 : ℝ)) :=
      (A2.continuous.comp_continuousOn hsol.continuousOn_h2).add continuousOn_const
    refine hcontA.congr fun τ _ ↦ hinc_y τ
  · intro T hT
    obtain ⟨M, hM⟩ := hsol.bddAbove_h4 hT
    refine ⟨M + ‖CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 c)‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hnorm : ‖matMulSobolevC3 Q (CircleSobolev.rotate σ (x t))‖ = ‖x t‖ := by
      rw [norm_matMulSobolevC3_of_mem_orthogonalGroup hQ.1, LinearIsometryEquiv.norm_map]
    calc ‖matMulSobolevC3 Q (CircleSobolev.rotate σ (x t)) +
            CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 c)‖
        ≤ ‖matMulSobolevC3 Q (CircleSobolev.rotate σ (x t))‖ +
            ‖CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 c)‖ := norm_add_le _ _
      _ = ‖x t‖ + ‖CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 c)‖ := by rw [hnorm]
      _ ≤ M + ‖CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 c)‖ :=
          add_le_add_left (hM ⟨t, ht, rfl⟩) _
  · intro t ht
    have hderivA : HasDerivAt
        (fun τ ↦ A2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ)) +
          CircleSobolev.single 0 (ofRealE3 c))
        (A2 (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)))) t :=
      (clm_comp_hasDerivAt A2 (hsol.hasDerivAt_h2 ht)).add_const
        (CircleSobolev.single (s := (2 : ℝ)) 0 (ofRealE3 c))
    have hrhs :
        A2 (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
            (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
            (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t))) =
          crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
            (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4)
              (matMulSobolevC3 Q (CircleSobolev.rotate σ (x t)) +
                CircleSobolev.single 0 (ofRealE3 c)))
            (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
              (matMulSobolevC3 Q (CircleSobolev.rotate σ (x t)) +
                CircleSobolev.single 0 (ofRealE3 c))) := by
      have hder0 : CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4)
          (CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 c)) = 0 := by
        refine CircleSobolev.ext (funext fun n ↦ ?_)
        rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]
      have hder20 : derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
          (CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 c)) = 0 := by
        refine CircleSobolev.ext (funext fun n ↦ ?_)
        rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]
      simp only [map_add, hder0, hder20, add_zero, derivative_matMulSobolevC3,
        derivative_rotate, derivIter_matMulSobolevC3, derivIter_rotate]
      dsimp [A2]
      rw [rotate_crossPeriodic, matMulSobolevC3_crossPeriodic_of_mem_specialOrthogonalGroup _ hQ]
    rw [hrhs] at hderivA
    exact hderivA.congr_of_eventuallyEq (Filter.Eventually.of_forall hinc_y)

private lemma hasDerivAt_circularEvolution_h2 (R : ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (circularEvolution R τ))
      (CircleSobolev.single 0 (((1 / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2))) t := by
  let v : CircleSobolev 2 E₃ := CircleSobolev.single 0 (((1 / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2))
  have hlin (τ : ℝ) :
      CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (circularEvolution R τ) =
        CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (circularProfile R 4) + τ • v := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [v, ← Complex.coe_smul, smul_smul, div_eq_mul_inv]
    · simp [v, hn0]
  have hd : HasDerivAt
      (fun τ : ℝ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (circularProfile R 4) +
        τ • v) ((1 : ℝ) • v) t :=
    ((hasDerivAt_id t).smul_const v).const_add _
  rw [one_smul] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hlin)

private lemma crossPeriodic_circularEvolution (R t : ℝ) [Fact (0 < 2 * π * R)] :
    crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
          (circularEvolution R t))
        (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (circularEvolution R t)) =
      CircleSobolev.single 0 (((1 / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2)) := by
  have hder1 : CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
      (circularEvolution R t) =
      CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
        (circularProfile R 4) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]
  have hder2 : derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
      (circularEvolution R t) =
      derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (circularProfile R 4) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]
  rw [hder1, hder2]
  refine toContinuousMap_injective (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 2)
    (ContinuousMap.ext fun θ ↦ ?_)
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [toContinuousMap_crossPeriodic, crossC3_deriv_deriv2_circularProfile R (by norm_num)
    (by norm_num) (by norm_num) s]
  simp [toContinuousMap_single]

/-- **Explicit circular filament solution**: for every $R > 0$ at period $L = 2\pi R$, the
translating circular vortex filament $\mathbf{x}^R(t) = \mathbf{x}^R_0 + (t/R) e_2$ is a
global periodic binormal flow solution with initial datum $\mathbf{x}^R_0$. -/
theorem isPeriodicBinormalSolution_circularEvolution (R : ℝ) (hR : 0 < R)
    [Fact (0 < 2 * π * R)] :
    IsPeriodicBinormalSolution (2 * π * R) (circularEvolution R) (circularProfile R 4) := by
  refine ⟨fun t _ ↦ isRealPeriodic_circularEvolution R t, circularEvolution_zero R, ?_, ?_, ?_⟩
  · have hcont : Continuous fun τ : ℝ ↦
        CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (circularEvolution R τ) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_circularEvolution_h2 R τ).continuousAt
    exact hcont.continuousOn
  · intro T hT
    refine ⟨‖circularProfile R 4‖ + (T / R) * ‖CircleSobolev.single (s := (4 : ℝ)) 0
        (ofRealE3 (e3Basis 2))‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hsmul : CircleSobolev.single (s := (4 : ℝ)) 0
        (((t / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2)) =
        (t / R) • CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 (e3Basis 2)) := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      rcases eq_or_ne n 0 with rfl | hn0 <;> simp [← Complex.coe_smul]
    dsimp only
    rw [circularEvolution_def]
    calc ‖circularProfile R 4 +
            CircleSobolev.single (s := (4 : ℝ)) 0 (((t / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2))‖
        ≤ ‖circularProfile R 4‖ +
            ‖CircleSobolev.single (s := (4 : ℝ)) 0
              (((t / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2))‖ :=
          norm_add_le _ _
      _ = ‖circularProfile R 4‖ + (t / R) *
            ‖CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 (e3Basis 2))‖ := by
          rw [hsmul, norm_smul, Real.norm_of_nonneg (div_nonneg ht.1 hR.le)]
      _ ≤ ‖circularProfile R 4‖ + (T / R) *
            ‖CircleSobolev.single (s := (4 : ℝ)) 0 (ofRealE3 (e3Basis 2))‖ := by
          gcongr; exact ht.2
  · intro t _
    rw [crossPeriodic_circularEvolution]
    exact hasDerivAt_circularEvolution_h2 R t

/-- **Sharpness 1 (general $\mathrm{O}(3) \setminus \mathrm{SO}(3)$ failure)**: any orthogonal
reflection $J \in \mathrm{O}(3)$ with $\det J = -1$ sends `circularEvolution R` to a curve
failing the periodic binormal flow equation. -/
theorem not_isPeriodicBinormalSolution_of_det_eq_neg_one (R : ℝ) (hR : 0 < R)
    [Fact (0 < 2 * π * R)] {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : J.det = -1) :
    ¬ IsPeriodicBinormalSolution (2 * π * R)
        (fun t ↦ matMulSobolevC3 J (circularEvolution R t))
        (matMulSobolevC3 J (circularProfile R 4)) := by
  intro hsol
  let v : CircleSobolev 2 E₃ :=
    matMulSobolevC3 J (CircleSobolev.single 0 (((1 / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2)))
  have hderiv_lhs : HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
        (matMulSobolevC3 J (circularEvolution R τ))) v 1 := by
    have h0 := clm_comp_hasDerivAt (matMulSobolevC3 J (s := 2))
      (hasDerivAt_circularEvolution_h2 R 1)
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by simp)
  have hderiv_rhs := hsol.hasDerivAt_h2 one_pos
  have hrhs_eq :
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (matMulSobolevC3 J (circularEvolution R 1)))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
            (matMulSobolevC3 J (circularEvolution R 1))) = -v := by
    have hcross := matMulSobolevC3_crossPeriodic_of_mem_orthogonalGroup (s := 2)
      (by norm_num : (1 / 2 : ℝ) < 2) hJ
      (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
        (circularEvolution R 1))
      (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (circularEvolution R 1))
    rw [crossPeriodic_circularEvolution, hdet, Complex.ofReal_neg, Complex.ofReal_one] at hcross
    have hmul := congrArg (fun z : CircleSobolev 2 E₃ ↦ (-1 : ℂ) • z) hcross
    simp only [smul_smul, mul_neg, mul_one, neg_neg, one_smul] at hmul
    simpa [v, derivative_matMulSobolevC3, derivIter_matMulSobolevC3] using hmul.symm
  rw [hrhs_eq] at hderiv_rhs
  have hv_eq : v = -v := hderiv_lhs.unique hderiv_rhs
  have hv0 : v = 0 := by
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hv_eq
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖v‖ = 1 / R := by
    dsimp [v]
    rw [norm_matMulSobolevC3_of_mem_orthogonalGroup hJ, norm_single, norm_smul]
    simp [abs_of_pos hR, weight_def]
  rw [hv0, norm_zero] at hnorm
  exact (one_div_pos.mpr hR).ne hnorm

/-- **Sharpness 1 ($\mathrm{O}(3) \setminus \mathrm{SO}(3)$ reflection witness)**: the reflection
$J = \mathrm{diag}(1, 1, -1) \in \mathrm{O}(3) \setminus \mathrm{SO}(3)$ sends
`circularEvolution R` to a curve failing the periodic binormal flow equation. -/
theorem not_isPeriodicBinormalSolution_reflection_circularEvolution (R : ℝ) (hR : 0 < R)
    [Fact (0 < 2 * π * R)] :
    ¬ IsPeriodicBinormalSolution (2 * π * R)
        (fun t ↦ matMulSobolevC3 (Matrix.diagonal ![1, 1, (-1 : ℝ)]) (circularEvolution R t))
        (matMulSobolevC3 (Matrix.diagonal ![1, 1, (-1 : ℝ)]) (circularProfile R 4)) := by
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, (-1 : ℝ)]
  have hJ : J ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    dsimp [J]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdet : J.det = -1 := by
    dsimp [J]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  exact not_isPeriodicBinormalSolution_of_det_eq_neg_one R hR hJ hdet

/-- **Sharpness 2 (constant curves fail arclength)**: any constant curve in
$H^4(\mathbb{T}_L, \mathbb{R}^3)$ fails the unit-speed arclength condition. -/
theorem not_isArclengthPeriodicCurve_single_zero (L : ℝ) [Fact (0 < L)] (c : R₃) :
    ¬ IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4)
        (CircleSobolev.single 0 (ofRealE3 c)) := by
  intro harc
  have h0 := (isArclengthPeriodicCurve_iff L (by norm_num : (3 / 2 : ℝ) < 4) _).mp harc 0
  have hder : CircleSobolev.derivative L (by linarith : (4 - 1 : ℝ) + 1 ≤ 4)
      (CircleSobolev.single 0 (ofRealE3 c)) = 0 := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]
  simp [hder] at h0

/-- **Sharpness 2 (scaled circle fails arclength)**: $2\,\mathbf{x}^R_0$ fails the unit-speed
arclength condition at every radius $R > 0$. -/
theorem not_isArclengthPeriodicCurve_two_smul_circularProfile (R : ℝ) (hR : 0 < R)
    [Fact (0 < 2 * π * R)] :
    ¬ IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4)
        ((2 : ℂ) • circularProfile R 4) := by
  intro harc
  have hsum := hasSum_arclength_coeff (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) harc
  have hfin : ∀ n : ℤ, n ∉ ({-1, 1} : Finset ℤ) →
      (2 * π * (n : ℝ) / (2 * π * R)) ^ 2 *
        ‖((2 : ℂ) • circularProfile R 4).coeff n‖ ^ 2 = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2]
  have hpiR : 2 * π / (2 * π * R) = 1 / R := by field_simp [Real.pi_ne_zero, hR.ne']
  have hval1 : ‖circularVecC1 R‖ ^ 2 = R ^ 2 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [circularVecC1_apply]
    ring_nf
    rw [sq_abs]
  have hsum_val := hsum.tsum_eq
  rw [tsum_eq_sum hfin, Finset.sum_pair (by norm_num)] at hsum_val
  simp only [coeff_smul, Pi.smul_apply, coeff_circularProfile,
    show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, norm_smul, Complex.norm_ofNat, norm_conjVec3,
    Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_div, neg_sq, hpiR] at hsum_val
  simp only [mul_pow, hval1] at hsum_val
  have h4 : (4 : ℝ) = 1 := by
    calc (4 : ℝ) = (1 / R) ^ 2 * (2 ^ 2 * (R ^ 2 / 2)) +
          (1 / R) ^ 2 * (2 ^ 2 * (R ^ 2 / 2)) := by field_simp [hR.ne']; ring
      _ = 1 := hsum_val
  norm_num at h4

/-- **Sharpness 2 (scaled circular evolution fails binormal flow)**:
$2\,\mathbf{x}^R(t) = 2\,\mathbf{x}^R_0 + (2t/R) e_2$ fails the periodic binormal flow
equation at every radius $R > 0$. -/
theorem not_isPeriodicBinormalSolution_two_smul_circularEvolution (R : ℝ) (hR : 0 < R)
    [Fact (0 < 2 * π * R)] :
    ¬ IsPeriodicBinormalSolution (2 * π * R)
        (fun t ↦ (2 : ℂ) • circularEvolution R t) ((2 : ℂ) • circularProfile R 4) := by
  intro hsol
  let v : CircleSobolev 2 E₃ :=
    CircleSobolev.single 0 (((1 / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2))
  have hderiv_lhs : HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
        ((2 : ℂ) • circularEvolution R τ)) ((2 : ℂ) • v) 1 := by
    let S2 : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 2 E₃ := (2 : ℂ) • ContinuousLinearMap.id ℂ _
    have h0 := clm_comp_hasDerivAt S2 (hasDerivAt_circularEvolution_h2 R 1)
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by simp [S2])
  have hderiv_rhs := hsol.hasDerivAt_h2 one_pos
  have hrhs_eq :
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            ((2 : ℂ) • circularEvolution R 1))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
            ((2 : ℂ) • circularEvolution R 1)) = (4 : ℂ) • v := by
    have h1 : CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
          ((2 : ℂ) • circularEvolution R 1) =
        (2 : ℂ) • CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
          (circularEvolution R 1) :=
      map_smul _ _ _
    have h2 : derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
          ((2 : ℂ) • circularEvolution R 1) =
        (2 : ℂ) • derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
          (circularEvolution R 1) :=
      map_smul _ _ _
    rw [h1, h2, map_smul, map_smul, smul_apply, crossPeriodic_circularEvolution, smul_smul,
      show (2 : ℂ) * 2 = 4 by norm_num]
  rw [hrhs_eq] at hderiv_rhs
  have hv_eq : (2 : ℂ) • v = (4 : ℂ) • v := hderiv_lhs.unique hderiv_rhs
  have hv0 : v = 0 := by
    have hsub : (2 : ℂ) • v = 0 := by
      calc (2 : ℂ) • v = (4 : ℂ) • v - (2 : ℂ) • v := by
            rw [← sub_smul, show (4 : ℂ) - 2 = 2 by norm_num]
        _ = (2 : ℂ) • v - (2 : ℂ) • v := by rw [← hv_eq]
        _ = 0 := sub_self _
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  have hnorm : ‖v‖ = 1 / R := by
    dsimp [v]
    rw [norm_single, norm_smul]
    simp [abs_of_pos hR, weight_def]
  rw [hv0, norm_zero] at hnorm
  exact (one_div_pos.mpr hR).ne hnorm

end EquivarianceAndSharpness

end VortexFilament

end
