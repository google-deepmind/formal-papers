module

public import PaperLib.Analysis.ODE.DelayStability
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral Stability of Synchronized Delay-Coupled Phase Oscillators

This module develops spectral linear stability theory for all-to-all delay-coupled phase
oscillator networks on a finite index set `ι` and for symmetric two-oscillator delay networks with
self-delay, building on the retarded linear time-invariant framework in
`PaperLib.Analysis.ODE.DelayStability`:

1. **Earl–Strogatz network and linearization**: `PaperLib.Dynamics.earlStrogatzRHS`,
   `PaperLib.Dynamics.earlStrogatz_inPhase_iff`, `PaperLib.Dynamics.earlStrogatzLinA`,
   `PaperLib.Dynamics.earlStrogatzLinB`, and the directional linearization
   `PaperLib.Dynamics.hasDerivAt_earlStrogatzRHS_inPhase`.
2. **Spectral synchronization stability**: `PaperLib.Dynamics.IsDelaySyncSpectrallyStable`
   (modulo uniform phase shift) and `PaperLib.Dynamics.IsEarlStrogatzSpectrallyStable`.
3. **Scalar transcendental root localization**:
   `PaperLib.Dynamics.re_neg_of_eq_mul_exp_neg_sub_one` and
   `PaperLib.Dynamics.re_neg_of_add_sub_mul_exp_neg_eq_zero`.
4. **Earl–Strogatz theorem** (Earl and Strogatz, *Phys. Rev. E* 67, 036204, 2003):
   `PaperLib.Dynamics.isEarlStrogatzSpectrallyStable_iff` ($\mathrm{card}(\iota) \ge 2$,
   $\tau > 0$).
5. **Symmetric two-oscillator self-delay systems**: `PaperLib.Dynamics.symmTwoOscLinA`,
   `PaperLib.Dynamics.symmTwoOscLinB`,
   `PaperLib.Dynamics.symmTwoOsc_delayCharMatrix_mulVec_zero_iff`, and
   `PaperLib.Dynamics.isDelaySyncSpectrallyStable_symmTwoOsc_of_le`.
6. **Sharpness examples**: private two-oscillator sinusoidal stability and instability examples
   confirming non-vacuity and sharpness of the sign condition $K f'(-\Omega \tau) > 0$.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Dynamics.earlStrogatzRHS`, `PaperLib.Dynamics.earlStrogatz_inPhase_iff`,
  `PaperLib.Dynamics.earlStrogatzLinA`, `PaperLib.Dynamics.earlStrogatzLinB`,
  `PaperLib.Dynamics.hasDerivAt_earlStrogatzRHS_inPhase`.
* `PaperLib.Dynamics.IsDelaySyncSpectrallyStable`,
  `PaperLib.Dynamics.IsEarlStrogatzSpectrallyStable`.
* `PaperLib.Dynamics.re_neg_of_eq_mul_exp_neg_sub_one`,
  `PaperLib.Dynamics.re_neg_of_add_sub_mul_exp_neg_eq_zero`,
  `PaperLib.Dynamics.isEarlStrogatzSpectrallyStable_iff`.
* `PaperLib.Dynamics.symmTwoOscLinA`, `PaperLib.Dynamics.symmTwoOscLinB`,
  `PaperLib.Dynamics.symmTwoOsc_delayCharMatrix_mulVec_zero_iff`,
  `PaperLib.Dynamics.isDelaySyncSpectrallyStable_symmTwoOsc_of_le`.

## References

* Nizar Malangadan, Gaurav Raina, Debayani Ghosh, *Synchronisation in TCP networks with
  Drop-Tail Queues*, arXiv:2303.10220 (2023) (source licensed under CC0 1.0).
-/

public noncomputable section

open Complex Matrix ODE

namespace PaperLib.Dynamics

section EarlStrogatzNetwork

/-- The right-hand side of the all-to-all delay-coupled phase oscillator network
$\dot{\theta}_m(t) = \omega + \frac{K}{|ι|} \sum_{j \in ι} f(\theta_j(t - \tau) - \theta_m(t))$.
-/
def earlStrogatzRHS {ι : Type*} [Fintype ι] (ω K τ : ℝ) (f : ℝ → ℝ)
    (θ : ι → ℝ → ℝ) (m : ι) (t : ℝ) : ℝ :=
  ω + (K / (Fintype.card ι : ℝ)) * ∑ j : ι, f (θ j (t - τ) - θ m t)

/-- Definitional unfolding of `PaperLib.Dynamics.earlStrogatzRHS`. -/
theorem earlStrogatzRHS_def {ι : Type*} [Fintype ι] (ω K τ : ℝ) (f : ℝ → ℝ)
    (θ : ι → ℝ → ℝ) (m : ι) (t : ℝ) :
    earlStrogatzRHS ω K τ f θ m t =
      ω + (K / (Fintype.card ι : ℝ)) * ∑ j : ι, f (θ j (t - τ) - θ m t) := by
  rfl

/-- Evaluation lemma for `PaperLib.Dynamics.earlStrogatzRHS`. -/
@[simp]
theorem earlStrogatzRHS_apply {ι : Type*} [Fintype ι] (ω K τ : ℝ) (f : ℝ → ℝ)
    (θ : ι → ℝ → ℝ) (m : ι) (t : ℝ) :
    earlStrogatzRHS ω K τ f θ m t =
      ω + (K / (Fintype.card ι : ℝ)) * ∑ j : ι, f (θ j (t - τ) - θ m t) := by
  rfl

/-- In-phase frequency-locking criterion: the uniform synchronized rotation $\theta_m(t) = \Omega t$
satisfies the Earl–Strogatz delay equation at oscillator `m` and time `t` if and only if
$\Omega = \omega + K f(-\Omega \tau)$. -/
theorem earlStrogatz_inPhase_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (ω K τ Ω : ℝ) (f : ℝ → ℝ) (m : ι) (t : ℝ) :
    HasDerivAt (fun s ↦ Ω * s)
        (earlStrogatzRHS ω K τ f (fun _ s ↦ Ω * s) m t) t ↔
      Ω = ω + K * f (-Ω * τ) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrhs : earlStrogatzRHS ω K τ f (fun _ s ↦ Ω * s) m t = ω + K * f (-Ω * τ) := by
    rw [earlStrogatzRHS_def]
    have harg : Ω * (t - τ) - Ω * t = -Ω * τ := by ring
    simp only [harg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
  have hlin : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul Ω
  rw [hrhs]
  constructor
  · intro h
    exact hlin.unique h
  · intro h
    rw [← h]
    exact hlin

/-- Instantaneous linearization matrix $A = -K f'(-\Omega \tau) I$ of the Earl–Strogatz network
around the in-phase state $\theta_m(t) = \Omega t$. -/
def earlStrogatzLinA {ι : Type*} [DecidableEq ι] (K Ω τ : ℝ) (f : ℝ → ℝ) : Matrix ι ι ℝ :=
  -(K * deriv f (-Ω * τ)) • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `PaperLib.Dynamics.earlStrogatzLinA`. -/
theorem earlStrogatzLinA_def {ι : Type*} [DecidableEq ι] (K Ω τ : ℝ) (f : ℝ → ℝ) :
    earlStrogatzLinA (ι := ι) K Ω τ f = -(K * deriv f (-Ω * τ)) • (1 : Matrix ι ι ℝ) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.earlStrogatzLinA`. -/
@[simp]
theorem earlStrogatzLinA_apply {ι : Type*} [DecidableEq ι] (K Ω τ : ℝ) (f : ℝ → ℝ) (i j : ι) :
    earlStrogatzLinA K Ω τ f i j = if i = j then -(K * deriv f (-Ω * τ)) else 0 := by
  rw [earlStrogatzLinA_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Delayed linearization matrix $B = \frac{K f'(-\Omega \tau)}{|ι|} J$ of the Earl–Strogatz
network around the in-phase state $\theta_m(t) = \Omega t$, where $J$ is the all-ones matrix. -/
def earlStrogatzLinB {ι : Type*} [Fintype ι] (K Ω τ : ℝ) (f : ℝ → ℝ) : Matrix ι ι ℝ :=
  ((K * deriv f (-Ω * τ)) / (Fintype.card ι : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional unfolding of `PaperLib.Dynamics.earlStrogatzLinB`. -/
theorem earlStrogatzLinB_def {ι : Type*} [Fintype ι] (K Ω τ : ℝ) (f : ℝ → ℝ) :
    earlStrogatzLinB (ι := ι) K Ω τ f =
      ((K * deriv f (-Ω * τ)) / (Fintype.card ι : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.earlStrogatzLinB`. -/
@[simp]
theorem earlStrogatzLinB_apply {ι : Type*} [Fintype ι] (K Ω τ : ℝ) (f : ℝ → ℝ) (i j : ι) :
    earlStrogatzLinB K Ω τ f i j = K * deriv f (-Ω * τ) / (Fintype.card ι : ℝ) := by
  rw [earlStrogatzLinB_def]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]

/-- Directional linearization of `PaperLib.Dynamics.earlStrogatzRHS` around the in-phase
trajectory $\theta_j(s) = \Omega s$: differentiating in the perturbation amplitude $\varepsilon$
at $\varepsilon = 0$ yields the retarded LTI vector field `ODE.ltiDelayField` associated with
`PaperLib.Dynamics.earlStrogatzLinA` and `PaperLib.Dynamics.earlStrogatzLinB`. -/
theorem hasDerivAt_earlStrogatzRHS_inPhase {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ω K τ Ω : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (-Ω * τ))
    (η : ι → ℝ → ℝ) (m : ι) (t : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ earlStrogatzRHS ω K τ f (fun j s ↦ Ω * s + ε * η j s) m t)
      (ODE.ltiDelayField (earlStrogatzLinA K Ω τ f) (earlStrogatzLinB K Ω τ f) τ
        (fun s j ↦ η j (t + s)) m) 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ j : ι, HasDerivAt
      (fun ε : ℝ ↦ f ((Ω * (t - τ) + ε * η j (t - τ)) - (Ω * t + ε * η m t)))
      (deriv f (-Ω * τ) * (η j (t - τ) - η m t)) 0 := by
    intro j
    have hlin : HasDerivAt
        (fun ε : ℝ ↦ (Ω * (t - τ) + ε * η j (t - τ)) - (Ω * t + ε * η m t))
        (η j (t - τ) - η m t) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ Ω * (t - τ) + ε * η j (t - τ)) (η j (t - τ)) 0 := by
        simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (η j (t - τ))).const_add
          (Ω * (t - τ))
      have h2 : HasDerivAt (fun ε : ℝ ↦ Ω * t + ε * η m t) (η m t) 0 := by
        simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (η m t)).const_add (Ω * t)
      exact h1.sub h2
    have hval : (Ω * (t - τ) + 0 * η j (t - τ)) - (Ω * t + 0 * η m t) = -Ω * τ := by ring
    have hf0 : HasDerivAt f (deriv f (-Ω * τ))
        ((Ω * (t - τ) + 0 * η j (t - τ)) - (Ω * t + 0 * η m t)) := by
      rw [hval]
      exact hf.hasDerivAt
    exact hf0.comp 0 hlin
  have hsum : HasDerivAt
      (fun ε : ℝ ↦ ∑ j : ι, f ((Ω * (t - τ) + ε * η j (t - τ)) - (Ω * t + ε * η m t)))
      (∑ j : ι, deriv f (-Ω * τ) * (η j (t - τ) - η m t)) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hfull : HasDerivAt
      (fun ε : ℝ ↦ earlStrogatzRHS ω K τ f (fun j s ↦ Ω * s + ε * η j s) m t)
      ((K / (Fintype.card ι : ℝ)) *
        ∑ j : ι, deriv f (-Ω * τ) * (η j (t - τ) - η m t)) 0 := by
    simpa [earlStrogatzRHS_def] using (hsum.const_mul (K / (Fintype.card ι : ℝ))).const_add ω
  convert hfull using 1
  rw [ODE.ltiDelayField_apply, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  simp only [earlStrogatzLinA_apply, earlStrogatzLinB_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, add_zero, sub_eq_add_neg]
  have hsub : ∑ j : ι, deriv f (-Ω * τ) * (η j (t + -τ) + -η m t) =
      deriv f (-Ω * τ) * (∑ j : ι, η j (t + -τ)) -
        deriv f (-Ω * τ) * ((Fintype.card ι : ℝ) * η m t) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_neg, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsub, ← Finset.mul_sum]
  field_simp [hcard]
  ring

end EarlStrogatzNetwork

section SpectralStabilityDefs

/-- Spectral linear stability modulo uniform phase shift for a retarded LTI system
$\dot{x}(t) = A x(t) + B x(t - \tau)$: every characteristic mode $(z, v)$ with $v \neq 0$ and
`ODE.delayCharMatrix A B τ z *ᵥ v = 0`, other than the uniform phase-shift mode
($z = 0$ and $v$ constant across coordinates), lies in the open left half-plane
$\mathrm{Re}(z) < 0$. -/
def IsDelaySyncSpectrallyStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (τ : ℝ) : Prop :=
  ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → ODE.delayCharMatrix A B τ z *ᵥ v = 0 →
    ¬ (z = 0 ∧ ∀ i j : ι, v i = v j) → z.re < 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsDelaySyncSpectrallyStable`. -/
theorem isDelaySyncSpectrallyStable_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (τ : ℝ) :
    IsDelaySyncSpectrallyStable A B τ =
      (∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → ODE.delayCharMatrix A B τ z *ᵥ v = 0 →
        ¬ (z = 0 ∧ ∀ i j : ι, v i = v j) → z.re < 0) := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsDelaySyncSpectrallyStable`. -/
theorem isDelaySyncSpectrallyStable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (τ : ℝ) :
    IsDelaySyncSpectrallyStable A B τ ↔
      ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → ODE.delayCharMatrix A B τ z *ᵥ v = 0 →
        ¬ (z = 0 ∧ ∀ i j : ι, v i = v j) → z.re < 0 := by
  rfl

/-- Spectral synchronization stability of the in-phase state $\theta_m(t) = \Omega t$ in the
Earl–Strogatz delay-coupled oscillator network on index set `ι`. -/
def IsEarlStrogatzSpectrallyStable (ι : Type*) [Fintype ι] [DecidableEq ι]
    (K Ω τ : ℝ) (f : ℝ → ℝ) : Prop :=
  IsDelaySyncSpectrallyStable (earlStrogatzLinA (ι := ι) K Ω τ f)
    (earlStrogatzLinB (ι := ι) K Ω τ f) τ

/-- Definitional unfolding of `PaperLib.Dynamics.IsEarlStrogatzSpectrallyStable`. -/
theorem isEarlStrogatzSpectrallyStable_def (ι : Type*) [Fintype ι] [DecidableEq ι]
    (K Ω τ : ℝ) (f : ℝ → ℝ) :
    IsEarlStrogatzSpectrallyStable ι K Ω τ f =
      IsDelaySyncSpectrallyStable (earlStrogatzLinA (ι := ι) K Ω τ f)
        (earlStrogatzLinB (ι := ι) K Ω τ f) τ := by
  rfl

end SpectralStabilityDefs

section ScalarCharacteristicRoots

private lemma eq_zero_of_norm_add_ofReal_le {α : ℝ} {z : ℂ} (hα : 0 < α) (hre : 0 ≤ z.re)
    (hnorm : ‖z + (α : ℂ)‖ ≤ α) : z = 0 := by
  have hsq : ‖z + (α : ℂ)‖ ^ 2 ≤ α ^ 2 := by
    nlinarith [norm_nonneg (z + (α : ℂ))]
  have hnsq : ‖z + (α : ℂ)‖ ^ 2 = (z.re + α) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    ring
  rw [hnsq] at hsq
  have hre0 : z.re = 0 := by nlinarith [sq_nonneg z.im]
  have him0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hre0 him0

private lemma norm_exp_neg_mul_ofReal_le_one {τ : ℝ} {z : ℂ} (hτ : 0 < τ) (hre : 0 ≤ z.re) :
    ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre_exp : (-z * (τ : ℂ)).re = -z.re * τ := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre_exp]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hre) hτ.le)

/-- Every nonzero root $z \in \mathbb{C}$ of the scalar transcendental equation
$z = \alpha (e^{-z \tau} - 1)$ with $\alpha > 0$ and $\tau > 0$ lies strictly in the open left
half-plane $\mathrm{Re}(z) < 0$. -/
theorem re_neg_of_eq_mul_exp_neg_sub_one {α τ : ℝ} {z : ℂ} (hα : 0 < α) (hτ : 0 < τ)
    (hz0 : z ≠ 0) (heq : z = (α : ℂ) * (Complex.exp (-z * (τ : ℂ)) - 1)) :
    z.re < 0 := by
  by_contra hre
  push Not at hre
  have hadd : z + (α : ℂ) = (α : ℂ) * Complex.exp (-z * (τ : ℂ)) := by linear_combination heq
  have hnorm : ‖z + (α : ℂ)‖ ≤ α := by
    rw [hadd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
    nlinarith [norm_exp_neg_mul_ofReal_le_one hτ hre]
  exact hz0 (eq_zero_of_norm_add_ofReal_le hα hre hnorm)

/-- Every root $z \in \mathbb{C}$ of $z + \alpha - c e^{-z \tau} = 0$ with $\tau > 0$,
$\alpha > 0$, $|c| \le \alpha$, and $c < \alpha$ lies strictly in the open left half-plane
$\mathrm{Re}(z) < 0$. -/
theorem re_neg_of_add_sub_mul_exp_neg_eq_zero {α c τ : ℝ} {z : ℂ} (hτ : 0 < τ)
    (hα : 0 < α) (hc_abs : |c| ≤ α) (hc_lt : c < α)
    (heq : z + (α : ℂ) - (c : ℂ) * Complex.exp (-z * (τ : ℂ)) = 0) :
    z.re < 0 := by
  by_contra hre
  push Not at hre
  have hadd : z + (α : ℂ) = (c : ℂ) * Complex.exp (-z * (τ : ℂ)) := by linear_combination heq
  have hnorm : ‖z + (α : ℂ)‖ ≤ α := by
    rw [hadd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : |c| * ‖Complex.exp (-z * (τ : ℂ))‖ ≤ |c| := by
      nlinarith [abs_nonneg c, norm_exp_neg_mul_ofReal_le_one hτ hre]
    exact hle1.trans hc_abs
  have hz0 : z = 0 := eq_zero_of_norm_add_ofReal_le hα hre hnorm
  rw [hz0] at heq
  simp only [zero_add, neg_zero, zero_mul, Complex.exp_zero, mul_one] at heq
  have hαc : α - c = 0 :=
    Complex.ofReal_eq_zero.mp (by simpa [Complex.ofReal_sub] using heq)
  linarith

end ScalarCharacteristicRoots

section EarlStrogatzTheorem

private lemma earlStrogatz_delayCharMatrix_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Ω τ : ℝ) (f : ℝ → ℝ) (z : ℂ) (v : ι → ℂ) (m : ι) :
    (ODE.delayCharMatrix (earlStrogatzLinA K Ω τ f) (earlStrogatzLinB K Ω τ f) τ z *ᵥ v) m =
      -((K * deriv f (-Ω * τ) : ℝ) : ℂ) * v m +
        Complex.exp (-z * (τ : ℂ)) *
          (((K * deriv f (-Ω * τ) : ℝ) : ℂ) / (Fintype.card ι : ℂ)) * (∑ j : ι, v j) -
        z * v m := by
  rw [ODE.delayCharMatrix_def, Matrix.mulVec, dotProduct]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.one_apply, earlStrogatzLinA_apply, earlStrogatzLinB_apply, smul_eq_mul,
    Complex.coe_algebraMap, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ j : ι, (((if m = j then -(K * deriv f (-Ω * τ)) else 0 : ℝ) : ℂ) * v j) =
      -((K * deriv f (-Ω * τ) : ℝ) : ℂ) * v m := by
    have h1 : ∀ j : ι, (((if m = j then -(K * deriv f (-Ω * τ)) else 0 : ℝ) : ℂ) * v j) =
        if m = j then -((K * deriv f (-Ω * τ) : ℝ) : ℂ) * v j else 0 := by
      intro j
      split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hI : ∑ j : ι, z * (if m = j then (1 : ℂ) else 0) * v j = z * v m := by
    have h1 : ∀ j : ι, z * (if m = j then (1 : ℂ) else 0) * v j =
        if m = j then z * v j else 0 := by
      intro j
      split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hB : ∑ j : ι, Complex.exp (-z * (τ : ℂ)) *
        ((K * deriv f (-Ω * τ) / (Fintype.card ι : ℝ) : ℝ) : ℂ) * v j =
      Complex.exp (-z * (τ : ℂ)) *
        (((K * deriv f (-Ω * τ) : ℝ) : ℂ) / (Fintype.card ι : ℂ)) * ∑ j : ι, v j := by
    rw [← Finset.mul_sum]
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  rw [hA, hB, hI]

/-- **Earl–Strogatz synchronization stability theorem** (Earl and Strogatz, 2003):
for an all-to-all delay-coupled phase oscillator network of at least two oscillators with positive
delay $\tau > 0$, the in-phase state $\theta_m(t) = \Omega t$ is spectrally synchronization-stable
modulo uniform phase shift if and only if $K f'(-\Omega \tau) > 0$. -/
theorem isEarlStrogatzSpectrallyStable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {K Ω τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} :
    IsEarlStrogatzSpectrallyStable ι K Ω τ f ↔ 0 < K * deriv f (-Ω * τ) := by
  set α : ℝ := K * deriv f (-Ω * τ) with hα_def
  have hN_ne : (Fintype.card ι : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hstab
    rw [isEarlStrogatzSpectrallyStable_def, isDelaySyncSpectrallyStable_iff] at hstab
    have hlt : 1 < Fintype.card ι := by omega
    obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hlt
    let v : ι → ℂ := fun j ↦ if j = i₀ then 1 else if j = i₁ then -1 else 0
    have hvi₀ : v i₀ = 1 := by simp [v]
    have hvi₁ : v i₁ = -1 := by simp [v, hne.symm]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : v i₀ = 0 := congr_fun hv0 i₀
      rw [hvi₀] at h0
      exact one_ne_zero h0
    have hsum_v : ∑ j : ι, v j = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hvi₀]
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
      rw [← Finset.add_sum_erase _ _ hi₁_mem, hvi₁]
      have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase i₁, v x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [v, hx0, hx1]
      rw [hrest]
      ring
    have hchar : ODE.delayCharMatrix (earlStrogatzLinA K Ω τ f) (earlStrogatzLinB K Ω τ f) τ
        (-(α : ℂ)) *ᵥ v = 0 := by
      ext m
      rw [earlStrogatz_delayCharMatrix_mulVec_apply, hsum_v]
      simp [hα_def]
    have hnt : ¬ (-(α : ℂ) = 0 ∧ ∀ i j : ι, v i = v j) := by
      rintro ⟨_, hconst⟩
      have heq := hconst i₀ i₁
      rw [hvi₀, hvi₁] at heq
      norm_num at heq
    have hre : (-(α : ℂ)).re < 0 := hstab (-(α : ℂ)) v hv_ne hchar hnt
    simp only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero] at hre
    exact hre
  · intro hα
    rw [isEarlStrogatzSpectrallyStable_def, isDelaySyncSpectrallyStable_iff]
    intro z v hv hchar hnt
    have hrow : ∀ m : ι, (z + (α : ℂ)) * v m =
        Complex.exp (-z * (τ : ℂ)) * ((α : ℂ) / (Fintype.card ι : ℂ)) * (∑ j : ι, v j) := by
      intro m
      have hm := congr_fun hchar m
      rw [earlStrogatz_delayCharMatrix_mulVec_apply] at hm
      simp only [Pi.zero_apply] at hm
      linear_combination -hm
    by_cases hS : ∑ j : ι, v j = 0
    · obtain ⟨m, hvm⟩ := Function.ne_iff.mp hv
      have hm := hrow m
      rw [hS, mul_zero] at hm
      have hza : z + (α : ℂ) = 0 := (mul_eq_zero.mp hm).resolve_right hvm
      have hz : z = -(α : ℂ) := by linear_combination hza
      rw [hz]
      simp only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
      exact hα
    · have hsum_eq : (z + (α : ℂ)) * (∑ j : ι, v j) =
          Complex.exp (-z * (τ : ℂ)) * (α : ℂ) * (∑ j : ι, v j) := by
        have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun m _ ↦ hrow m
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        rw [h]
        field_simp [hN_ne]
      have hza : z + (α : ℂ) = Complex.exp (-z * (τ : ℂ)) * (α : ℂ) :=
        mul_right_cancel₀ hS hsum_eq
      have heq : z = (α : ℂ) * (Complex.exp (-z * (τ : ℂ)) - 1) := by
        linear_combination hza
      by_cases hz0 : z = 0
      · exfalso
        apply hnt
        refine ⟨hz0, fun i j ↦ ?_⟩
        have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
        have hi := hrow i
        have hj := hrow j
        rw [hz0, zero_add] at hi hj
        exact mul_left_cancel₀ hαc (hi.trans hj.symm)
      · exact re_neg_of_eq_mul_exp_neg_sub_one hα hτ hz0 heq

end EarlStrogatzTheorem

section SymmetricTwoOscillator

/-- Instantaneous linearization matrix $-(a + c) I_2$ for a symmetric two-oscillator delayed
network with mutual coupling slope $a$ and self-delay slope $c$. -/
def symmTwoOscLinA (a c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(a + c) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `PaperLib.Dynamics.symmTwoOscLinA`. -/
theorem symmTwoOscLinA_def (a c : ℝ) :
    symmTwoOscLinA a c = -(a + c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.symmTwoOscLinA`. -/
@[simp]
theorem symmTwoOscLinA_apply (a c : ℝ) (i j : Fin 2) :
    symmTwoOscLinA a c i j = if i = j then -(a + c) else 0 := by
  rw [symmTwoOscLinA_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Delayed linearization matrix $\begin{pmatrix} a/2 + c & a/2 \\ a/2 & a/2 + c \end{pmatrix}$
for a symmetric two-oscillator delayed network with mutual coupling slope $a$ and self-delay slope
$c$. -/
def symmTwoOscLinB (a c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a / 2 + c, a / 2], ![a / 2, a / 2 + c]]

/-- Definitional unfolding of `PaperLib.Dynamics.symmTwoOscLinB`. -/
theorem symmTwoOscLinB_def (a c : ℝ) :
    symmTwoOscLinB a c = Matrix.of ![![a / 2 + c, a / 2], ![a / 2, a / 2 + c]] := by
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.symmTwoOscLinB`. -/
@[simp]
theorem symmTwoOscLinB_apply (a c : ℝ) (i j : Fin 2) :
    symmTwoOscLinB a c i j = if i = j then a / 2 + c else a / 2 := by
  rw [symmTwoOscLinB_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Sum/difference modal decoupling of the characteristic matrix for the symmetric two-oscillator
delayed system with self-delay. -/
theorem symmTwoOsc_delayCharMatrix_mulVec_zero_iff (a c τ : ℝ) (z : ℂ) (v : Fin 2 → ℂ) :
    ODE.delayCharMatrix (symmTwoOscLinA a c) (symmTwoOscLinB a c) τ z *ᵥ v = 0 ↔
      (z - ((a + c : ℝ) : ℂ) * (Complex.exp (-z * (τ : ℂ)) - 1)) * (v 0 + v 1) = 0 ∧
      (z + ((a + c : ℝ) : ℂ) - (c : ℂ) * Complex.exp (-z * (τ : ℂ))) * (v 0 - v 1) = 0 := by
  have hr0 : (ODE.delayCharMatrix (symmTwoOscLinA a c) (symmTwoOscLinB a c) τ z *ᵥ v) 0 =
      (-((a + c : ℝ) : ℂ) - z) * v 0 + Complex.exp (-z * (τ : ℂ)) *
        ((((a / 2 + c : ℝ) : ℂ) * v 0) + ((a / 2 : ℝ) : ℂ) * v 1) := by
    rw [ODE.delayCharMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, symmTwoOscLinA_apply, symmTwoOscLinB_apply, smul_eq_mul,
      Complex.coe_algebraMap]
    norm_num
    ring
  have hr1 : (ODE.delayCharMatrix (symmTwoOscLinA a c) (symmTwoOscLinB a c) τ z *ᵥ v) 1 =
      (-((a + c : ℝ) : ℂ) - z) * v 1 + Complex.exp (-z * (τ : ℂ)) *
        (((a / 2 : ℝ) : ℂ) * v 0 + (((a / 2 + c : ℝ) : ℂ) * v 1)) := by
    rw [ODE.delayCharMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, symmTwoOscLinA_apply, symmTwoOscLinB_apply, smul_eq_mul,
      Complex.coe_algebraMap]
    norm_num
    ring
  set r0 := (ODE.delayCharMatrix (symmTwoOscLinA a c) (symmTwoOscLinB a c) τ z *ᵥ v) 0
  set r1 := (ODE.delayCharMatrix (symmTwoOscLinA a c) (symmTwoOscLinB a c) τ z *ᵥ v) 1
  have hsum : r0 + r1 =
      -(z - ((a + c : ℝ) : ℂ) * (Complex.exp (-z * (τ : ℂ)) - 1)) * (v 0 + v 1) := by
    rw [hr0, hr1]
    push_cast
    ring
  have hdiff : r0 - r1 =
      -(z + ((a + c : ℝ) : ℂ) - (c : ℂ) * Complex.exp (-z * (τ : ℂ))) * (v 0 - v 1) := by
    rw [hr0, hr1]
    push_cast
    ring
  have hvec : ODE.delayCharMatrix (symmTwoOscLinA a c) (symmTwoOscLinB a c) τ z *ᵥ v = 0 ↔
      r0 = 0 ∧ r1 = 0 := by
    rw [funext_iff, Fin.forall_fin_two]
    rfl
  rw [hvec]
  constructor
  · rintro ⟨h0, h1⟩
    have hs : r0 + r1 = 0 := by rw [h0, h1, add_zero]
    have hd : r0 - r1 = 0 := by rw [h0, h1, sub_zero]
    rw [hsum] at hs
    rw [hdiff] at hd
    exact ⟨by linear_combination -hs, by linear_combination -hd⟩
  · rintro ⟨hs, hd⟩
    have h01 : r0 + r1 = 0 := by rw [hsum]; linear_combination -hs
    have h02 : r0 - r1 = 0 := by rw [hdiff]; linear_combination -hd
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    refine ⟨?_, ?_⟩
    · apply mul_left_cancel₀ h2
      linear_combination h01 + h02
    · apply mul_left_cancel₀ h2
      linear_combination h01 - h02

/-- Sufficient spectral stability criterion for the symmetric two-oscillator delayed system with
self-delay: if $\tau > 0$, $a + c > 0$, $|c| \le a + c$, and $a > 0$, then the system is
spectrally synchronization-stable modulo uniform phase shift. -/
theorem isDelaySyncSpectrallyStable_symmTwoOsc_of_le {a c τ : ℝ} (hτ : 0 < τ)
    (hα : 0 < a + c) (hc : |c| ≤ a + c) (ha : 0 < a) :
    IsDelaySyncSpectrallyStable (symmTwoOscLinA a c) (symmTwoOscLinB a c) τ := by
  rw [isDelaySyncSpectrallyStable_iff]
  intro z v hv hchar hnt
  obtain ⟨hsum, hdiff⟩ := (symmTwoOsc_delayCharMatrix_mulVec_zero_iff a c τ z v).mp hchar
  by_cases h01 : v 0 - v 1 = 0
  · have hv01 : v 0 = v 1 := sub_eq_zero.mp h01
    have hconst : ∀ i j : Fin 2, v i = v j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hv01]
    have hz0 : z ≠ 0 := fun hz ↦ hnt ⟨hz, hconst⟩
    have hvsum : v 0 + v 1 ≠ 0 := by
      intro hs
      have hv0 : v 0 = 0 := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        apply mul_left_cancel₀ h2
        linear_combination hs + h01
      have hv1 : v 1 = 0 := hv01.symm.trans hv0
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    have hroot : z - ((a + c : ℝ) : ℂ) * (Complex.exp (-z * (τ : ℂ)) - 1) = 0 :=
      (mul_eq_zero.mp hsum).resolve_right hvsum
    exact re_neg_of_eq_mul_exp_neg_sub_one hα hτ hz0 (sub_eq_zero.mp hroot)
  · have hroot : z + ((a + c : ℝ) : ℂ) - (c : ℂ) * Complex.exp (-z * (τ : ℂ)) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right h01
    exact re_neg_of_add_sub_mul_exp_neg_eq_zero hτ hα hc (by linarith) hroot

end SymmetricTwoOscillator

section Examples

/-- Concrete stable Earl–Strogatz example on `Fin 2`: with $K = -2$, $\Omega = \pi$, $\tau = 1$,
and $f = \sin$, we have $K f'(-\Omega \tau) = (-2)\cos(-\pi) = 2 > 0$. -/
private theorem isEarlStrogatzSpectrallyStable_fin2_sin_stable_example :
    IsEarlStrogatzSpectrallyStable (Fin 2) (-2) Real.pi 1 Real.sin := by
  rw [isEarlStrogatzSpectrallyStable_iff (by norm_num) one_pos]
  rw [(Real.hasDerivAt_sin (-Real.pi * 1)).deriv, mul_one, Real.cos_neg, Real.cos_pi]
  norm_num

/-- Concrete unstable Earl–Strogatz example on `Fin 2`: with $K = 2$, $\Omega = \pi$, $\tau = 1$,
and $f = \sin$, we have $K f'(-\Omega \tau) = 2\cos(-\pi) = -2 \le 0$. -/
private theorem not_isEarlStrogatzSpectrallyStable_fin2_sin_unstable_example :
    ¬ IsEarlStrogatzSpectrallyStable (Fin 2) 2 Real.pi 1 Real.sin := by
  rw [isEarlStrogatzSpectrallyStable_iff (by norm_num) one_pos]
  rw [(Real.hasDerivAt_sin (-Real.pi * 1)).deriv, mul_one, Real.cos_neg, Real.cos_pi]
  norm_num

end Examples

end PaperLib.Dynamics
