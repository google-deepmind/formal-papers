module

public import PaperLib.Analysis.PDE.SecondOrderHyperbolic.WeakSolution

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.ODE.Inhomogeneous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Galerkin ODE Existence and Energy–Grönwall Estimate for Second-Order Hyperbolic Equations

Finite-dimensional Galerkin $C^2$ ODE well-posedness and uniform energy–Grönwall estimates for
the abstract second-order hyperbolic evolution equation
$$\rho \, u''(t) + A \, u(t) = g(t) + h(t)$$
on $[0, T]$ over a real Gelfand triple $\iota : V \to H$ with $g \in C([0, T]; H)$ and
$h \in C^1([0, T]; V^*)$, under Gårding coercivity
$\alpha \|x\|_V^2 \le a(x, x) + \lambda \|\iota(x)\|_H^2$.

## Main declarations

* `SecondOrderHyperbolic.energyEstimateConst`: explicit uniform energy–Grönwall stability
  constant depending only on $\|\iota\|$, $\|a\|$, $\rho$, $\alpha$, $\lambda$, and $T$.
* `SecondOrderHyperbolic.energyEstimateConst_def`,
  `SecondOrderHyperbolic.energyEstimateConst_pos`,
  `SecondOrderHyperbolic.energyEstimateConst_mono_normA`: unfolding, positivity, and
  monotonicity in the operator-norm bound.
* `SecondOrderHyperbolic.exists_galerkin_secondOrderHyperbolic`: global $C^2$ ODE existence
  for the Galerkin projection onto any finite-dimensional subspace $W \le V$.
* `SecondOrderHyperbolic.secondOrderHyperbolic_energy_estimate`: uniform energy–Grönwall
  estimate for $C^2$ Galerkin trajectories with $L^2(0, T; H) + H^1(0, T; V^*)$ forcing.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1972, Ch. 3, §8.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §7.2.
* Benedikt Klein, Mario Ohlberger, Thomas Schuster, *Adaptive Reduced-Basis Trust-Region Methods
  for Defect Identification in Elastic Materials*, arXiv:2605.19896 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace SecondOrderHyperbolic

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal InnerProductSpace

universe u v

/-! ### Part 1: Private energy-estimate helpers -/

section Helpers

private lemma two_mul_le_inv_sq_add_mul_sq {a b c : ℝ} (hc : 0 < c) :
    2 * (a * b) ≤ c⁻¹ * a ^ 2 + c * b ^ 2 := by
  have h0 : 0 ≤ c⁻¹ * (a - c * b) ^ 2 := by positivity
  have hid : c⁻¹ * (a - c * b) ^ 2 = c⁻¹ * a ^ 2 + c * b ^ 2 - 2 * (a * b) := by
    field_simp [hc.ne']; ring
  linarith

private lemma norm_sq_le_two_mul_norm_sq_add_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F F' : ℝ → E} {s T : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt F (F' t) t)
    (hF'_cont : ContinuousOn F' (Icc 0 T)) :
    ‖F s‖ ^ 2 ≤ 2 * ‖F 0‖ ^ 2 + 2 * s * ∫ t in (0 : ℝ)..s, ‖F' t‖ ^ 2 := by
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hF'_sq : IntervalIntegrable (fun t ↦ ‖F' t‖ ^ 2) volume 0 s :=
    ((hF'_cont.mono hsub).norm.pow 2).intervalIntegrable_of_Icc hs.1
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ (F s - F 0)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ_apply
  have hℓ_int : IntervalIntegrable (fun t ↦ ℓ (F' t)) volume 0 s :=
    (ℓ.continuous.comp_continuousOn (hF'_cont.mono hsub)).intervalIntegrable_of_Icc hs.1
  have hftc : ∫ t in (0 : ℝ)..s, ℓ (F' t) = ℓ (F s - F 0) := by
    rw [map_sub]; exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ ℓ.hasFDerivAt.comp_hasDerivAt t (hderiv t (uIcc_of_le hs.1 ▸ ht))) hℓ_int
  have hnorm_le : ‖F s - F 0‖ ≤ ∫ t in (0 : ℝ)..s, ‖F' t‖ := by
    rw [← hℓ_apply, ← hftc]
    exact intervalIntegral.integral_mono_on hs.1 hℓ_int
      ((hF'_cont.mono hsub).norm.intervalIntegrable_of_Icc hs.1) fun t _ ↦
        (le_abs_self _).trans ((ℓ.le_opNorm (F' t)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hℓ_norm))
  have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hs.1 hF'_sq; rw [sub_zero] at hcs
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..s, ‖F' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _
  have hsq : ‖F s - F 0‖ ^ 2 ≤ s * ∫ t in (0 : ℝ)..s, ‖F' t‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le.trans hcs) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hs.1, Real.sq_sqrt hnn])
  have htri : ‖F s‖ ≤ ‖F 0‖ + ‖F s - F 0‖ := by simpa [add_comm] using norm_add_le (F s - F 0) (F 0)
  nlinarith [sq_nonneg (‖F 0‖ - ‖F s - F 0‖), norm_nonneg (F s)]

end Helpers

/-! ### Part 2: Energy constant, Galerkin ODE existence, and energy–Grönwall estimate -/

section GalerkinEnergy

/-- Explicit uniform energy-estimate constant `energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T`
depending only on the operator norms, density `ρ`, coercivity `(α, lam)`, and horizon `T`. -/
@[expose] def energyEstimateConst (normι normA ρ α lam T : ℝ) : ℝ :=
  max 1 (max (normA + 1 + 2 * lam * normι ^ 2)
    (max (1 + 4 / α) (max ρ⁻¹ ((4 * T + 2) / α)))) *
    Real.exp ((1 + 2 * lam * T / ρ) * T)

/-- Definitional unfolding of `energyEstimateConst`. -/
theorem energyEstimateConst_def (normι normA ρ α lam T : ℝ) :
    energyEstimateConst normι normA ρ α lam T =
      max 1 (max (normA + 1 + 2 * lam * normι ^ 2)
        (max (1 + 4 / α) (max ρ⁻¹ ((4 * T + 2) / α)))) *
        Real.exp ((1 + 2 * lam * T / ρ) * T) := rfl

/-- `energyEstimateConst` is strictly positive for all real parameters. -/
theorem energyEstimateConst_pos (normι normA ρ α lam T : ℝ) :
    0 < energyEstimateConst normι normA ρ α lam T := by
  rw [energyEstimateConst_def]
  exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (Real.exp_pos _)

/-- `energyEstimateConst` is monotone nondecreasing in the operator norm bound `normA`. -/
theorem energyEstimateConst_mono_normA {normι normA₁ normA₂ ρ α lam T : ℝ}
    (h : normA₁ ≤ normA₂) :
    energyEstimateConst normι normA₁ ρ α lam T ≤
      energyEstimateConst normι normA₂ ρ α lam T := by
  rw [energyEstimateConst_def, energyEstimateConst_def]; gcongr

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Finite-dimensional Galerkin ODE existence** for the second-order hyperbolic equation
`ρ * u''(t) + A u(t) = g(t) + h(t)` on any finite-dimensional subspace `W ≤ V` with injective
embedding `ι : V →L[ℝ] H`, `ρ > 0`, continuous `g : ℝ → H`, and continuous `h : ℝ → V*`. -/
theorem exists_galerkin_secondOrderHyperbolic
    (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    {g : ℝ → H} (hg : Continuous g) {h : ℝ → StrongDual ℝ V} (hh : Continuous h)
    (w₀ w₁ : W) :
    ∃ w w' w'' : ℝ → V,
      w 0 = w₀ ∧ w' 0 = w₁ ∧ (∀ t, w t ∈ W ∧ w' t ∈ W ∧ w'' t ∈ W) ∧
      (∀ t, HasDerivAt w (w' t) t) ∧ (∀ t, HasDerivAt w' (w'' t) t) ∧ Continuous w'' ∧
      (∀ t, ∀ φ ∈ W,
        ρ * ⟪ι (w'' t), ι φ⟫_ℝ + aForm (w t) φ = ⟪g t, ι φ⟫_ℝ + h t φ) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let e : W →L[ℝ] V := W.subtypeL
  let j : W →L[ℝ] H := ι.comp e
  have hL_inj : Function.Injective (ρ • (j.gelfandDual.comp j)) := fun x y hxy ↦
    (j.gelfandDual_comp_injective_iff.mpr (hι_inj.comp Subtype.val_injective))
      ((smul_right_injective (StrongDual ℝ W) hρ.ne') hxy)
  obtain ⟨Q, hQ⟩ := ContinuousLinearMap.isInvertible_of_injective hL_inj
  replace hQ : ∀ z φ : W, Q z φ = ρ * ⟪ι (z : V), ι (φ : V)⟫_ℝ := fun z φ ↦ by
    simpa [j, e] using congr($hQ z φ)
  let Qinv := Q.symm.toContinuousLinearMap
  let A_a : W →L[ℝ] W := -(Qinv.comp (aForm.bilinearComp e e))
  let eDual : StrongDual ℝ V →L[ℝ] StrongDual ℝ W := (ContinuousLinearMap.compL ℝ W V ℝ).flip e
  let B : (W × W) →L[ℝ] (W × W) :=
    (ContinuousLinearMap.snd ℝ W W).prod (A_a.comp (ContinuousLinearMap.fst ℝ W W))
  let rhs : ℝ → W × W := fun t ↦ (0, Qinv (j.gelfandDual (g t) + eDual (h t)))
  have hrhs : Continuous rhs := continuous_const.prodMk
    (Qinv.continuous.comp ((j.gelfandDual.continuous.comp hg).add (eDual.continuous.comp hh)))
  obtain ⟨Y, ⟨hY0, hYd⟩, -⟩ := B.existsUnique_hasDerivAt_add hrhs (w₀, w₁) 0
  let w : ℝ → V := fun t ↦ (Y t).1
  let w' : ℝ → V := fun t ↦ (Y t).2
  let w'' : ℝ → V := fun t ↦ (A_a (Y t).1 + Qinv (j.gelfandDual (g t) + eDual (h t)) : W)
  have hY_cont : Continuous Y := continuous_iff_continuousAt.mpr fun t ↦ (hYd t).continuousAt
  refine ⟨w, w', w'', by simp [w, hY0], by simp [w', hY0],
    fun t ↦ ⟨(Y t).1.property, (Y t).2.property,
      (A_a (Y t).1 + Qinv (j.gelfandDual (g t) + eDual (h t))).property⟩,
    fun t ↦ ?_, fun t ↦ ?_,
    e.continuous.comp ((A_a.continuous.comp (continuous_fst.comp hY_cont)).add
      (Qinv.continuous.comp ((j.gelfandDual.continuous.comp hg).add
        (eDual.continuous.comp hh)))), fun t φ hφ ↦ ?_⟩
  · have h1 := e.hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.fst ℝ W W).hasFDerivAt.comp_hasDerivAt t (hYd t))
    simpa [w, w', e, B, rhs, Function.comp_def] using h1
  · have h2 := e.hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ W W).hasFDerivAt.comp_hasDerivAt t (hYd t))
    simpa [w', w'', e, B, rhs, Function.comp_def] using h2
  · let accW : W := A_a (Y t).1 + Qinv (j.gelfandDual (g t) + eDual (h t))
    have hQacc : Q accW = j.gelfandDual (g t) + eDual (h t) - aForm.bilinearComp e e (Y t).1 := by
      simp only [accW, map_add, A_a, Qinv, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, map_neg]; abel
    have hval := congr($hQacc ⟨φ, hφ⟩)
    rw [hQ accW ⟨φ, hφ⟩] at hval
    simp only [sub_apply, add_apply, ContinuousLinearMap.gelfandDual_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      ContinuousLinearMap.bilinearComp_apply, j, e, eDual] at hval
    linarith [hval]

/-- **Uniform Galerkin energy–Grönwall estimate** for a $C^2$ trajectory `(w, w', w'')` with
continuous forcing `g : ℝ → H` and $C^1$ dual forcing `h : ℝ → V*` (`h' = dh/dt`) under
Gårding coercivity `α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2`. -/
theorem secondOrderHyperbolic_energy_estimate
    {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ} {T ρ α lam : ℝ}
    (hT : 0 ≤ T) (hρ : 0 < ρ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (ha_symm : ∀ x y, aForm x y = aForm y x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ aForm x x + lam * ‖ι x‖ ^ 2)
    {w w' w'' : ℝ → V} {g : ℝ → H} {h h' : ℝ → StrongDual ℝ V}
    (hw_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt w (w' t) t)
    (hw'_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt w' (w'' t) t)
    (hg_cont : ContinuousOn g (Icc 0 T))
    (hh_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt h (h' t) t)
    (hh'_cont : ContinuousOn h' (Icc 0 T))
    (htest : ∀ t ∈ Icc (0 : ℝ) T,
      ρ * ⟪ι (w'' t), ι (w' t)⟫_ℝ + aForm (w t) (w' t) = ⟪g t, ι (w' t)⟫_ℝ + h t (w' t)) :
    ∀ s ∈ Icc (0 : ℝ) T,
      ρ * ‖ι (w' s)‖ ^ 2 + (α / 2) * ‖w s‖ ^ 2 ≤
        energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
          (ρ * ‖ι (w' 0)‖ ^ 2 + ‖w 0‖ ^ 2 + ‖h 0‖ ^ 2 +
            (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2)) := by
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
  have hw'_cont : ContinuousOn w' (Icc 0 T) :=
    fun t ht ↦ (hw'_deriv t ht).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
  let φ : ℝ → ℝ := fun t ↦ ρ * ‖ι (w' t)‖ ^ 2 + (α / 2) * ‖w t‖ ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (continuousOn_const.mul ((ι.continuous.comp_continuousOn hw'_cont).norm.pow 2)).add
      (continuousOn_const.mul (hw_cont.norm.pow 2))
  have hg_sq_int : IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2) volume 0 T :=
    (hg_cont.norm.pow 2).intervalIntegrable_of_Icc hT
  have hh'_sq_int : IntervalIntegrable (fun t ↦ ‖h' t‖ ^ 2) volume 0 T :=
    (hh'_cont.norm.pow 2).intervalIntegrable_of_Icc hT
  let c₀ : ℝ :=
    ρ * ‖ι (w' 0)‖ ^ 2 + (‖aForm‖ + 1 + 2 * lam * ‖ι‖ ^ 2) * ‖w 0‖ ^ 2 +
      (1 + 4 / α) * ‖h 0‖ ^ 2 + ρ⁻¹ * (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) +
      ((4 * T + 2) / α) * (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2)
  let K : ℝ := 1 + 2 * lam * T / ρ
  have hK_nn : 0 ≤ K := by positivity
  have hgronwall : ∀ s ∈ Icc (0 : ℝ) T, φ s ≤ c₀ + K * ∫ t in (0 : ℝ)..s, φ t := by
    intro s hs; have hsub : Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hιw'_cont_s : ContinuousOn (fun t ↦ ι (w' t)) (Icc 0 s) :=
      ι.continuous.comp_continuousOn (hw'_cont.mono hsub)
    have hφ_int_s : IntervalIntegrable φ volume 0 s :=
      (hφ_cont.mono hsub).intervalIntegrable_of_Icc hs.1
    have hE_deriv : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun r ↦ ρ * ‖ι (w' r)‖ ^ 2 + aForm (w r) (w r))
          (2 * ⟪g t, ι (w' t)⟫_ℝ + 2 * h t (w' t)) t := fun t ht ↦ by
      rw [uIcc_of_le hs.1] at ht
      have hd := ι.hasFDerivAt.comp_hasDerivAt t (hw'_deriv t (hsub ht))
      have h1 : HasDerivAt (fun r ↦ ‖ι (w' r)‖ ^ 2) (2 * ⟪ι (w'' t), ι (w' t)⟫_ℝ) t := by
        have h0 : HasDerivAt (fun r ↦ ⟪ι (w' r), ι (w' r)⟫_ℝ) (2 * ⟪ι (w'' t), ι (w' t)⟫_ℝ) t :=
          (hd.inner ℝ hd).congr_deriv (by
            dsimp only [Function.comp_apply]; rw [real_inner_comm (ι (w' t)) (ι (w'' t))]; ring)
        simpa only [Function.comp_apply, real_inner_self_eq_norm_sq] using h0
      have h2 : HasDerivAt (fun r ↦ aForm (w r) (w r)) (2 * aForm (w t) (w' t)) t :=
        (aForm.hasDerivAt_of_bilinear (fun _ ↦ hw_deriv t (hsub ht))
          (fun _ ↦ hw_deriv t (hsub ht))).congr_deriv (by rw [ha_symm (w' t) (w t)]; ring)
      exact ((h1.const_mul ρ).add h2).congr_deriv (by linarith [htest t (hsub ht)])
    have hint_g_iw' : IntervalIntegrable (fun t ↦ ⟪g t, ι (w' t)⟫_ℝ) volume 0 s :=
      ((hg_cont.mono hsub).inner hιw'_cont_s).intervalIntegrable_of_Icc hs.1
    have hint_hw' : IntervalIntegrable (fun t ↦ h t (w' t)) volume 0 s :=
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp_continuousOn
        ((hh_cont.mono hsub).prodMk (hw'_cont.mono hsub))).intervalIntegrable_of_Icc hs.1
    have hint_h'w : IntervalIntegrable (fun t ↦ h' t (w t)) volume 0 s :=
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).continuous₂.comp_continuousOn
        ((hh'_cont.mono hsub).prodMk (hw_cont.mono hsub))).intervalIntegrable_of_Icc hs.1
    have hE_ftc : ρ * ‖ι (w' s)‖ ^ 2 + aForm (w s) (w s) -
        (ρ * ‖ι (w' 0)‖ ^ 2 + aForm (w 0) (w 0)) =
        (2 * ∫ t in (0 : ℝ)..s, ⟪g t, ι (w' t)⟫_ℝ) + (2 * ∫ t in (0 : ℝ)..s, h t (w' t)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv
        ((hint_g_iw'.const_mul 2).add (hint_hw'.const_mul 2))
      rw [intervalIntegral.integral_add (hint_g_iw'.const_mul 2) (hint_hw'.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
      linarith
    have hibp : ∫ t in (0 : ℝ)..s, h t (w' t) =
        h s (w s) - h 0 (w 0) - ∫ t in (0 : ℝ)..s, h' t (w t) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
        (hh_deriv t (hsub (uIcc_of_le hs.1 ▸ ht))).clm_apply
          (hw_deriv t (hsub (uIcc_of_le hs.1 ▸ ht)))) (hint_h'w.add hint_hw')
      rw [intervalIntegral.integral_add hint_h'w hint_hw'] at hftc; linarith
    have h_hs_norm : ‖h s‖ ^ 2 ≤ 2 * ‖h 0‖ ^ 2 + 2 * T * ∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2 := by
      have hbase := norm_sq_le_two_mul_norm_sq_add_of_hasDerivAt hs
        (fun t ht ↦ hh_deriv t (hsub ht)) hh'_cont
      have hmono := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hh'_sq_int
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..s, ‖h' t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _
      nlinarith [mul_le_mul hs.2 hmono hnn hT]
    have h_ιws_norm : ‖ι (w s)‖ ^ 2 ≤
        2 * ‖ι‖ ^ 2 * ‖w 0‖ ^ 2 + (2 * T / ρ) * ∫ t in (0 : ℝ)..s, φ t := by
      have hbase := norm_sq_le_two_mul_norm_sq_add_of_hasDerivAt hs
        (fun t ht ↦ ι.hasFDerivAt.comp_hasDerivAt t (hw_deriv t (hsub ht)))
        (ι.continuous.comp_continuousOn hw'_cont)
      dsimp only [Function.comp_apply] at hbase
      have hι0 : ‖ι (w 0)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖w 0‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (ι.le_opNorm (w 0)) 2
      have hint_ρ : ∫ t in (0 : ℝ)..s, ‖ι (w' t)‖ ^ 2 ≤ ρ⁻¹ * ∫ t in (0 : ℝ)..s, φ t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hs.1
          ((hιw'_cont_s.norm.pow 2).intervalIntegrable_of_Icc hs.1) (hφ_int_s.const_mul ρ⁻¹)
          fun t _ ↦ by
            have hnn : 0 ≤ (α / 2) * ‖w t‖ ^ 2 := by positivity
            rw [← div_eq_inv_mul, le_div_iff₀' hρ]; dsimp only [φ]; linarith
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..s, ‖ι (w' t)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hs.2 hnn
      have h2 := (mul_le_mul_of_nonneg_left hint_ρ hT).trans_eq
        (by ring : T * (ρ⁻¹ * ∫ t in (0 : ℝ)..s, φ t) = (T / ρ) * ∫ t in (0 : ℝ)..s, φ t)
      have h3 : 2 * s * ∫ t in (0 : ℝ)..s, ‖ι (w' t)‖ ^ 2 ≤
          (2 * T / ρ) * ∫ t in (0 : ℝ)..s, φ t := by
        nlinarith [show (2 * T / ρ) * ∫ t in (0 : ℝ)..s, φ t =
          2 * ((T / ρ) * ∫ t in (0 : ℝ)..s, φ t) by ring]
      linarith
    have hint_forcing : (2 * ∫ t in (0 : ℝ)..s, ⟪g t, ι (w' t)⟫_ℝ) -
        (2 * ∫ t in (0 : ℝ)..s, h' t (w t)) ≤
        (ρ⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + ((2 / α) * ∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2) +
          ∫ t in (0 : ℝ)..s, φ t := by
      have hint_gs := hg_sq_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact hsub)
      have hint_h's := hh'_sq_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact hsub)
      have hmono := intervalIntegral.integral_mono_on hs.1
        ((hint_g_iw'.const_mul 2).sub (hint_h'w.const_mul 2))
        (((hint_gs.const_mul ρ⁻¹).add (hint_h's.const_mul (2 / α))).add hφ_int_s) fun t _ ↦ by
          have h1 := two_mul_le_inv_sq_add_mul_sq (a := ‖g t‖) (b := ‖ι (w' t)‖) hρ
          have h2 := two_mul_le_inv_sq_add_mul_sq (a := ‖h' t‖) (b := ‖w t‖)
            (by positivity : 0 < α / 2)
          rw [show (α / 2)⁻¹ = 2 / α by field_simp] at h2
          have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (g t) (ι (w' t)))
          have hn : -h' t (w t) ≤ ‖h' t‖ * ‖w t‖ := (neg_le_abs _).trans ((h' t).le_opNorm (w t))
          dsimp only [φ]; linarith
      rw [intervalIntegral.integral_sub (hint_g_iw'.const_mul 2) (hint_h'w.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hint_gs.const_mul ρ⁻¹).add (hint_h's.const_mul (2 / α)))
          hφ_int_s, intervalIntegral.integral_add (hint_gs.const_mul ρ⁻¹)
          (hint_h's.const_mul (2 / α)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono
      have hg_m := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_sq_int
      have hh'_m := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hh'_sq_int
      nlinarith [mul_le_mul_of_nonneg_left hg_m (inv_nonneg.mpr hρ.le),
        mul_le_mul_of_nonneg_left hh'_m (by positivity : 0 ≤ 2 / α)]
    have ha0 : aForm (w 0) (w 0) ≤ ‖aForm‖ * ‖w 0‖ ^ 2 :=
      (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs, sq, mul_assoc] using aForm.le_opNorm₂ (w 0) (w 0))
    have hh0w0 : -2 * h 0 (w 0) ≤ ‖h 0‖ ^ 2 + ‖w 0‖ ^ 2 := by
      have hn : -h 0 (w 0) ≤ ‖h 0‖ * ‖w 0‖ := (neg_le_abs _).trans ((h 0).le_opNorm (w 0))
      nlinarith [sq_nonneg (‖h 0‖ - ‖w 0‖)]
    have hhsws : 2 * h s (w s) ≤ (α / 2) * ‖w s‖ ^ 2 + (4 / α) * ‖h 0‖ ^ 2 +
        (4 * T / α) * ∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2 := by
      have hn : h s (w s) ≤ ‖h s‖ * ‖w s‖ := (le_abs_self _).trans ((h s).le_opNorm (w s))
      have h2 := two_mul_le_inv_sq_add_mul_sq (a := ‖h s‖) (b := ‖w s‖)
        (by positivity : 0 < α / 2)
      rw [show (α / 2)⁻¹ = 2 / α by field_simp] at h2
      have h3 := mul_le_mul_of_nonneg_left h_hs_norm (by positivity : 0 ≤ 2 / α)
      linarith [show (2 / α) * (2 * ‖h 0‖ ^ 2 + 2 * T * ∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2) =
        (4 / α) * ‖h 0‖ ^ 2 + (4 * T / α) * ∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2 by ring]
    have hlam_ws := mul_le_mul_of_nonneg_left h_ιws_norm hlam
    have hco := hcoer (w s); rw [hibp] at hE_ftc
    have hK_eq : K * ∫ t in (0 : ℝ)..s, φ t =
        (∫ t in (0 : ℝ)..s, φ t) + lam * ((2 * T / ρ) * ∫ t in (0 : ℝ)..s, φ t) := by
      dsimp only [K]; ring
    have hc_eq : c₀ = ρ * ‖ι (w' 0)‖ ^ 2 + ‖aForm‖ * ‖w 0‖ ^ 2 + ‖w 0‖ ^ 2 +
        lam * (2 * ‖ι‖ ^ 2 * ‖w 0‖ ^ 2) + ‖h 0‖ ^ 2 + (4 / α) * ‖h 0‖ ^ 2 +
        (ρ⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (((4 * T / α) * ∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2) +
          ((2 / α) * ∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2)) := by dsimp only [c₀]; ring
    dsimp only [φ] at hK_eq hint_forcing h_ιws_norm ⊢; linarith
  have hle : ∀ s ∈ Icc (0 : ℝ) T, φ s ≤ c₀ * Real.exp (K * (s - 0)) := fun s hs ↦
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hK_nn
      ((ae_restrict_mem measurableSet_Icc).mono hgronwall) hs (hgronwall s hs)
  intro s hs
  set M := max 1 (max (‖aForm‖ + 1 + 2 * lam * ‖ι‖ ^ 2)
    (max (1 + 4 / α) (max ρ⁻¹ ((4 * T + 2) / α))))
  have hg_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hh'_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hM₂ : ‖aForm‖ + 1 + 2 * lam * ‖ι‖ ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₃ : 1 + 4 / α ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM₄ : ρ⁻¹ ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hM₅ : (4 * T + 2) / α ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hc0_le : c₀ ≤ M * (ρ * ‖ι (w' 0)‖ ^ 2 + ‖w 0‖ ^ 2 + ‖h 0‖ ^ 2 +
      (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2)) := by
    dsimp only [c₀]
    have t1 : ρ * ‖ι (w' 0)‖ ^ 2 ≤ M * (ρ * ‖ι (w' 0)‖ ^ 2) :=
      le_mul_of_one_le_left (by positivity) hM₁
    have t2 : (‖aForm‖ + 1 + 2 * lam * ‖ι‖ ^ 2) * ‖w 0‖ ^ 2 ≤ M * ‖w 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM₂ (sq_nonneg _)
    have t3 : (1 + 4 / α) * ‖h 0‖ ^ 2 ≤ M * ‖h 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM₃ (sq_nonneg _)
    have t4 : ρ⁻¹ * (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) ≤ M * (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hM₄ hg_nn
    have t5 : ((4 * T + 2) / α) * (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2) ≤
        M * (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hM₅ hh'_nn
    have hdist : M * (ρ * ‖ι (w' 0)‖ ^ 2 + ‖w 0‖ ^ 2 + ‖h 0‖ ^ 2 +
        (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2)) =
      M * (ρ * ‖ι (w' 0)‖ ^ 2) + M * ‖w 0‖ ^ 2 + M * ‖h 0‖ ^ 2 +
        M * (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + M * (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2) := by ring
    linarith [hdist]
  have hexp_le : Real.exp (K * (s - 0)) ≤ Real.exp ((1 + 2 * lam * T / ρ) * T) :=
    Real.exp_le_exp.mpr (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hs.2 hK_nn)
  have hrhs_nn : 0 ≤ ρ * ‖ι (w' 0)‖ ^ 2 + ‖w 0‖ ^ 2 + ‖h 0‖ ^ 2 +
      (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2) :=
    add_nonneg (add_nonneg (by positivity) hg_nn) hh'_nn
  calc φ s ≤ c₀ * Real.exp (K * (s - 0)) := hle s hs
    _ ≤ (M * (ρ * ‖ι (w' 0)‖ ^ 2 + ‖w 0‖ ^ 2 + ‖h 0‖ ^ 2 +
          (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2))) *
          Real.exp ((1 + 2 * lam * T / ρ) * T) :=
        mul_le_mul hc0_le hexp_le (Real.exp_pos _).le
          (mul_nonneg (zero_le_one.trans hM₁) hrhs_nn)
    _ = energyEstimateConst ‖ι‖ ‖aForm‖ ρ α lam T *
          (ρ * ‖ι (w' 0)‖ ^ 2 + ‖w 0‖ ^ 2 + ‖h 0‖ ^ 2 +
            (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + (∫ t in (0 : ℝ)..T, ‖h' t‖ ^ 2)) := by
        rw [energyEstimateConst_def]; ring

end GalerkinEnergy

end SecondOrderHyperbolic
