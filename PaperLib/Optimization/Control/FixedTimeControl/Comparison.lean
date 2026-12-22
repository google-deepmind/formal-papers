module

public import PaperLib.Analysis.ODE.ControlBarrier

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Practical Fixed-Time Stability and Differential Inequality Comparison

Continuous-time finite-time, fixed-time, and practical fixed-time stability predicates on real
normed spaces, together with the differential-inequality comparison principle for
`v' ≤ -k₁ * v ^ γ - k₂ * v ^ β + δ` (`k₁, k₂ > 0`, `0 < γ < 1 < β`, `0 < θ < 1`, `0 < δ`),
Polyakov's exact `δ = 0` fixed-time extinction theorem, a uniform class-$\mathcal{K}_\infty$
Lyapunov criterion for practical fixed-time stability, and a sharpness counterexample showing the
necessity of radial unboundedness and uniform decrescence across `δ > 0`.

## Main definitions

* `PaperLib.ODE.IsFiniteTimeStable`, `PaperLib.ODE.IsFixedTimeStable`,
  `PaperLib.ODE.IsPracticallyFixedTimeStable`: continuous-time finite-time, fixed-time, and
  practical fixed-time stability predicates at `0`, with `_def` and `@[grind =]` (non-`@[simp]`)
  `_iff` characterizations.
* `PaperLib.ODE.practicalFixedTimeSettlingBound`: settling-time upper bound
  `(k₁ * (1 - θ) * (1 - γ))⁻¹ + (k₂ * (1 - θ) * (β - 1))⁻¹`.
* `PaperLib.ODE.practicalFixedTimeResidualBound`: residual ultimate bound
  `min ((δ / (k₁ * θ)) ^ γ⁻¹) ((δ / (k₂ * θ)) ^ β⁻¹)`.

## Main results

* `PaperLib.ODE.IsFixedTimeStable.isPracticallyFixedTimeStable`: fixed-time stability implies
  practical fixed-time stability.
* `PaperLib.ODE.practicalFixedTimeSettlingBound_pos`,
  `PaperLib.ODE.practicalFixedTimeResidualBound_pos`: positivity of the settling-time and residual
  bounds.
* `PaperLib.ODE.neg_mul_rpow_add_le_of_practicalFixedTimeResidualBound_lt`: algebraic dissipation
  estimate absorbing `δ` above `PaperLib.ODE.practicalFixedTimeResidualBound`.
* `PaperLib.ODE.le_max_practicalFixedTimeResidualBound_of_deriv_le`,
  `PaperLib.ODE.le_practicalFixedTimeResidualBound_of_deriv_le`,
  `PaperLib.ODE.exists_settlingTime_practicalFixedTime_of_deriv_le`: forward invariance, global
  upper bound, and uniform fixed-time convergence to the residual set.
* `PaperLib.ODE.eq_zero_of_fixedTime_deriv_le`: exact Polyakov `δ = 0` fixed-time extinction.
* `PaperLib.ODE.isPracticallyFixedTimeStable_of_lyapunov`: uniform class-$\mathcal{K}_\infty$
  Lyapunov criterion for `PaperLib.ODE.IsPracticallyFixedTimeStable`.
* `PaperLib.ODE.not_isPracticallyFixedTimeStable_without_radial_unboundedness`: counterexample on
  `ℝ` showing why radial unboundedness and uniform lower bounds across `δ > 0` are essential.

## References

* S. P. Bhat and D. S. Bernstein, *Finite-Time Stability of Continuous Autonomous Systems*,
  SIAM J. Control Optim. 38 (2000), 751–766, DOI: 10.1137/s0363012997321358.
* S. E. Parsegov, A. E. Polyakov, and P. S. Shcherbakov, *Nonlinear fixed-time control protocol
  for uniform allocation of agents on a segment*, Dokl. Math. 87 (2013), 133–136,
  DOI: 10.1134/s106456241301033x.
* J. Cortés, *Discontinuous dynamical systems*, IEEE Control Syst. 28 (2008), 36–73,
  DOI: 10.1109/mcs.2008.919306.
* B. Xu, Y. Liang, Y.-X. Li, and Z. Hou, *Adaptive command filtered fixed-time control of
  nonlinear systems with input quantization*, Appl. Math. Comput. 427 (2022), 127186,
  DOI: 10.1016/j.amc.2022.127186.
* S. Sastry, *Nonlinear Systems*, Springer, New York, 1999, DOI: 10.1007/978-1-4757-3108-8.
* A. C. J. Luo, *Discontinuous Dynamical Systems*, Springer-Verlag, Berlin, 2012,
  DOI: 10.1007/978-3-642-22461-4.
* J.-P. Aubin and A. Cellina, *Differential Inclusions*, Springer-Verlag, Berlin, 1984,
  DOI: 10.1007/978-3-642-69512-4.
* Chaoqun Guo, Jiangping Hu, Jiasheng Hao, Sergej Celikovsky, Xiaoming Hu, *Fixed-time safe
  tracking control of uncertain high-order nonlinear pure-feedback systems via unified
  transformation functions*, arXiv:2305.00505 (2023) (source licensed under CC BY 4.0).

## Tags

finite-time stability, fixed-time stability, practical fixed-time stability,
differential inequality, comparison principle, Lyapunov stability
-/

public section

open Filter Set Topology ODE

namespace PaperLib.ODE

/-! ### 1. Finite-Time, Fixed-Time, and Practical Fixed-Time Stability -/

section StabilityDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A trajectory family `sol : E → ℝ → E` is globally finite-time stable at `0` if `0` is
Lyapunov stable, every trajectory converges to `0` as `t → +∞`, and every trajectory reaches `0` in
some positive finite time `T > 0` and stays at `0` thereafter. -/
def IsFiniteTimeStable (sol : E → ℝ → E) : Prop :=
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖sol x₀ t‖ < ε) ∧
    (∀ x₀ : E, Tendsto (sol x₀) atTop (𝓝 0)) ∧
    (∀ x₀ : E, ∃ T > (0 : ℝ), ∀ t ≥ T, sol x₀ t = 0)

/-- A trajectory family `sol : E → ℝ → E` is fixed-time stable at `0` if it is globally
finite-time stable and admits a uniform settling-time upper bound `Tmax > 0` across all initial
states `x₀ : E`. -/
def IsFixedTimeStable (sol : E → ℝ → E) : Prop :=
  IsFiniteTimeStable sol ∧
    ∃ Tmax > (0 : ℝ), ∀ x₀ : E, ∃ T > (0 : ℝ), T ≤ Tmax ∧ ∀ t ≥ T, sol x₀ t = 0

/-- A trajectory family `sol : E → ℝ → E` is practically fixed-time stable at `0` if `0` is
Lyapunov stable and for every tolerance `ε > 0` there exists a uniform time bound `Tmax > 0` such
that every trajectory enters and remains in the closed ball `‖sol x₀ t‖ ≤ ε` after some settling
time `0 ≤ T < Tmax`. -/
def IsPracticallyFixedTimeStable (sol : E → ℝ → E) : Prop :=
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖sol x₀ t‖ < ε) ∧
    (∀ ε > (0 : ℝ), ∃ Tmax > (0 : ℝ),
      ∀ x₀ : E, ∃ T ≥ (0 : ℝ), T < Tmax ∧ ∀ t > T, ‖sol x₀ t‖ ≤ ε)

/-- Definitional equation for `PaperLib.ODE.IsFiniteTimeStable`. -/
theorem isFiniteTimeStable_def (sol : E → ℝ → E) :
    IsFiniteTimeStable sol =
      ((∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖sol x₀ t‖ < ε) ∧
        (∀ x₀ : E, Tendsto (sol x₀) atTop (𝓝 0)) ∧
        (∀ x₀ : E, ∃ T > (0 : ℝ), ∀ t ≥ T, sol x₀ t = 0)) := by
  rfl

/-- Definitional equation for `PaperLib.ODE.IsFixedTimeStable`. -/
theorem isFixedTimeStable_def (sol : E → ℝ → E) :
    IsFixedTimeStable sol =
      (IsFiniteTimeStable sol ∧
        ∃ Tmax > (0 : ℝ), ∀ x₀ : E, ∃ T > (0 : ℝ), T ≤ Tmax ∧ ∀ t ≥ T, sol x₀ t = 0) := by
  rfl

/-- Definitional equation for `PaperLib.ODE.IsPracticallyFixedTimeStable`. -/
theorem isPracticallyFixedTimeStable_def (sol : E → ℝ → E) :
    IsPracticallyFixedTimeStable sol =
      ((∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖sol x₀ t‖ < ε) ∧
        (∀ ε > (0 : ℝ), ∃ Tmax > (0 : ℝ),
          ∀ x₀ : E, ∃ T ≥ (0 : ℝ), T < Tmax ∧ ∀ t > T, ‖sol x₀ t‖ ≤ ε)) := by
  rfl

@[grind =]
theorem isFiniteTimeStable_iff {sol : E → ℝ → E} :
    IsFiniteTimeStable sol ↔
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖sol x₀ t‖ < ε) ∧
        (∀ x₀ : E, Tendsto (sol x₀) atTop (𝓝 0)) ∧
        (∀ x₀ : E, ∃ T > (0 : ℝ), ∀ t ≥ T, sol x₀ t = 0) := by
  rfl

@[grind =]
theorem isFixedTimeStable_iff {sol : E → ℝ → E} :
    IsFixedTimeStable sol ↔
      ((∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖sol x₀ t‖ < ε) ∧
        (∀ x₀ : E, Tendsto (sol x₀) atTop (𝓝 0)) ∧
        (∀ x₀ : E, ∃ T > (0 : ℝ), ∀ t ≥ T, sol x₀ t = 0)) ∧
      (∃ Tmax > (0 : ℝ), ∀ x₀ : E, ∃ T > (0 : ℝ), T ≤ Tmax ∧ ∀ t ≥ T, sol x₀ t = 0) := by
  rfl

@[grind =]
theorem isPracticallyFixedTimeStable_iff {sol : E → ℝ → E} :
    IsPracticallyFixedTimeStable sol ↔
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖sol x₀ t‖ < ε) ∧
        (∀ ε > (0 : ℝ), ∃ Tmax > (0 : ℝ),
          ∀ x₀ : E, ∃ T ≥ (0 : ℝ), T < Tmax ∧ ∀ t > T, ‖sol x₀ t‖ ≤ ε) := by
  rfl

/-- Every fixed-time stable trajectory family is practically fixed-time stable. -/
theorem IsFixedTimeStable.isPracticallyFixedTimeStable {sol : E → ℝ → E}
    (h : IsFixedTimeStable sol) : IsPracticallyFixedTimeStable sol := by
  rw [isFixedTimeStable_iff] at h
  rw [isPracticallyFixedTimeStable_iff]
  refine ⟨h.1.1, fun ε hε ↦ ?_⟩
  obtain ⟨Tmax, hTmax, hset⟩ := h.2
  refine ⟨Tmax + 1, by linarith, fun x₀ ↦ ?_⟩
  obtain ⟨T, hT, hTle, hzero⟩ := hset x₀
  exact ⟨T, hT.le, by linarith, fun t ht ↦ by rw [hzero t ht.le, norm_zero]; exact hε.le⟩

end StabilityDefs

/-! ### 2. Practical Fixed-Time Differential Inequality Comparison -/

section FixedTimeComparison

/-- Settling-time upper bound `(k₁ * (1 - θ) * (1 - γ))⁻¹ + (k₂ * (1 - θ) * (β - 1))⁻¹` for
practical fixed-time comparison under `v' ≤ -k₁ * v ^ γ - k₂ * v ^ β + δ`. -/
noncomputable def practicalFixedTimeSettlingBound (k₁ k₂ γ β θ : ℝ) : ℝ :=
  (k₁ * (1 - θ) * (1 - γ))⁻¹ + (k₂ * (1 - θ) * (β - 1))⁻¹

/-- Residual ultimate bound `min ((δ / (k₁ * θ)) ^ γ⁻¹) ((δ / (k₂ * θ)) ^ β⁻¹)` for practical
fixed-time comparison under `v' ≤ -k₁ * v ^ γ - k₂ * v ^ β + δ`. -/
noncomputable def practicalFixedTimeResidualBound (k₁ k₂ γ β θ δ : ℝ) : ℝ :=
  min ((δ / (k₁ * θ)) ^ γ⁻¹) ((δ / (k₂ * θ)) ^ β⁻¹)

/-- Definitional equation for `PaperLib.ODE.practicalFixedTimeSettlingBound`. -/
theorem practicalFixedTimeSettlingBound_def (k₁ k₂ γ β θ : ℝ) :
    practicalFixedTimeSettlingBound k₁ k₂ γ β θ =
      (k₁ * (1 - θ) * (1 - γ))⁻¹ + (k₂ * (1 - θ) * (β - 1))⁻¹ := by
  rfl

/-- Definitional equation for `PaperLib.ODE.practicalFixedTimeResidualBound`. -/
theorem practicalFixedTimeResidualBound_def (k₁ k₂ γ β θ δ : ℝ) :
    practicalFixedTimeResidualBound k₁ k₂ γ β θ δ =
      min ((δ / (k₁ * θ)) ^ γ⁻¹) ((δ / (k₂ * θ)) ^ β⁻¹) := by
  rfl

/-- Positivity of `PaperLib.ODE.practicalFixedTimeSettlingBound` for `k₁, k₂ > 0`, `γ < 1 < β`,
and `θ < 1`. -/
theorem practicalFixedTimeSettlingBound_pos {k₁ k₂ γ β θ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ : γ < 1) (hβ : 1 < β) (hθ : θ < 1) :
    0 < practicalFixedTimeSettlingBound k₁ k₂ γ β θ := by
  rw [practicalFixedTimeSettlingBound_def]
  have h1 : 0 < k₁ * (1 - θ) * (1 - γ) := mul_pos (mul_pos hk₁ (sub_pos.mpr hθ)) (sub_pos.mpr hγ)
  have h2 : 0 < k₂ * (1 - θ) * (β - 1) := mul_pos (mul_pos hk₂ (sub_pos.mpr hθ)) (sub_pos.mpr hβ)
  exact add_pos (inv_pos.mpr h1) (inv_pos.mpr h2)

/-- Positivity of `PaperLib.ODE.practicalFixedTimeResidualBound` for `k₁, k₂, θ, δ > 0`. -/
theorem practicalFixedTimeResidualBound_pos {k₁ k₂ γ β θ δ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hθ : 0 < θ) (hδ : 0 < δ) :
    0 < practicalFixedTimeResidualBound k₁ k₂ γ β θ δ := by
  rw [practicalFixedTimeResidualBound_def]
  exact lt_min (Real.rpow_pos_of_pos (div_pos hδ (mul_pos hk₁ hθ)) _)
    (Real.rpow_pos_of_pos (div_pos hδ (mul_pos hk₂ hθ)) _)

private lemma lt_mul_rpow_of_div_rpow_inv_lt {a p δ y : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hδ : 0 ≤ δ) (hy : (δ / a) ^ p⁻¹ < y) :
    δ < a * y ^ p := by
  have hdiv : 0 ≤ δ / a := div_nonneg hδ ha.le
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hdiv _) hy hp
  rw [← Real.rpow_mul hdiv, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hpow
  rw [mul_comm]
  exact (div_lt_iff₀ ha).mp hpow

/-- Key algebraic dissipation estimate: whenever
`PaperLib.ODE.practicalFixedTimeResidualBound k₁ k₂ γ β θ δ < y`, the perturbation `δ` is
absorbed by the `θ`-fraction of `-k₁ * y ^ γ - k₂ * y ^ β`. -/
theorem neg_mul_rpow_add_le_of_practicalFixedTimeResidualBound_lt
    {k₁ k₂ γ β θ δ y : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ : 0 < γ) (hβ : 0 < β)
    (hθ : 0 < θ) (hδ : 0 ≤ δ) (hy : practicalFixedTimeResidualBound k₁ k₂ γ β θ δ < y) :
    -k₁ * y ^ γ - k₂ * y ^ β + δ ≤ -k₁ * (1 - θ) * y ^ γ - k₂ * (1 - θ) * y ^ β := by
  rw [practicalFixedTimeResidualBound_def, min_lt_iff] at hy
  have hy0 : 0 ≤ y := by
    rcases hy with h1 | h2
    · exact (Real.rpow_nonneg (div_nonneg hδ (mul_pos hk₁ hθ).le) _).trans h1.le
    · exact (Real.rpow_nonneg (div_nonneg hδ (mul_pos hk₂ hθ).le) _).trans h2.le
  have hbound : δ ≤ k₁ * θ * y ^ γ + k₂ * θ * y ^ β := by
    rcases hy with h1 | h2
    · have hlt := lt_mul_rpow_of_div_rpow_inv_lt (mul_pos hk₁ hθ) hγ hδ h1
      have hnn : 0 ≤ k₂ * θ * y ^ β := mul_nonneg (mul_pos hk₂ hθ).le (Real.rpow_nonneg hy0 _)
      linarith
    · have hlt := lt_mul_rpow_of_div_rpow_inv_lt (mul_pos hk₂ hθ) hβ hδ h2
      have hnn : 0 ≤ k₁ * θ * y ^ γ := mul_nonneg (mul_pos hk₁ hθ).le (Real.rpow_nonneg hy0 _)
      linarith
  linarith

private lemma le_max_barrier_of_deriv_le_nonpos {v v' : ℝ → ℝ} {a R : ℝ}
    (hv : ContinuousOn v (Ici a))
    (hvd : ∀ s ≥ a, HasDerivWithinAt v (v' s) (Ici s) s)
    (hdec : ∀ s ≥ a, R < v s → v' s ≤ 0)
    {t : ℝ} (ht : a ≤ t) :
    v t ≤ max (v a) R := by
  by_contra! hgt
  let M : ℝ := max (v a) R
  let S : Set ℝ := {s ∈ Icc a t | v s ≤ M}
  have hS_closed : IsClosed S :=
    (hv.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht⟩, le_max_left _ _⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let tstar : ℝ := sSup S
  have htstar : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_lt : tstar < t := lt_of_le_of_ne htstar.1.2 fun h ↦ by linarith [h ▸ htstar.2]
  have habove : ∀ s ∈ Ioc tstar t, M < v s := fun s hs ↦ by
    by_contra! hle
    exact not_le_of_gt hs.1 (le_csSup hS_bdd ⟨⟨htstar.1.1.trans hs.1.le, hs.2⟩, hle⟩)
  have hanti : AntitoneOn v (Icc tstar t) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc tstar t)
      (hv.mono (fun _ hs ↦ htstar.1.1.trans hs.1)) (countable_singleton tstar) fun s hs ↦ ?_
    have hs_ioc : s ∈ Ioc tstar t :=
      ⟨lt_of_le_of_ne hs.1.1 (Ne.symm (by simpa using hs.2)), hs.1.2⟩
    have hRs : R < v s := (le_max_right (v a) R).trans_lt (habove s hs_ioc)
    have hd := hvd s (htstar.1.1.trans hs.1.1)
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Ioi_subset_Ici_self)).2]
    exact EReal.coe_nonpos.mpr (hdec s (htstar.1.1.trans hs.1.1) hRs)
  have hvt_le : v t ≤ v tstar :=
    hanti ⟨le_rfl, htstar_lt.le⟩ ⟨htstar_lt.le, le_rfl⟩ htstar_lt.le
  linarith [htstar.2]

private lemma le_add_mul_of_hasDerivWithinAt_le {f f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ico a b, HasDerivWithinAt f (f' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, f' s ≤ c) :
    f b ≤ f a + c * (b - a) := by
  have hlin : ∀ s, HasDerivWithinAt (fun r : ℝ ↦ c * r) c (Ici s) s := fun s ↦ by
    simpa only [id_def, mul_one] using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt
  have hbound := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ f s - c * s)
    (V' := fun s ↦ f' s - c) (a := a) (b := b) (lam := 0)
    (hf.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hfd s hs).sub (hlin s))
    (fun s hs ↦ by simpa using sub_nonpos.mpr (hle s hs)) ⟨hab, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hbound
  linarith

private lemma add_mul_le_of_le_hasDerivWithinAt {f f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ico a b, HasDerivWithinAt f (f' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, c ≤ f' s) :
    f a + c * (b - a) ≤ f b := by
  have hbound := le_add_mul_of_hasDerivWithinAt_le (f := fun s ↦ -f s) (f' := fun s ↦ -f' s)
    (c := -c) hab hf.neg (fun s hs ↦ (hfd s hs).neg) (fun s hs ↦ neg_le_neg (hle s hs))
  linarith

private lemma le_barrier_of_deriv_le_neg_power {v v' : ℝ → ℝ} {c₁ c₂ γ β R : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ₁ : γ < 1) (hβ : 1 < β) (hR : 0 ≤ R)
    (hv : ContinuousOn v (Ici 0)) (hv_nn : ∀ s ≥ (0 : ℝ), 0 ≤ v s)
    (hvd : ∀ s ≥ (0 : ℝ), HasDerivWithinAt v (v' s) (Ici s) s)
    (hdec : ∀ s ≥ (0 : ℝ), R < v s → v' s ≤ -c₁ * v s ^ γ - c₂ * v s ^ β)
    {t : ℝ} (ht : (c₁ * (1 - γ))⁻¹ + (c₂ * (β - 1))⁻¹ ≤ t) :
    v t ≤ R := by
  by_contra! hgt
  let T₁ : ℝ := (c₁ * (1 - γ))⁻¹
  let T₂ : ℝ := (c₂ * (β - 1))⁻¹
  have hT₁ : 0 < T₁ := inv_pos.mpr (mul_pos hc₁ (sub_pos.mpr hγ₁))
  have hT₂ : 0 < T₂ := inv_pos.mpr (mul_pos hc₂ (sub_pos.mpr hβ))
  have hT_le : T₂ + T₁ ≤ t := by dsimp [T₁, T₂]; linarith
  have hgtR : ∀ s ∈ Icc 0 t, R < v s := fun s hs ↦ by
    by_contra! hsle
    have hinv := le_max_barrier_of_deriv_le_nonpos (a := s) (R := R)
      (hv.mono (Ici_subset_Ici.mpr hs.1)) (fun r hr ↦ hvd r (hs.1.trans hr))
      (fun r hr hRr ↦ by
        have hvr0 : 0 ≤ v r := hv_nn r (hs.1.trans hr)
        have h1 : 0 ≤ c₁ * v r ^ γ := mul_nonneg hc₁.le (Real.rpow_nonneg hvr0 _)
        have h2 : 0 ≤ c₂ * v r ^ β := mul_nonneg hc₂.le (Real.rpow_nonneg hvr0 _)
        linarith [hdec r (hs.1.trans hr) hRr]) hs.2
    rw [max_eq_right hsle] at hinv
    linarith
  have hv_pos : ∀ s ∈ Icc 0 t, 0 < v s := fun s hs ↦ hR.trans_lt (hgtR s hs)
  have hsub₂ : Icc 0 T₂ ⊆ Icc 0 t := Icc_subset_Icc_right (by linarith)
  have hw₂_cont : ContinuousOn (fun s ↦ v s ^ (1 - β)) (Icc 0 T₂) :=
    (hv.mono (hsub₂.trans Icc_subset_Ici_self)).rpow_const
      fun s hs ↦ Or.inl (hv_pos s (hsub₂ hs)).ne'
  have hw₂_deriv : ∀ s ∈ Ico 0 T₂,
      HasDerivWithinAt (fun r ↦ v r ^ (1 - β)) ((1 - β) * v s ^ ((1 - β) - 1) * v' s)
        (Ici s) s := fun s hs ↦
    ((hvd s hs.1).rpow_const (Or.inl (hv_pos s (hsub₂ (Ico_subset_Icc_self hs))).ne')).congr_deriv
      (by ring)
  have hw₂_le : ∀ s ∈ Ico 0 T₂,
      c₂ * (β - 1) ≤ (1 - β) * v s ^ ((1 - β) - 1) * v' s := fun s hs ↦ by
    have hs_mem : s ∈ Icc 0 t := hsub₂ (Ico_subset_Icc_self hs)
    have hvs := hv_pos s hs_mem
    have h1 : 0 ≤ c₁ * v s ^ γ := mul_nonneg hc₁.le (Real.rpow_nonneg hvs.le _)
    have hvs' : v' s ≤ -c₂ * v s ^ β := by linarith [hdec s hs_mem.1 (hgtR s hs_mem)]
    have hcoeff : (1 - β) * v s ^ ((1 - β) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos hvs _).le
    have hmul := mul_le_mul_of_nonpos_left hvs' hcoeff
    have hpow : v s ^ ((1 - β) - 1) * v s ^ β = 1 := by
      rw [← Real.rpow_add hvs, show ((1 - β) - 1) + β = 0 by ring, Real.rpow_zero]
    calc c₂ * (β - 1) = c₂ * (β - 1) * (v s ^ ((1 - β) - 1) * v s ^ β) := by rw [hpow, mul_one]
      _ = (1 - β) * v s ^ ((1 - β) - 1) * (-c₂ * v s ^ β) := by ring
      _ ≤ (1 - β) * v s ^ ((1 - β) - 1) * v' s := hmul
  have hw₂_bound := add_mul_le_of_le_hasDerivWithinAt hT₂.le hw₂_cont hw₂_deriv hw₂_le
  have hT₂_mul : c₂ * (β - 1) * (T₂ - 0) = 1 := by
    have hne : c₂ * (β - 1) ≠ 0 := (mul_pos hc₂ (sub_pos.mpr hβ)).ne'
    dsimp [T₂]; rw [sub_zero, mul_inv_cancel₀ hne]
  have hw₂_gt_one : 1 < v T₂ ^ (1 - β) := by
    have h0 : 0 < v 0 ^ (1 - β) := Real.rpow_pos_of_pos (hv_pos 0 ⟨le_rfl, by linarith⟩) _
    linarith
  have hvT₂_lt_one : v T₂ < 1 := by
    by_contra! h1le
    have hle1 := Real.rpow_le_rpow_of_nonpos zero_lt_one h1le (show 1 - β ≤ 0 by linarith)
    rw [Real.one_rpow] at hle1
    linarith
  have hsub₁ : Icc T₂ (T₂ + T₁) ⊆ Icc 0 t := Icc_subset_Icc hT₂.le hT_le
  have hw₁_cont : ContinuousOn (fun s ↦ v s ^ (1 - γ)) (Icc T₂ (T₂ + T₁)) :=
    (hv.mono (hsub₁.trans Icc_subset_Ici_self)).rpow_const
      fun s hs ↦ Or.inl (hv_pos s (hsub₁ hs)).ne'
  have hw₁_deriv : ∀ s ∈ Ico T₂ (T₂ + T₁),
      HasDerivWithinAt (fun r ↦ v r ^ (1 - γ)) ((1 - γ) * v s ^ ((1 - γ) - 1) * v' s)
        (Ici s) s := fun s hs ↦
    ((hvd s (hT₂.le.trans hs.1)).rpow_const
      (Or.inl (hv_pos s (hsub₁ (Ico_subset_Icc_self hs))).ne')).congr_deriv (by ring)
  have hw₁_le : ∀ s ∈ Ico T₂ (T₂ + T₁),
      (1 - γ) * v s ^ ((1 - γ) - 1) * v' s ≤ -(c₁ * (1 - γ)) := fun s hs ↦ by
    have hs_mem : s ∈ Icc 0 t := hsub₁ (Ico_subset_Icc_self hs)
    have hvs := hv_pos s hs_mem
    have h2 : 0 ≤ c₂ * v s ^ β := mul_nonneg hc₂.le (Real.rpow_nonneg hvs.le _)
    have hvs' : v' s ≤ -c₁ * v s ^ γ := by linarith [hdec s hs_mem.1 (hgtR s hs_mem)]
    have hcoeff : 0 ≤ (1 - γ) * v s ^ ((1 - γ) - 1) :=
      mul_nonneg (sub_pos.mpr hγ₁).le (Real.rpow_pos_of_pos hvs _).le
    have hmul := mul_le_mul_of_nonneg_left hvs' hcoeff
    have hpow : v s ^ ((1 - γ) - 1) * v s ^ γ = 1 := by
      rw [← Real.rpow_add hvs, show ((1 - γ) - 1) + γ = 0 by ring, Real.rpow_zero]
    calc (1 - γ) * v s ^ ((1 - γ) - 1) * v' s
        ≤ (1 - γ) * v s ^ ((1 - γ) - 1) * (-c₁ * v s ^ γ) := hmul
      _ = -(c₁ * (1 - γ)) * (v s ^ ((1 - γ) - 1) * v s ^ γ) := by ring
      _ = -(c₁ * (1 - γ)) := by rw [hpow, mul_one]
  have hw₁_bound := le_add_mul_of_hasDerivWithinAt_le (by linarith) hw₁_cont hw₁_deriv hw₁_le
  have hT₁_mul : -(c₁ * (1 - γ)) * ((T₂ + T₁) - T₂) = -1 := by
    have hne : c₁ * (1 - γ) ≠ 0 := (mul_pos hc₁ (sub_pos.mpr hγ₁)).ne'
    dsimp [T₁]; rw [add_sub_cancel_left, neg_mul, mul_inv_cancel₀ hne]
  have hw₁_T₂_lt : v T₂ ^ (1 - γ) < 1 := by
    have hlt1 := Real.rpow_lt_rpow (hv_pos T₂ ⟨hT₂.le, by linarith⟩).le hvT₂_lt_one
      (sub_pos.mpr hγ₁)
    rwa [Real.one_rpow] at hlt1
  have hw₁_pos : 0 < v (T₂ + T₁) ^ (1 - γ) :=
    Real.rpow_pos_of_pos (hv_pos (T₂ + T₁) ⟨by linarith, hT_le⟩) _
  linarith

/-- **Forward invariance and global upper bound for practical fixed-time differential
inequalities**: if `v` is continuous and nonnegative on `[0, ∞)` with right-derivative
`v' t ≤ -k₁ * v t ^ γ - k₂ * v t ^ β + δ` whenever `v t > R` (where
`R = PaperLib.ODE.practicalFixedTimeResidualBound k₁ k₂ γ β θ δ`), then `v t ≤ max (v 0) R` for
all `t ≥ 0`. -/
theorem le_max_practicalFixedTimeResidualBound_of_deriv_le
    {v v' : ℝ → ℝ} {k₁ k₂ γ β θ δ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ : 0 < γ) (hβ : 0 < β)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ : 0 < δ)
    (hv : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ (0 : ℝ), 0 ≤ v t)
    (hvd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt v (v' t) (Ici t) t)
    (hle : ∀ t ≥ (0 : ℝ), practicalFixedTimeResidualBound k₁ k₂ γ β θ δ < v t →
      v' t ≤ -k₁ * v t ^ γ - k₂ * v t ^ β + δ)
    {t : ℝ} (ht : 0 ≤ t) :
    v t ≤ max (v 0) (practicalFixedTimeResidualBound k₁ k₂ γ β θ δ) := by
  refine le_max_barrier_of_deriv_le_nonpos hv hvd (fun s hs hgt ↦ ?_) ht
  have halg := neg_mul_rpow_add_le_of_practicalFixedTimeResidualBound_lt
    hk₁ hk₂ hγ hβ hθ₀ hδ.le hgt
  have h1 : 0 ≤ k₁ * (1 - θ) * v s ^ γ :=
    mul_nonneg (mul_nonneg hk₁.le (sub_pos.mpr hθ₁).le) (Real.rpow_nonneg (hv_nn s hs) _)
  have h2 : 0 ≤ k₂ * (1 - θ) * v s ^ β :=
    mul_nonneg (mul_nonneg hk₂.le (sub_pos.mpr hθ₁).le) (Real.rpow_nonneg (hv_nn s hs) _)
  linarith [hle s hs hgt]

/-- **Practical fixed-time differential inequality comparison**: if `v` is continuous and
nonnegative on `[0, ∞)` with right-derivative `v' t ≤ -k₁ * v t ^ γ - k₂ * v t ^ β + δ` whenever
`v t > R` (where `R = PaperLib.ODE.practicalFixedTimeResidualBound k₁ k₂ γ β θ δ`), then
`v t ≤ R` for all `t ≥ PaperLib.ODE.practicalFixedTimeSettlingBound k₁ k₂ γ β θ`. -/
theorem le_practicalFixedTimeResidualBound_of_deriv_le
    {v v' : ℝ → ℝ} {k₁ k₂ γ β θ δ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hβ : 1 < β)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ : 0 < δ)
    (hv : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ (0 : ℝ), 0 ≤ v t)
    (hvd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt v (v' t) (Ici t) t)
    (hle : ∀ t ≥ (0 : ℝ), practicalFixedTimeResidualBound k₁ k₂ γ β θ δ < v t →
      v' t ≤ -k₁ * v t ^ γ - k₂ * v t ^ β + δ)
    {t : ℝ} (ht : practicalFixedTimeSettlingBound k₁ k₂ γ β θ ≤ t) :
    v t ≤ practicalFixedTimeResidualBound k₁ k₂ γ β θ δ := by
  have hc₁ : 0 < k₁ * (1 - θ) := mul_pos hk₁ (sub_pos.mpr hθ₁)
  have hc₂ : 0 < k₂ * (1 - θ) := mul_pos hk₂ (sub_pos.mpr hθ₁)
  have hR : 0 ≤ practicalFixedTimeResidualBound k₁ k₂ γ β θ δ :=
    (practicalFixedTimeResidualBound_pos hk₁ hk₂ hθ₀ hδ).le
  refine le_barrier_of_deriv_le_neg_power hc₁ hc₂ hγ₁ hβ hR hv hv_nn hvd (fun s hs hgt ↦ ?_) ?_
  · have halg := neg_mul_rpow_add_le_of_practicalFixedTimeResidualBound_lt
      hk₁ hk₂ hγ₀ (zero_lt_one.trans hβ) hθ₀ hδ.le hgt
    linarith [hle s hs hgt]
  · simpa only [practicalFixedTimeSettlingBound_def] using ht

/-- **Existential settling-time form of practical fixed-time comparison**: under the practical
fixed-time differential inequality, there exists
`0 ≤ T ≤ PaperLib.ODE.practicalFixedTimeSettlingBound` such that
`v t ≤ PaperLib.ODE.practicalFixedTimeResidualBound` for all `t ≥ T`. -/
theorem exists_settlingTime_practicalFixedTime_of_deriv_le
    {v v' : ℝ → ℝ} {k₁ k₂ γ β θ δ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hβ : 1 < β)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ : 0 < δ)
    (hv : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ (0 : ℝ), 0 ≤ v t)
    (hvd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt v (v' t) (Ici t) t)
    (hle : ∀ t ≥ (0 : ℝ), practicalFixedTimeResidualBound k₁ k₂ γ β θ δ < v t →
      v' t ≤ -k₁ * v t ^ γ - k₂ * v t ^ β + δ) :
    ∃ T ≥ (0 : ℝ), T ≤ practicalFixedTimeSettlingBound k₁ k₂ γ β θ ∧
      ∀ t ≥ T, v t ≤ practicalFixedTimeResidualBound k₁ k₂ γ β θ δ :=
  ⟨practicalFixedTimeSettlingBound k₁ k₂ γ β θ,
    (practicalFixedTimeSettlingBound_pos hk₁ hk₂ hγ₁ hβ hθ₁).le, le_rfl,
    fun _ ht ↦ le_practicalFixedTimeResidualBound_of_deriv_le
      hk₁ hk₂ hγ₀ hγ₁ hβ hθ₀ hθ₁ hδ hv hv_nn hvd hle ht⟩

/-- **Exact Polyakov fixed-time extinction (`δ = 0`)**: if `v` is continuous and nonnegative on
`[0, ∞)` with right-derivative `v' t ≤ -k₁ * v t ^ γ - k₂ * v t ^ β` (`k₁, k₂ > 0`,
`0 < γ < 1 < β`), then `v t = 0` for all `t ≥ (k₁ * (1 - γ))⁻¹ + (k₂ * (β - 1))⁻¹`. -/
theorem eq_zero_of_fixedTime_deriv_le {v v' : ℝ → ℝ} {k₁ k₂ γ β : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hβ : 1 < β)
    (hv : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ (0 : ℝ), 0 ≤ v t)
    (hvd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt v (v' t) (Ici t) t)
    (hle : ∀ t ≥ (0 : ℝ), v' t ≤ -k₁ * v t ^ γ - k₂ * v t ^ β)
    {t : ℝ} (ht : (k₁ * (1 - γ))⁻¹ + (k₂ * (β - 1))⁻¹ ≤ t) :
    v t = 0 := by
  let T₀ : ℝ := (k₁ * (1 - γ))⁻¹ + (k₂ * (β - 1))⁻¹
  have hT₀ : 0 < T₀ :=
    add_pos (inv_pos.mpr (mul_pos hk₁ (sub_pos.mpr hγ₁)))
      (inv_pos.mpr (mul_pos hk₂ (sub_pos.mpr hβ)))
  have hgt : ∀ s > T₀, v s = 0 := fun s hs ↦ by
    have hs_pos : 0 < s := hT₀.trans hs
    let θ : ℝ := (1 - T₀ / s) / 2
    have hdiv_lt : T₀ / s < 1 := (div_lt_one hs_pos).mpr hs
    have hdiv_pos : 0 < T₀ / s := div_pos hT₀ hs_pos
    have hθ₀ : 0 < θ := by dsimp [θ]; linarith
    have hθ₁ : θ < 1 := by dsimp [θ]; linarith
    have hsettle : practicalFixedTimeSettlingBound k₁ k₂ γ β θ ≤ s := by
      rw [practicalFixedTimeSettlingBound_def]
      have h1m : T₀ / s < 1 - θ := by dsimp [θ]; linarith
      have h1m_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
      have heq : (k₁ * (1 - θ) * (1 - γ))⁻¹ + (k₂ * (1 - θ) * (β - 1))⁻¹ =
          T₀ / (1 - θ) := by
        dsimp [T₀]; field_simp [h1m_pos.ne']
      rw [heq, div_le_iff₀ h1m_pos, mul_comm]
      exact ((div_lt_iff₀ hs_pos).mp h1m).le
    have hle_eps : ∀ ε > (0 : ℝ), v s ≤ ε := fun ε hε ↦ by
      let δ : ℝ := k₁ * θ * ε ^ γ
      have hδ : 0 < δ := by positivity
      have hcomp := le_practicalFixedTimeResidualBound_of_deriv_le
        hk₁ hk₂ hγ₀ hγ₁ hβ hθ₀ hθ₁ hδ hv hv_nn hvd
        (fun r hr _ ↦ by linarith [hle r hr]) hsettle
      have hmin : practicalFixedTimeResidualBound k₁ k₂ γ β θ δ ≤ (δ / (k₁ * θ)) ^ γ⁻¹ := by
        rw [practicalFixedTimeResidualBound_def]; exact min_le_left _ _
      have heq : (δ / (k₁ * θ)) ^ γ⁻¹ = ε := by
        have hdiv : δ / (k₁ * θ) = ε ^ γ := by
          dsimp [δ]; field_simp [hk₁.ne', hθ₀.ne']
        rw [hdiv, ← Real.rpow_mul hε.le, mul_inv_cancel₀ hγ₀.ne', Real.rpow_one]
      exact hcomp.trans (hmin.trans_eq heq)
    have hvs0 : v s ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      simpa only [zero_add] using hle_eps ε hε
    exact le_antisymm hvs0 (hv_nn s hs_pos.le)
  rcases ht.eq_or_lt with rfl | hlt
  · have hcont : ContinuousWithinAt v (Ioi T₀) T₀ :=
      (hv T₀ hT₀.le).mono fun _ hr ↦ hT₀.le.trans hr.le
    have hev : v =ᶠ[𝓝[>] T₀] fun _ ↦ (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun s hs ↦ hgt s hs
    exact tendsto_nhds_unique hcont.tendsto (tendsto_const_nhds.congr' hev.symm)
  · exact hgt t hlt

end FixedTimeComparison

/-! ### 3. Lyapunov Criterion and Radial-Unboundedness Sharpness -/

section LyapunovCriterion

/-- **Uniform class-$\mathcal{K}_\infty$ Lyapunov criterion for practical fixed-time stability**:
if a family `V δ : E → ℝ` (`δ > 0`) is uniformly sandwiched by class-$\mathcal{K}_\infty$ functions
`γ₁ ‖x‖ ≤ V δ x ≤ γ₂ ‖x‖` and obeys `v' t ≤ -k₁ * V δ (sol x₀ t) ^ γ - k₂ * V δ (sol x₀ t) ^ β + δ`
whenever `V δ (sol x₀ t) > PaperLib.ODE.practicalFixedTimeResidualBound k₁ k₂ γ β θ δ`, then `sol`
is practically fixed-time stable at `0`. -/
theorem isPracticallyFixedTimeStable_of_lyapunov {E : Type*} [NormedAddCommGroup E]
    {sol : E → ℝ → E} {V : ℝ → E → ℝ} {γ₁ γ₂ : ℝ → ℝ} {k₁ k₂ γ β θ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγ₀ : 0 < γ) (hγ₁_lt : γ < 1) (hβ : 1 < β)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hinit : ∀ x₀ : E, sol x₀ 0 = x₀)
    (hγ₁ : IsClassKInf γ₁) (hγ₂ : IsClassKInf γ₂)
    (hbounds : ∀ δ > (0 : ℝ), ∀ x : E, γ₁ ‖x‖ ≤ V δ x ∧ V δ x ≤ γ₂ ‖x‖)
    (hcont : ∀ δ > (0 : ℝ), ∀ x₀ : E, ContinuousOn (fun t ↦ V δ (sol x₀ t)) (Ici 0))
    (hdec : ∀ δ > (0 : ℝ), ∀ x₀ : E, ∃ v' : ℝ → ℝ,
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ V δ (sol x₀ s)) (v' t) (Ici t) t) ∧
      (∀ t ≥ (0 : ℝ), practicalFixedTimeResidualBound k₁ k₂ γ β θ δ < V δ (sol x₀ t) →
        v' t ≤ -k₁ * V δ (sol x₀ t) ^ γ - k₂ * V δ (sol x₀ t) ^ β + δ)) :
    IsPracticallyFixedTimeStable sol := by
  rw [isPracticallyFixedTimeStable_iff]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have hγ₁_pos : 0 < γ₁ ε := hγ₁.isClassK.pos hε
    let δ : ℝ := (k₁ * θ * (γ₁ ε) ^ γ) / 2
    have hδ : 0 < δ := by positivity
    have hR_lt : practicalFixedTimeResidualBound k₁ k₂ γ β θ δ < γ₁ ε := by
      have hmin : practicalFixedTimeResidualBound k₁ k₂ γ β θ δ ≤ (δ / (k₁ * θ)) ^ γ⁻¹ := by
        rw [practicalFixedTimeResidualBound_def]; exact min_le_left _ _
      have hdiv_lt : δ / (k₁ * θ) < (γ₁ ε) ^ γ := by
        have hpos_pow : 0 < (γ₁ ε) ^ γ := Real.rpow_pos_of_pos hγ₁_pos γ
        have heq : δ / (k₁ * θ) = (γ₁ ε) ^ γ / 2 := by
          dsimp [δ]; field_simp [hk₁.ne', hθ₀.ne']
        linarith
      have hpow_lt := Real.rpow_lt_rpow (div_nonneg hδ.le (mul_pos hk₁ hθ₀).le)
        hdiv_lt (inv_pos.mpr hγ₀)
      rw [← Real.rpow_mul hγ₁_pos.le, mul_inv_cancel₀ hγ₀.ne', Real.rpow_one] at hpow_lt
      exact hmin.trans_lt hpow_lt
    obtain ⟨r₀, hr₀, hr₀_lt⟩ := hγ₂.isClassK.exists_pos_forall_lt hγ₁_pos
    refine ⟨r₀, hr₀, fun x₀ hx₀ t ht ↦ ?_⟩
    obtain ⟨v', hvd, hle⟩ := hdec δ hδ x₀
    have hv_nn : ∀ s ≥ (0 : ℝ), 0 ≤ V δ (sol x₀ s) :=
      fun s _ ↦ (hγ₁.isClassK.nonneg (norm_nonneg _)).trans (hbounds δ hδ (sol x₀ s)).1
    have hbound := le_max_practicalFixedTimeResidualBound_of_deriv_le
      hk₁ hk₂ hγ₀ (zero_lt_one.trans hβ) hθ₀ hθ₁ hδ (hcont δ hδ x₀) hv_nn hvd hle ht
    have hx₀_lt : V δ (sol x₀ 0) < γ₁ ε := by
      rw [hinit x₀]
      exact (hbounds δ hδ x₀).2.trans_lt (hr₀_lt ‖x₀‖ ⟨norm_nonneg _, hx₀⟩)
    have hVt_lt : V δ (sol x₀ t) < γ₁ ε := hbound.trans_lt (max_lt hx₀_lt hR_lt)
    exact hγ₁.isClassK.lt_of_apply_lt (norm_nonneg _) hε.le
      ((hbounds δ hδ (sol x₀ t)).1.trans_lt hVt_lt)
  · let T₀ : ℝ := practicalFixedTimeSettlingBound k₁ k₂ γ β θ
    have hT₀ : 0 < T₀ := practicalFixedTimeSettlingBound_pos hk₁ hk₂ hγ₁_lt hβ hθ₁
    have hγ₁_pos : 0 < γ₁ ε := hγ₁.isClassK.pos hε
    let δ : ℝ := k₁ * θ * (γ₁ ε) ^ γ
    have hδ : 0 < δ := by positivity
    have hR_le : practicalFixedTimeResidualBound k₁ k₂ γ β θ δ ≤ γ₁ ε := by
      have hmin : practicalFixedTimeResidualBound k₁ k₂ γ β θ δ ≤ (δ / (k₁ * θ)) ^ γ⁻¹ := by
        rw [practicalFixedTimeResidualBound_def]; exact min_le_left _ _
      have heq : (δ / (k₁ * θ)) ^ γ⁻¹ = γ₁ ε := by
        have hdiv : δ / (k₁ * θ) = (γ₁ ε) ^ γ := by
          dsimp [δ]; field_simp [hk₁.ne', hθ₀.ne']
        rw [hdiv, ← Real.rpow_mul hγ₁_pos.le, mul_inv_cancel₀ hγ₀.ne', Real.rpow_one]
      exact hmin.trans_eq heq
    refine ⟨T₀ + 1, by linarith, fun x₀ ↦ ⟨T₀, hT₀.le, lt_add_one T₀, fun t ht ↦ ?_⟩⟩
    obtain ⟨v', hvd, hle⟩ := hdec δ hδ x₀
    have hv_nn : ∀ s ≥ (0 : ℝ), 0 ≤ V δ (sol x₀ s) :=
      fun s _ ↦ (hγ₁.isClassK.nonneg (norm_nonneg _)).trans (hbounds δ hδ (sol x₀ s)).1
    have hbound := le_practicalFixedTimeResidualBound_of_deriv_le
      hk₁ hk₂ hγ₀ hγ₁_lt hβ hθ₀ hθ₁ hδ (hcont δ hδ x₀) hv_nn hvd hle ht.le
    exact hγ₁.isClassK.le_of_apply_le (norm_nonneg _) hε.le
      ((hbounds δ hδ (sol x₀ t)).1.trans (hbound.trans hR_le))

/-- **Sharpness counterexample without radial unboundedness / uniform decrescence**: on `ℝ`, the
stationary flow `sol x₀ t = x₀` admits the continuous positive-definite family
`V δ x = min δ 1 / 4 * x ^ 2 / (1 + x ^ 2)` satisfying the practical fixed-time differential
inequality `v' t ≤ -k₁ * V δ (sol x₀ t) ^ γ - k₂ * V δ (sol x₀ t) ^ β + δ` for every `δ > 0`
(with `k₁ = min δ 1`, `k₂ = 1`, `γ = 1 / 2`, `β = 2`, `θ = 1 / 2`), yet each `V δ` fails radial
unboundedness, `V` admits no uniform class-$\mathcal{K}_\infty$ lower bound across `δ > 0`, and
`sol` is not practically fixed-time stable. -/
theorem not_isPracticallyFixedTimeStable_without_radial_unboundedness :
    (let sol : ℝ → ℝ → ℝ := fun x₀ _ ↦ x₀
    let V : ℝ → ℝ → ℝ := fun δ x ↦ min δ 1 / 4 * x ^ 2 / (1 + x ^ 2)
    (∀ δ > (0 : ℝ), Continuous (V δ) ∧ V δ 0 = 0 ∧ ∀ x ≠ (0 : ℝ), 0 < V δ x) ∧
    (∀ δ > (0 : ℝ), ∃ k₁ > (0 : ℝ), ∃ k₂ > (0 : ℝ),
      ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ β > (1 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∀ x₀ : ℝ, ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt (fun s ↦ V δ (sol x₀ s)) 0 (Ici t) t ∧
        (0 : ℝ) ≤ -k₁ * V δ (sol x₀ t) ^ γ - k₂ * V δ (sol x₀ t) ^ β + δ) ∧
    (∀ δ > (0 : ℝ), ¬ Tendsto (V δ) atTop atTop) ∧
    (¬ ∃ γ₁ : ℝ → ℝ, IsClassKInf γ₁ ∧ ∀ δ > (0 : ℝ), ∀ x : ℝ, γ₁ ‖x‖ ≤ V δ x) ∧
    ¬ IsPracticallyFixedTimeStable sol) := by
  dsimp only
  have hV_nonneg : ∀ δ > (0 : ℝ), ∀ x : ℝ, 0 ≤ min δ 1 / 4 * x ^ 2 / (1 + x ^ 2) :=
    fun δ hδ x ↦ div_nonneg (mul_nonneg (div_nonneg (lt_min hδ zero_lt_one).le (by norm_num))
      (sq_nonneg x)) (by positivity)
  have hV_upper : ∀ δ > (0 : ℝ), ∀ x : ℝ, min δ 1 / 4 * x ^ 2 / (1 + x ^ 2) ≤ min δ 1 / 4 :=
    fun δ hδ x ↦ by
      have hden : (0 : ℝ) < 1 + x ^ 2 := by positivity
      have hfrac : x ^ 2 / (1 + x ^ 2) ≤ 1 := (div_le_one hden).mpr (by linarith)
      calc min δ 1 / 4 * x ^ 2 / (1 + x ^ 2)
          = (min δ 1 / 4) * (x ^ 2 / (1 + x ^ 2)) := by ring
        _ ≤ (min δ 1 / 4) * 1 :=
            mul_le_mul_of_nonneg_left hfrac (div_nonneg (lt_min hδ zero_lt_one).le (by norm_num))
        _ = min δ 1 / 4 := mul_one _
  refine ⟨fun δ hδ ↦ ⟨?_, by simp, fun x hx ↦ ?_⟩, fun δ hδ ↦ ?_, fun δ hδ htop ↦ ?_,
    fun ⟨γ₁, hγ₁, hle⟩ ↦ ?_, fun hstab ↦ ?_⟩
  · exact (continuous_const.mul (continuous_pow 2)).div
      (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity
  · exact div_pos (mul_pos (div_pos (lt_min hδ zero_lt_one) (by norm_num)) (sq_pos_of_ne_zero hx))
      (by positivity)
  · refine ⟨min δ 1, lt_min hδ zero_lt_one, 1, zero_lt_one, 1 / 2, by norm_num, 2, by norm_num,
      1 / 2, by norm_num, fun x₀ t _ ↦ ⟨hasDerivWithinAt_const t (Ici t) _, ?_⟩⟩
    set u : ℝ := min δ 1 / 4 * x₀ ^ 2 / (1 + x₀ ^ 2)
    have hu0 : 0 ≤ u := hV_nonneg δ hδ x₀
    have hu_up : u ≤ min δ 1 / 4 := hV_upper δ hδ x₀
    have hhalf : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq
        (by norm_num)]
    have hu_half : u ^ (1 / 2 : ℝ) ≤ 1 / 2 :=
      (Real.rpow_le_rpow hu0 (hu_up.trans (by linarith [min_le_right δ 1])) (by norm_num)).trans_eq
        hhalf
    have hterm1 : min δ 1 * u ^ (1 / 2 : ℝ) ≤ δ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hu_half (lt_min hδ zero_lt_one).le
      linarith [min_le_left δ 1]
    have hterm2 : 1 * u ^ (2 : ℝ) ≤ δ / 2 := by
      rw [Real.rpow_two]
      have hu_quarter : u ≤ 1 / 4 := hu_up.trans (by linarith [min_le_right δ 1])
      have hu_delta : u ≤ δ / 4 := hu_up.trans (by linarith [min_le_left δ 1])
      nlinarith
    linarith
  · obtain ⟨R, hR⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (min δ 1 / 4 + 1))
    linarith [hR (max R 0) (le_max_left R 0), hV_upper δ hδ (max R 0)]
  · have hpos : 0 < γ₁ 1 := hγ₁.isClassK.pos zero_lt_one
    have h1 := hle (γ₁ 1) hpos 1
    rw [Real.norm_of_nonneg zero_le_one] at h1
    linarith [hV_upper (γ₁ 1) hpos 1, min_le_left (γ₁ 1) 1]
  · obtain ⟨Tmax, _, hset⟩ := (isPracticallyFixedTimeStable_iff.mp hstab).2 1 zero_lt_one
    obtain ⟨T, _, _, ht⟩ := hset 2
    have hle1 := ht (T + 1) (lt_add_one T)
    norm_num at hle1

end LyapunovCriterion

end PaperLib.ODE
