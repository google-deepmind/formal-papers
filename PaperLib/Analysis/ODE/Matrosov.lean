/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousStability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# Matrosov's Uniform Asymptotic Stability Theorem and Sharpness Counterexamples

V. M. Matrosov (*J. Appl. Math. Mech.* 26(5), 1337–1353, 1962; H. K. Khalil, *Nonlinear Systems*,
3rd ed., Prentice Hall, 2002) proved uniform asymptotic stability of `x' = f(t, x)` on `ball 0 H`
in a proper real Banach space under joint continuity and uniform boundedness of `f`, negative
semidefinite rate `lyapunovDeriv V f ≤ Vstar ≤ 0`, and definite nonvanishing of
`lyapunovDeriv W f` near `{x ∈ ball 0 H | Vstar x = 0}`.

## Main declarations

* `ODE.IsDefinitelyNonzeroOn`, `ODE.isDefinitelyNonzeroOn_empty`,
  `ODE.IsDefinitelyNonzeroOn.mono_set`, `ODE.IsDefinitelyNonzeroOn.anti_radius`,
  `ODE.isDefinitelyNonzeroOn_iff_infDist`, `ODE.isDefinitelyNonzeroOn_iff_lt_radius`.
* `ODE.isNonautUniformlyAsymptoticallyStable_matrosov`: Matrosov's uniform asymptotic stability
  theorem on proper real Banach spaces.
* `ODE.planarDampedOscillator`, `ODE.isDefinitelyNonzeroOn_planarDampedOscillator`,
  `ODE.isNonautUniformlyAsymptoticallyStable_planarDampedOscillator`: positive planar witness.
* `ODE.planarCubicRotField`, `ODE.switchedMatrosovField`, `ODE.switchedMatrosovField_not_uas_spec`,
  `ODE.exists_piecewiseContinuous_matrosov_not_uas`: sharpness of joint continuity in `t`.
* `ODE.smoothBurstInvPhase`, `ODE.smoothBurstPhase`, `ODE.smoothBurstRate`,
  `ODE.unboundedMatrosovField`, `ODE.unboundedMatrosovField_not_uas_spec`,
  `ODE.exists_unbounded_continuous_matrosov_not_uas`: sharpness of uniform boundedness `‖f‖ ≤ X`.

## References

* Majid Akbarian, *Beyond the stability*, arXiv:2507.04718 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

/-! ### 1. Definite Nonvanishing on Zero-Dissipation Ensembles -/

section DefinitelyNonzero
variable {E : Type*} [NormedAddCommGroup E]

/-- `g : ℝ → E → ℝ` is **definitely nonzero** on `M` within `ball 0 H` if on every annulus
`α < ‖x‖ < A` (`0 < α < A < H`) some `r₁, ξ > 0` give `ξ < |g t x|` within `r₁` of `M`. -/
def IsDefinitelyNonzeroOn (g : ℝ → E → ℝ) (M : Set E) (H : ℝ) : Prop :=
  ∀ α A, 0 < α → α < A → A < H → ∃ r₁ > 0, ∃ ξ > 0,
    ∀ t ≥ 0, ∀ x : E, α < ‖x‖ → ‖x‖ < A → (∃ x₀ ∈ M, dist x x₀ < r₁) → ξ < |g t x|

theorem isDefinitelyNonzeroOn_def (g : ℝ → E → ℝ) (M : Set E) (H : ℝ) :
    IsDefinitelyNonzeroOn g M H = (∀ α A, 0 < α → α < A → A < H → ∃ r₁ > 0, ∃ ξ > 0,
      ∀ t ≥ 0, ∀ x : E, α < ‖x‖ → ‖x‖ < A → (∃ x₀ ∈ M, dist x x₀ < r₁) → ξ < |g t x|) := by rfl

@[simp, grind =] theorem isDefinitelyNonzeroOn_iff {g : ℝ → E → ℝ} {M : Set E} {H : ℝ} :
    IsDefinitelyNonzeroOn g M H ↔ ∀ α A, 0 < α → α < A → A < H → ∃ r₁ > 0, ∃ ξ > 0,
      ∀ t ≥ 0, ∀ x : E, α < ‖x‖ → ‖x‖ < A → (∃ x₀ ∈ M, dist x x₀ < r₁) → ξ < |g t x| := by rfl

/-- On `M = ∅`, `ODE.IsDefinitelyNonzeroOn` holds vacuously. -/
theorem isDefinitelyNonzeroOn_empty (g : ℝ → E → ℝ) (H : ℝ) :
    IsDefinitelyNonzeroOn g (∅ : Set E) H :=
  fun _ _ _ _ _ ↦ ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ ⟨_, hx₀, _⟩ ↦ hx₀.elim⟩

/-- Subset contravariance of `ODE.IsDefinitelyNonzeroOn` in `M`. -/
theorem IsDefinitelyNonzeroOn.mono_set {g : ℝ → E → ℝ} {M₁ M₂ : Set E} {H : ℝ}
    (hg : IsDefinitelyNonzeroOn g M₂ H) (hM : M₁ ⊆ M₂) : IsDefinitelyNonzeroOn g M₁ H :=
  fun α A hα hαA hAH ↦ let ⟨r₁, hr₁, ξ, hξ, hb⟩ := hg α A hα hαA hAH
    ⟨r₁, hr₁, ξ, hξ, fun t ht x hxα hxA ⟨x₀, hx₀, hd⟩ ↦ hb t ht x hxα hxA ⟨x₀, hM hx₀, hd⟩⟩

/-- Radius monotonicity of `ODE.IsDefinitelyNonzeroOn` when shrinking `H`. -/
theorem IsDefinitelyNonzeroOn.anti_radius {g : ℝ → E → ℝ} {M : Set E} {H₁ H₂ : ℝ}
    (hg : IsDefinitelyNonzeroOn g M H₂) (hH : H₁ ≤ H₂) : IsDefinitelyNonzeroOn g M H₁ :=
  fun α A hα hαA hAH₁ ↦ hg α A hα hαA (hAH₁.trans_le hH)

/-- For nonempty `M`, `ODE.IsDefinitelyNonzeroOn` is equivalent to `Metric.infDist x M < r₁`. -/
theorem isDefinitelyNonzeroOn_iff_infDist {g : ℝ → E → ℝ} {M : Set E} {H : ℝ} (hM : M.Nonempty) :
    IsDefinitelyNonzeroOn g M H ↔ ∀ α A, 0 < α → α < A → A < H → ∃ r₁ > 0, ∃ ξ > 0,
      ∀ t ≥ 0, ∀ x : E, α < ‖x‖ → ‖x‖ < A → Metric.infDist x M < r₁ → ξ < |g t x| := by
  simp only [isDefinitelyNonzeroOn_iff, Metric.infDist_lt_iff hM]

/-- Extracting a witness radius `r₁` bounded above by any prescribed `d > 0` (`0 < r₁ < d`). -/
theorem IsDefinitelyNonzeroOn.exists_lt_radius {g : ℝ → E → ℝ} {M : Set E} {H α A d : ℝ}
    (hg : IsDefinitelyNonzeroOn g M H) (hα : 0 < α) (hαA : α < A) (hAH : A < H) (hd : 0 < d) :
    ∃ r₁, (0 < r₁ ∧ r₁ < d) ∧ ∃ ξ > 0,
      ∀ t ≥ 0, ∀ x : E, α < ‖x‖ → ‖x‖ < A → (∃ x₀ ∈ M, dist x x₀ < r₁) → ξ < |g t x| := by
  obtain ⟨r₁, hr₁, ξ, hξ, hb⟩ := hg α A hα hαA hAH
  exact ⟨min r₁ (d / 2),
    ⟨lt_min hr₁ (half_pos hd), (min_le_right _ _).trans_lt (half_lt_self hd)⟩, ξ, hξ,
    fun t ht x hxα hxA ⟨x₀, hx₀, hd₀⟩ ↦
      hb t ht x hxα hxA ⟨x₀, hx₀, hd₀.trans_le (min_le_left _ _)⟩⟩

/-- Equivalence between `ODE.IsDefinitelyNonzeroOn` and the bounded-radius form `0 < r₁ < d`. -/
theorem isDefinitelyNonzeroOn_iff_lt_radius {g : ℝ → E → ℝ} {M : Set E} {H : ℝ} :
    IsDefinitelyNonzeroOn g M H ↔ ∀ α A d, 0 < α → α < A → A < H → 0 < d →
      ∃ r₁, (0 < r₁ ∧ r₁ < d) ∧ ∃ ξ > 0,
        ∀ t ≥ 0, ∀ x : E, α < ‖x‖ → ‖x‖ < A → (∃ x₀ ∈ M, dist x x₀ < r₁) → ξ < |g t x| :=
  ⟨fun hg _ _ _ hα hαA hAH hd ↦ hg.exists_lt_radius hα hαA hAH hd,
    fun h α A hα hαA hAH ↦ let ⟨r₁, ⟨hr₁, _⟩, ξ, hξ, hb⟩ := h α A 1 hα hαA hAH zero_lt_one
      ⟨r₁, hr₁, ξ, hξ, hb⟩⟩

end DefinitelyNonzero

/-! ### 2. Matrosov's Uniform Asymptotic Stability Theorem -/

section MatrosovTheorem

private lemma exists_neg_off_nhd {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {Vstar : E → ℝ} {H α₀ A₀ ρ : ℝ} (hρ : 0 < ρ) (hA₀ : A₀ < H)
    (hVsc : ContinuousOn Vstar (ball 0 H)) (hVsn : ∀ x ∈ ball 0 H, Vstar x ≤ 0) :
    let Nhd : Set E := ⋃ x₀ ∈ {x ∈ ball (0 : E) H | Vstar x = 0}, ball x₀ ρ
    ∃ γ > 0, ∀ y, α₀ ≤ ‖y‖ → ‖y‖ ≤ A₀ → y ∉ Nhd → Vstar y ≤ -γ := by
  intro Nhd; let K : Set E := (closedBall 0 A₀ ∩ (fun y : E ↦ ‖y‖) ⁻¹' Ici α₀) \ Nhd
  have hKD : K ⊆ ball 0 H := fun y hy ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy.1.1).trans_lt hA₀)
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun y hyα hyA hyN ↦ False.elim ?_⟩
    have hyK : y ∈ K := ⟨⟨mem_closedBall_zero_iff.mpr hyA, hyα⟩, hyN⟩; rwa [hK_emp] at hyK
  · have hK_comp : IsCompact K := ((isCompact_closedBall (0 : E) A₀).inter_right
      ((isClosed_Ici (a := α₀)).preimage continuous_norm)).inter_right
      (isOpen_biUnion fun _ _ ↦ isOpen_ball).isClosed_compl
    obtain ⟨y₀, hy₀K, hy₀_max⟩ := hK_comp.exists_isMaxOn hK_ne (hVsc.mono hKD)
    have hy₀_neg : Vstar y₀ < 0 := (hVsn y₀ (hKD hy₀K)).lt_of_ne fun h0 ↦
      hy₀K.2 (mem_iUnion₂.mpr ⟨y₀, ⟨hKD hy₀K, h0⟩, mem_ball_self hρ⟩)
    exact ⟨-Vstar y₀, neg_pos.mpr hy₀_neg, fun y hyα hyA hyN ↦ by
      simpa using hy₀_max ⟨⟨mem_closedBall_zero_iff.mpr hyA, hyα⟩, hyN⟩⟩

private lemma gt_on_Icc_of_abs_gt {g : ℝ → ℝ} {a b ξ : ℝ} (hξ : 0 < ξ)
    (hcont : ContinuousOn g (Icc a b)) (habs : ∀ τ ∈ Icc a b, ξ < |g τ|) (hga : ξ < g a) :
    ∀ τ ∈ Icc a b, ξ < g τ := fun τ hτ ↦ (lt_abs.mp (habs τ hτ)).resolve_right fun hgτ_neg ↦ by
  obtain ⟨s, hsI, hgs⟩ := intermediate_value_Icc' hτ.1 (hcont.mono (Icc_subset_Icc_right hτ.2))
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (g τ) (g a))
  linarith [habs s ⟨hsI.1, hsI.2.trans hτ.2⟩, show |g s| = 0 by simp [hgs]]

private lemma dwell_time_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {W : ℝ → E → ℝ} {H L ξ a b : ℝ} {x : ℝ → E} (hξ : 0 < ξ)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ ball 0 H))
    (hf_lip : IsLocallyLipschitzInState f (ball 0 H))
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ ball 0 H))
    (hW_bnd : ∀ t ≥ 0, ∀ y ∈ ball 0 H, |W t y| ≤ L)
    (hx : IsNonautLocalSol f (ball 0 H) a b (x a) x)
    (habs : ∀ τ ∈ Icc a b, ξ < |lyapunovDeriv W f τ (x τ)|) : b - a ≤ 2 * L / ξ := by
  have hab : a ≤ b := hx.le_t₁; let g : ℝ → ℝ := fun τ ↦ lyapunovDeriv W f τ (x τ)
  have hg_cont : ContinuousOn g (Icc a b) := (continuousOn_lyapunovDeriv isOpen_ball hW
    hf_cont).comp (continuousOn_id.prodMk hx.continuousOn)
    fun τ hτ ↦ ⟨hx.nonneg_t₀.trans hτ.1, hx.mem_domain hτ⟩
  obtain ⟨hint, hftc⟩ := lyapunov_sub_eq_intervalIntegral isOpen_ball hW
    (IsPiecewiseContinuousInTime.of_continuousOn hf_cont) hf_lip hx
  have hWa := abs_le.mp (hW_bnd a hx.nonneg_t₀ (x a) (hx.mem_domain (left_mem_Icc.mpr hab)))
  have hWb := abs_le.mp (hW_bnd b (hx.nonneg_t₀.trans hab) (x b)
    (hx.mem_domain (right_mem_Icc.mpr hab)))
  refine (le_div_iff₀ hξ).mpr ?_; rcases lt_abs.mp (habs a (left_mem_Icc.mpr hab)) with hp | hn
  · have hle := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      fun τ hτ ↦ (gt_on_Icc_of_abs_gt hξ hg_cont habs hp τ hτ).le
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle; linarith
  · have hn_all := gt_on_Icc_of_abs_gt (g := fun τ ↦ -g τ) hξ hg_cont.neg
      (fun τ hτ ↦ by simpa using habs τ hτ) hn
    have hle := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      fun τ hτ ↦ (by linarith [hn_all τ hτ] : g τ ≤ -ξ)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle; linarith

/-- **Matrosov's Uniform Asymptotic Stability Theorem** on proper real Banach spaces. -/
theorem isNonautUniformlyAsymptoticallyStable_matrosov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : ℝ → E → E} {H X L : ℝ} {V W : ℝ → E → ℝ} {V₁ V₂ Vstar : E → ℝ}
    (hH : 0 < H) (hX : 0 < X) (hL : 0 < L) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ ball 0 H))
    (hf_lip : IsLocallyLipschitzInState f (ball 0 H))
    (hf_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, ‖f t x‖ ≤ X)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ ball 0 H))
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ ball 0 H))
    (hV₁_cont : ContinuousOn V₁ (ball 0 H)) (hV₁_pd : IsPositiveDefiniteOn V₁ (ball 0 H))
    (hV₂_cont : ContinuousOn V₂ (ball 0 H)) (hV₂_pd : IsPositiveDefiniteOn V₂ (ball 0 H))
    (hVstar_cont : ContinuousOn Vstar (ball 0 H))
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V₁ x ≤ V t x)
    (hV_hi : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V t x ≤ V₂ x)
    (hV_deriv : ∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x ≤ Vstar x)
    (hVstar_nonpos : ∀ x ∈ ball 0 H, Vstar x ≤ 0)
    (hW_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, |W t x| ≤ L)
    (hW_def : IsDefinitelyNonzeroOn (lyapunovDeriv W f) {x ∈ ball 0 H | Vstar x = 0} H) :
    IsNonautUniformlyAsymptoticallyStable f (ball 0 H) := by
  let D : Set E := ball 0 H
  have hf_pc := IsPiecewiseContinuousInTime.of_continuousOn hf_cont
  have hV_nonpos : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x ≤ 0 :=
    fun t ht x hx ↦ (hV_deriv t ht x hx).trans (hVstar_nonpos x hx)
  have hstab := isNonautUniformlyStable_of_lyapunovDeriv_nonpos isOpen_ball (mem_ball_self hH)
    hf0 hf_pc hf_lip hV hV₁_cont hV₁_pd hV₂_cont hV₂_pd hV_lo hV_hi hV_nonpos
  let A₀ : ℝ := H / 2; let A : ℝ := 3 * H / 4; have hA₀_pos : 0 < A₀ := half_pos hH
  have hA₀A : A₀ < A := by dsimp only [A₀, A]; linarith
  obtain ⟨δc, hδc_pos, hδc_glob, hδc_bnd⟩ := (isNonautUniformlyStable_iff.mp hstab).2.2 A₀ hA₀_pos
  let c : ℝ := min δc A₀; have hc_pos : 0 < c := lt_min hδc_pos hA₀_pos
  have hc_sub : closedBall (0 : E) c ⊆ D := fun y hy ↦ mem_ball_zero_iff.mpr <|
    ((mem_closedBall_zero_iff.mp hy).trans (min_le_right δc A₀)).trans_lt (half_lt_self hH)
  obtain ⟨ym, _, hym_max⟩ := (isCompact_closedBall (0 : E) c).exists_isMaxOn
    ⟨0, mem_closedBall_self hc_pos.le⟩ (hV₂_cont.mono hc_sub)
  let Vmax : ℝ := max (V₂ ym) 0
  refine isNonautUniformlyAsymptoticallyStable_iff.mpr ⟨hstab, c, hc_pos,
    fun t₀ ht₀ x₀ hx₀D hx₀c ↦ hδc_glob t₀ ht₀ x₀ hx₀D (hx₀c.trans_le (min_le_left _ _)),
    fun η hη ↦ ?_⟩
  obtain ⟨δη, hδη_pos, _, hδη_bnd⟩ := (isNonautUniformlyStable_iff.mp hstab).2.2 η hη
  let α₀ : ℝ := min c (min (η / 2) (δη / 2))
  have hα₀_pos : 0 < α₀ := lt_min hc_pos (lt_min (half_pos hη) (half_pos hδη_pos))
  have hαA₀ : α₀ ≤ A₀ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨r₁, hr₁_pos, ξ, hξ_pos, hW_nz⟩ := hW_def (α₀ / 2) A (half_pos hα₀_pos)
    ((half_lt_self hα₀_pos).trans_le (hαA₀.trans hA₀A.le)) (by dsimp only [A]; linarith)
  let Nhd : ℝ → Set E := fun ρ ↦ ⋃ x₀ ∈ {x ∈ D | Vstar x = 0}, ball x₀ ρ
  obtain ⟨γ, hγ_pos, hγ_bound⟩ := exists_neg_off_nhd (α₀ := α₀) (A₀ := A₀)
    (half_pos hr₁_pos) (half_lt_self hH) hVstar_cont hVstar_nonpos
  let τd : ℝ := 2 * L / ξ; let τe : ℝ := r₁ / (2 * X); let τc : ℝ := τd + τe + 1
  have hτc : 0 < τc := by positivity
  let ΔV : ℝ := γ * τe; have hΔV : 0 < ΔV := by positivity
  let N : ℕ := ⌊Vmax / ΔV⌋₊ + 1; let T : ℝ := (N : ℝ) * τc
  have hN_gt : Vmax < (N : ℝ) * ΔV := (div_lt_iff₀ hΔV).mp
    (by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _)
  have hT_pos : 0 < T := mul_pos (by dsimp only [N]; positivity) hτc
  refine ⟨T, hT_pos, fun t₀ ht₀ x₀ hx₀D x hx hx₀c t ht ↦ ?_⟩
  have hV_mono : ∀ {s₁ s₂ : ℝ}, t₀ ≤ s₁ → s₁ ≤ s₂ → V s₂ (x s₂) ≤ V s₁ (x s₁) :=
    fun {s₁ s₂} hs₁ hs₁₂ ↦ by
      have hx_sub := (hx.localSol (hs₁.trans hs₁₂)).restrict hs₁ hs₁₂ le_rfl
      obtain ⟨hint, hftc⟩ := lyapunov_sub_eq_intervalIntegral isOpen_ball hV hf_pc hf_lip hx_sub
      have hle := intervalIntegral.integral_mono_on hs₁₂ hint intervalIntegrable_const
        fun τ hτ ↦ hV_nonpos τ (hx_sub.nonneg_t₀.trans hτ.1) (x τ) (hx_sub.mem_domain hτ)
      rw [intervalIntegral.integral_zero] at hle; linarith
  have hx_le_A₀ : ∀ τ ≥ t₀, ‖x τ‖ ≤ A₀ := fun τ hτ ↦ (hδc_bnd t₀ ht₀ τ hτ x₀ hx₀D x
    (hx.localSol hτ) (hx₀c.trans_le (min_le_left _ _)) τ (right_mem_Icc.mpr hτ)).le
  suffices hex : ∃ s ∈ Icc t₀ (t₀ + T), ‖x s‖ ≤ α₀ by
    obtain ⟨s, hsI, hxs⟩ := hex; have hst : s ≤ t := hsI.2.trans ht
    have hx_st := (hx.restart hsI.1).localSol hst
    have hxs_lt : ‖x s‖ < δη :=
      hxs.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδη_pos))
    exact hδη_bnd s (ht₀.trans hsI.1) t hst (x s)
      (hx_st.mem_domain (left_mem_Icc.mpr hst)) x hx_st hxs_lt t (right_mem_Icc.mpr hst)
  by_contra hno_entry; push Not at hno_entry
  have hstep : ∀ k < N, V (t₀ + ((k + 1 : ℕ) : ℝ) * τc) (x (t₀ + ((k + 1 : ℕ) : ℝ) * τc)) ≤
      V (t₀ + (k : ℝ) * τc) (x (t₀ + (k : ℝ) * τc)) - ΔV := fun k hk ↦ by
    let ak : ℝ := t₀ + (k : ℝ) * τc; let mk : ℝ := ak + τd + 1
    let bk : ℝ := t₀ + ((k + 1 : ℕ) : ℝ) * τc
    have hak_ge : t₀ ≤ ak := by dsimp only [ak]; linarith [mul_nonneg (Nat.cast_nonneg k) hτc.le]
    have hak_mk : ak ≤ mk := by dsimp only [mk]; linarith [(by positivity : 0 < τd)]
    have hbk_eq : bk = mk + τe := by dsimp only [bk, mk, ak, τc]; push_cast; ring
    have hbk_le_T : bk ≤ t₀ + T := by
      dsimp only [bk, T]; gcongr; exact_mod_cast Nat.succ_le_of_lt hk
    have hex_out : ∃ s ∈ Icc ak mk, x s ∉ Nhd r₁ := by
      by_contra hall_in; push Not at hall_in
      have hx_sub := (hx.localSol (hak_ge.trans hak_mk)).restrict hak_ge hak_mk le_rfl
      have hdwell := dwell_time_le hξ_pos hf_cont hf_lip hW hW_bnd hx_sub fun τ hτ ↦ by
        obtain ⟨x₁, hx₁M, hdist⟩ := mem_iUnion₂.mp (hall_in τ hτ)
        have hτe : 0 < τe := by positivity
        have hτT : τ ∈ Icc t₀ (t₀ + T) :=
          ⟨hak_ge.trans hτ.1, by linarith [hτ.2, hbk_eq, hbk_le_T]⟩
        exact hW_nz τ (hx_sub.nonneg_t₀.trans hτ.1) (x τ)
          ((half_lt_self hα₀_pos).trans (hno_entry τ hτT))
          ((hx_le_A₀ τ hτT.1).trans_lt hA₀A) ⟨x₁, hx₁M, mem_ball.mp hdist⟩
      linarith [show mk - ak = τd + 1 by dsimp only [mk]; ring]
    obtain ⟨s, hsI, hxs_out⟩ := hex_out; let s₁ : ℝ := s + τe
    have hs_ge : t₀ ≤ s := hak_ge.trans hsI.1
    have hss₁ : s ≤ s₁ := by dsimp only [s₁]; linarith [(by positivity : 0 < τe)]
    have hs₁_bk : s₁ ≤ bk := by dsimp only [s₁]; linarith [hsI.2, hbk_eq]
    have hx_win := (hx.localSol (hs_ge.trans hss₁)).restrict hs_ge hss₁ le_rfl
    obtain ⟨hint, hftc⟩ := lyapunov_sub_eq_intervalIntegral isOpen_ball hV hf_pc hf_lip hx_win
    have hwin_drop : ∫ τ in s..s₁, lyapunovDeriv V f τ (x τ) ≤ ∫ τ in s..s₁, (-γ) := by
      refine intervalIntegral.integral_mono_on hss₁ hint intervalIntegrable_const fun τ hτ ↦ ?_
      have hτT : τ ∈ Icc t₀ (t₀ + T) := ⟨hs_ge.trans hτ.1, (hτ.2.trans hs₁_bk).trans hbk_le_T⟩
      have hdist_le : ‖x τ - x s‖ ≤ r₁ / 2 := by
        rw [sub_eq_iff_eq_add'.mpr (hx_win.eq_add_integral hτ)]
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const (C := X) fun σ hσ ↦ by
          rw [uIoc_of_le hτ.1] at hσ
          exact hf_bnd σ (hx_win.nonneg_t₀.trans hσ.1.le) (x σ)
            (hx_win.mem_domain ⟨hσ.1.le, hσ.2.trans hτ.2⟩)
        rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)] at hni
        have hτs : τ - s ≤ τe := by dsimp only [s₁] at hτ; linarith [hτ.2]
        exact hni.trans ((mul_le_mul_of_nonneg_left hτs hX.le).trans_eq
          (by dsimp only [τe]; field_simp [hX.ne']))
      have hnot_half : x τ ∉ Nhd (r₁ / 2) := fun hmem ↦ by
        obtain ⟨z, hzM, hdz⟩ := mem_iUnion₂.mp hmem
        refine hxs_out (mem_iUnion₂.mpr ⟨z, hzM, mem_ball.mpr ?_⟩)
        have htri := dist_triangle (x s) (x τ) z
        rw [dist_comm (x s) (x τ), dist_eq_norm (x τ) (x s)] at htri; linarith [mem_ball.mp hdz]
      exact (hV_deriv τ (hx_win.nonneg_t₀.trans hτ.1) (x τ) (hx_win.mem_domain hτ)).trans
        (hγ_bound (x τ) (hno_entry τ hτT).le (hx_le_A₀ τ hτT.1) hnot_half)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show s₁ - s = τe by dsimp only [s₁]; ring] at hwin_drop
    dsimp only [ΔV]; linarith [hV_mono hak_ge hsI.1, hV_mono (hs_ge.trans hss₁) hs₁_bk]
  have hind : ∀ k ≤ N, V (t₀ + (k : ℝ) * τc) (x (t₀ + (k : ℝ) * τc)) ≤
      V t₀ (x t₀) - (k : ℝ) * ΔV := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstep k (Nat.lt_of_succ_le hk)
      push_cast at h2 ⊢; linarith
  have hVN := hind N le_rfl; have hT_ge : t₀ ≤ t₀ + T := le_add_of_nonneg_right hT_pos.le
  change V (t₀ + T) (x (t₀ + T)) ≤ V t₀ (x t₀) - (N : ℝ) * ΔV at hVN
  rw [(hx.localSol hT_ge).init_eq] at hVN
  have hxT_mem : x (t₀ + T) ∈ D := (hx.localSol hT_ge).mem_domain (right_mem_Icc.mpr hT_ge)
  have hV0_le : V t₀ x₀ ≤ Vmax := (hV_hi t₀ ht₀ x₀ hx₀D).trans <|
    (hym_max (mem_closedBall_zero_iff.mpr hx₀c.le)).trans (le_max_left _ _)
  linarith [hV₁_pd.nonneg hxT_mem, hV_lo (t₀ + T) (by linarith) (x (t₀ + T)) hxT_mem]

end MatrosovTheorem

/-! ### 3. Planar Damped-Oscillator Positive Witness -/

section PlanarWitnesses

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0

private noncomputable abbrev proj1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1

private noncomputable def e2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma e2_apply_zero (a b : ℝ) : e2 a b 0 = a := rfl

private lemma e2_apply_one (a b : ℝ) : e2 a b 1 = b := rfl

private lemma e2_decomp (a b : ℝ) : e2 a b = a • e2 1 0 + b • e2 0 1 := by
  ext i; fin_cases i <;> simp [e2]

private lemma norm_sq_e2_eq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_rot_e2 (x : E2) : ‖e2 (-x 1) (x 0)‖ = ‖x‖ := by
  have : ‖e2 (-x 1) (x 0)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_e2_eq, norm_sq_e2_eq, e2_apply_zero, e2_apply_one]; ring
  nlinarith [norm_nonneg (e2 (-x 1) (x 0)), norm_nonneg x]

private lemma norm_e2_cos_sin {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖e2 (r * Real.cos θ) (r * Real.sin θ)‖ = r := by
  have : ‖e2 (r * Real.cos θ) (r * Real.sin θ)‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_e2_eq, e2_apply_zero, e2_apply_one, show (r * Real.cos θ) ^ 2 +
      (r * Real.sin θ) ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (e2 (r * Real.cos θ) (r * Real.sin θ))]

private lemma abs_coord_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_e2_eq]; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hsq

private lemma contDiff_e2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun u ↦ e2 (f u) (g u)) := by
  rw [show (fun u ↦ e2 (f u) (g u)) = fun u ↦ f u • e2 1 0 + g u • e2 0 1 from
    funext fun u ↦ e2_decomp (f u) (g u)]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma continuousOn_e2 {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ e2 (f t) (g t)) s :=
  ((hf.smul continuousOn_const).add (hg.smul continuousOn_const)).congr fun _ _ ↦ e2_decomp _ _

private lemma hasDerivAt_e2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ e2 (f s) (g s)) (e2 f' g') t := by
  rw [show (fun s ↦ e2 (f s) (g s)) = fun s ↦ f s • e2 1 0 + g s • e2 0 1 from
    funext fun s ↦ e2_decomp (f s) (g s), e2_decomp f' g']
  exact (hf.smul_const (e2 1 0)).add (hg.smul_const (e2 0 1))

private noncomputable def hNSq (x : E2) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

private noncomputable def cProd (x : E2) : ℝ := x 0 * x 1

private lemma isPosDef_hNSq (D : Set E2) : IsPositiveDefiniteOn hNSq D :=
  isPositiveDefiniteOn_iff.mpr ⟨by simp [hNSq],
    fun x _ hne ↦ by dsimp only [hNSq]; positivity [norm_pos_iff.mpr hne]⟩

private lemma contDiff_hNSq : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E2 ↦ hNSq p.2) := by
  rw [show (fun p : ℝ × E2 ↦ hNSq p.2) = fun p ↦ (1 / 2 : ℝ) * (proj0 p.2 ^ 2 + proj1 p.2 ^ 2)
    by ext p; simp [hNSq, norm_sq_e2_eq]]; fun_prop

private lemma contDiff_cProd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E2 ↦ cProd p.2) := by
  rw [show (fun p : ℝ × E2 ↦ cProd p.2) = fun p ↦ proj0 p.2 * proj1 p.2 from rfl]; fun_prop

private lemma lyap_hNSq (f : ℝ → E2 → E2) (t : ℝ) (x : E2) :
    lyapunovDeriv (fun _ y ↦ hNSq y) f t x = x 0 * (f t x) 0 + x 1 * (f t x) 1 := by
  rw [lyapunovDeriv_const_time]
  have hfn : hNSq = fun y ↦ (1 / 2 : ℝ) * (proj0 y * proj0 y + proj1 y * proj1 y) := by
    ext y; simp only [hNSq, norm_sq_e2_eq, proj0, proj1]; ring_nf; rfl
  have hd : HasFDerivAt hNSq ((1 / 2 : ℝ) • ((proj0 x • proj0 + proj0 x • proj0) +
      (proj1 x • proj1 + proj1 x • proj1))) x :=
    hfn ▸ ((proj0.hasFDerivAt.mul proj0.hasFDerivAt).add
      (proj1.hasFDerivAt.mul proj1.hasFDerivAt)).const_smul (1 / 2 : ℝ)
  rw [hd.fderiv]; simp only [smul_apply, add_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * ((x 0 * (f t x) 0 + x 0 * (f t x) 0) +
    (x 1 * (f t x) 1 + x 1 * (f t x) 1)) = x 0 * (f t x) 0 + x 1 * (f t x) 1; ring

private lemma lyap_cProd (f : ℝ → E2 → E2) (t : ℝ) (x : E2) :
    lyapunovDeriv (fun _ y ↦ cProd y) f t x = x 1 * (f t x) 0 + x 0 * (f t x) 1 := by
  have hd : HasFDerivAt cProd (proj0 x • proj1 + proj1 x • proj0) x :=
    proj0.hasFDerivAt.mul proj1.hasFDerivAt
  rw [lyapunovDeriv_const_time]
  change (fderiv ℝ cProd x) (f t x) = x 1 * (f t x) 0 + x 0 * (f t x) 1
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change x 0 * (f t x) 1 + x 1 * (f t x) 0 = x 1 * (f t x) 0 + x 0 * (f t x) 1; ring

private lemma abs_cProd_le (x : E2) : |cProd x| ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [cProd, norm_sq_e2_eq, abs_mul]
  nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]

/-- Planar linear damped-oscillator vector field `x' = (x 1, -x 0 - x 1)` on `ℝ²`. -/
noncomputable def planarDampedOscillator (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 1, -x 0 - x 1]

theorem planarDampedOscillator_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDampedOscillator t x = WithLp.toLp 2 ![x 1, -x 0 - x 1] := by rfl

@[simp, grind =] theorem planarDampedOscillator_apply_zero (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarDampedOscillator t x 0 = x 1 := by rfl

@[simp, grind =] theorem planarDampedOscillator_apply_one (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarDampedOscillator t x 1 = -x 0 - x 1 := by rfl

/-- The zero-dissipation locus `{x ∈ ball 0 1 | -(x 1) ^ 2 = 0}` contains nonzero states. -/
theorem exists_ne_zero_mem_planarDampedOscillator_zeroLocus :
    ∃ x ∈ {x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 | -(x 1) ^ 2 = 0}, x ≠ 0 := by
  refine ⟨e2 (1 / 2) 0, ⟨mem_ball_zero_iff.mpr ?_, by simp [e2]⟩, fun h0 ↦ ?_⟩
  · have : ‖e2 (1 / 2) 0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by simp [norm_sq_e2_eq, e2]
    nlinarith [norm_nonneg (e2 (1 / 2) 0)]
  · have h := congr_arg (fun y : E2 ↦ y 0) h0; norm_num [e2] at h

/-- Definite nonvanishing for `W(t, x) = x 0 * x 1` along `ODE.planarDampedOscillator`. -/
theorem isDefinitelyNonzeroOn_planarDampedOscillator :
    IsDefinitelyNonzeroOn
      (lyapunovDeriv (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0 * x 1) planarDampedOscillator)
      {x ∈ ball 0 1 | -(x 1) ^ 2 = 0} 1 := by
  intro α A hα hαA _; have hA_pos : 0 < A := hα.trans hαA
  let r₁ : ℝ := min (α / 4) (α ^ 2 / (4 * A))
  refine ⟨r₁, lt_min (by positivity) (by positivity), α ^ 2 / 2, by positivity,
    fun t _ x hxα hxA ⟨x₀, hx₀M, hdist⟩ ↦ ?_⟩
  have hx₀1 : x₀ 1 = 0 := by nlinarith [hx₀M.2]
  have hx1_lt : |x 1| < r₁ := (show |x 1| ≤ ‖x - x₀‖ by
    simpa [hx₀1] using abs_coord_le_norm (x - x₀) 1).trans_lt (by rwa [← dist_eq_norm])
  have hx1_sq : x 1 ^ 2 < α ^ 2 / 16 := by
    nlinarith [hx1_lt.trans_le (min_le_left _ _), sq_abs (x 1), abs_nonneg (x 1)]
  have hnorm_sq : α ^ 2 < x 0 ^ 2 + x 1 ^ 2 := by rw [← norm_sq_e2_eq]; nlinarith [norm_nonneg x]
  have hprod_le : |x 0 * x 1| ≤ α ^ 2 / 4 := by
    rw [abs_mul]
    exact (mul_le_mul ((abs_coord_le_norm x 0).trans hxA.le) hx1_lt.le (abs_nonneg _)
      hA_pos.le).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hA_pos.le).trans_eq
        (by field_simp [hA_pos.ne']))
  change _ < |lyapunovDeriv (fun _ y ↦ cProd y) planarDampedOscillator t x|
  rw [lyap_cProd, planarDampedOscillator_apply_zero, planarDampedOscillator_apply_one]
  exact (show α ^ 2 / 2 < -(x 1 * x 1 + x 0 * (-x 0 - x 1)) by
    nlinarith [(abs_le.mp hprod_le).1, (abs_le.mp hprod_le).2]).trans_le (neg_le_abs _)

/-- **Positive Matrosov witness**: `ODE.planarDampedOscillator` is UAS on `ball 0 1`. -/
theorem isNonautUniformlyAsymptoticallyStable_planarDampedOscillator :
    IsNonautUniformlyAsymptoticallyStable planarDampedOscillator (ball 0 1) := by
  let D : Set E2 := ball 0 1
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry planarDampedOscillator) :=
    contDiff_e2 (proj1.contDiff.comp (contDiff_snd (E := ℝ) (F := E2)))
      ((proj0.contDiff.comp contDiff_snd).neg.sub (proj1.contDiff.comp contDiff_snd))
  have hf_bnd : ∀ t ≥ 0, ∀ x ∈ D, ‖planarDampedOscillator t x‖ ≤ 2 := fun t _ x hx ↦ by
    have : ‖planarDampedOscillator t x‖ ^ 2 ≤ 4 := by
      rw [norm_sq_e2_eq, planarDampedOscillator_apply_zero, planarDampedOscillator_apply_one]
      nlinarith [norm_sq_e2_eq x, mem_ball_zero_iff.mp hx, sq_nonneg (x 0 - x 1), norm_nonneg x]
    nlinarith [norm_nonneg (planarDampedOscillator t x)]
  have hVc : ContinuousOn hNSq D := (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  refine isNonautUniformlyAsymptoticallyStable_matrosov
    (V := fun _ y ↦ hNSq y) (W := fun _ y ↦ cProd y) (Vstar := fun x ↦ -(x 1) ^ 2)
    zero_lt_one zero_lt_two zero_lt_one
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [planarDampedOscillator_def])
    hf_sm.continuous.continuousOn
    (IsLocallyLipschitzInState.of_contDiffOn isOpen_ball ((hf_sm.of_le (by norm_num)).contDiffOn))
    hf_bnd ((contDiff_hNSq.of_le (by norm_num)).contDiffOn)
    ((contDiff_cProd.of_le (by norm_num)).contDiffOn) hVc (isPosDef_hNSq D) hVc (isPosDef_hNSq D)
    (continuous_neg.comp (proj1.continuous.pow 2)).continuousOn
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)
    (fun t _ x _ ↦ by rw [lyap_hNSq, planarDampedOscillator_apply_zero,
      planarDampedOscillator_apply_one]; ring_nf; exact le_rfl)
    (fun x _ ↦ neg_nonpos.mpr (sq_nonneg (x 1)))
    (fun _ _ x hx ↦ (abs_cProd_le x).trans <| by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x])
    isDefinitelyNonzeroOn_planarDampedOscillator

/-! ### 4. Hypothesis-Sharpness Counterexamples on `ℝ²` -/

/-- Planar rotational-plus-cubic-damping vector field modulated by `rate : ℝ → ℝ`. -/
noncomputable def planarCubicRotField (rate : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-rate t * x 1 - x 0 * x 1 ^ 2, rate t * x 0 - x 1 ^ 3]

theorem planarCubicRotField_def (rate : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCubicRotField rate t x =
      WithLp.toLp 2 ![-rate t * x 1 - x 0 * x 1 ^ 2, rate t * x 0 - x 1 ^ 3] := by rfl

@[simp, grind =] theorem planarCubicRotField_apply_zero (rate : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarCubicRotField rate t x 0 = -rate t * x 1 - x 0 * x 1 ^ 2 := by rfl

@[simp, grind =] theorem planarCubicRotField_apply_one (rate : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarCubicRotField rate t x 1 = rate t * x 0 - x 1 ^ 3 := by rfl

private noncomputable abbrev cRot := planarCubicRotField

private lemma lyap_hNSq_le_pow4 (rate : ℝ → ℝ) (t : ℝ) (x : E2) :
    lyapunovDeriv (fun _ y ↦ hNSq y) (cRot rate) t x ≤ -(x 1) ^ 4 := by
  rw [lyap_hNSq, planarCubicRotField_apply_zero, planarCubicRotField_apply_one]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- When `1 ≤ |rate t|` for `t ≥ 0`, `W(t, x) = x 0 * x 1` has definitely nonzero derivative along
`ODE.planarCubicRotField rate` on `{x ∈ ball 0 2 | -(x 1) ^ 4 = 0}`. -/
theorem isDefinitelyNonzeroOn_planarCubicRotField {rate : ℝ → ℝ} (hrate : ∀ t ≥ 0, 1 ≤ |rate t|) :
    IsDefinitelyNonzeroOn (lyapunovDeriv (fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0 * x 1)
      (planarCubicRotField rate)) {x ∈ ball 0 2 | -(x 1) ^ 4 = 0} 2 := by
  intro α A hα hαA hA2; have hA_pos : 0 < A := hα.trans hαA
  let r₁ : ℝ := min (α / 2) (α ^ 2 / (8 * A))
  refine ⟨r₁, lt_min (by positivity) (by positivity), α ^ 2 / 4, by positivity,
    fun t ht x hxα hxA ⟨x₀, hx₀M, hdist⟩ ↦ ?_⟩
  have hx₀1 : x₀ 1 = 0 := by
    by_contra hne; have : 0 < (x₀ 1 ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_ne_zero hne)
    linarith [hx₀M.2, show x₀ 1 ^ 4 = (x₀ 1 ^ 2) ^ 2 by ring]
  have hx1_lt : |x 1| < r₁ := (show |x 1| ≤ ‖x - x₀‖ by
    simpa [hx₀1] using abs_coord_le_norm (x - x₀) 1).trans_lt (by rwa [← dist_eq_norm])
  have hx1_sq : x 1 ^ 2 < α ^ 2 / 4 := by
    nlinarith [hx1_lt.trans_le (min_le_left _ _), sq_abs (x 1), abs_nonneg (x 1)]
  have hdiff_pos : α ^ 2 / 2 < x 0 ^ 2 - x 1 ^ 2 := by nlinarith [norm_sq_e2_eq x, norm_nonneg x]
  have hmain : α ^ 2 / 2 < |rate t * (x 0 ^ 2 - x 1 ^ 2)| := by
    rw [abs_mul, abs_of_pos (a := x 0 ^ 2 - x 1 ^ 2) (by linarith [sq_pos_of_pos hα])]
    nlinarith [hrate t ht, sq_pos_of_pos hα]
  have hrem : |2 * x 0 * x 1 ^ 3| ≤ α ^ 2 / 4 := by
    have h2 : x 1 ^ 2 ≤ 1 := by nlinarith [hα, hαA, hA2]
    have h01 : |x 0| * x 1 ^ 2 ≤ A := by
      nlinarith [(abs_coord_le_norm x 0).trans hxA.le, sq_nonneg (x 1), abs_nonneg (x 0)]
    calc |2 * x 0 * x 1 ^ 3| = 2 * (|x 0| * x 1 ^ 2) * |x 1| := by
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow,
            show |x 1| ^ 3 = |x 1| ^ 2 * |x 1| by ring, sq_abs]; ring
      _ ≤ 2 * A * (α ^ 2 / (8 * A)) := by
          nlinarith [abs_nonneg (x 1), hx1_lt.trans_le (min_le_right _ _)]
      _ = α ^ 2 / 4 := by field_simp [hA_pos.ne']; ring
  change _ < |lyapunovDeriv (fun _ y ↦ cProd y) (cRot rate) t x|
  rw [lyap_cProd, planarCubicRotField_apply_zero, planarCubicRotField_apply_one,
    show x 1 * (-rate t * x 1 - x 0 * x 1 ^ 2) + x 0 * (rate t * x 0 - x 1 ^ 3) =
      rate t * (x 0 ^ 2 - x 1 ^ 2) - 2 * x 0 * x 1 ^ 3 by ring]
  linarith [abs_sub_abs_le_abs_sub (rate t * (x 0 ^ 2 - x 1 ^ 2)) (2 * x 0 * x 1 ^ 3)]

private lemma ftc_off_finset_e2 {g g' : ℝ → E2} (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hg' : IntervalIntegrable g' volume a b)
    (hd : ∀ t ∈ Ioo a b \ S, HasDerivAt g (g' t) t) : ∫ t in a..b, g' t = g b - g a := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg
      (fun t ht ↦ hd t ⟨ht, by simp⟩) hg'
  | @insert s S _ ih =>
    by_cases hs : s ∈ Ioo a b
    · have hm : s ∈ uIcc a b := mem_uIcc.mpr (Or.inl ⟨hs.1.le, hs.2.le⟩)
      have hq1 := hg'.mono_set (uIcc_subset_uIcc_left hm)
      have hq2 := hg'.mono_set (uIcc_subset_uIcc_right hm)
      rw [← intervalIntegral.integral_add_adjacent_intervals hq1 hq2,
        ih hs.1.le (hg.mono (Icc_subset_Icc_right hs.2.le)) hq1
          (fun t ht ↦ hd t ⟨⟨ht.1.1, ht.1.2.trans hs.2⟩, by simp [ht.1.2.ne, ht.2]⟩),
        ih hs.2.le (hg.mono (Icc_subset_Icc_left hs.1.le)) hq2
          (fun t ht ↦ hd t ⟨⟨hs.1.trans ht.1.1, ht.1.2⟩, by simp [ht.1.1.ne', ht.2]⟩)]; abel
    · exact ih hab hg hg' fun t ht ↦
        hd t ⟨ht.1, by simp [show t ≠ s from fun h ↦ hs (h ▸ ht.1), ht.2]⟩

private lemma cubicRot_decomp (rate : ℝ → ℝ) (t : ℝ) (x : E2) :
    cRot rate t x = rate t • e2 (-x 1) (x 0) + e2 (-x 0 * x 1 ^ 2) (-x 1 ^ 3) := by
  ext i; fin_cases i <;> simp [planarCubicRotField_def, e2] <;> ring

private lemma norm_cubicRot_le {rate : ℝ → ℝ} {t B : ℝ} {x : E2}
    (hB : |rate t| ≤ B) (hx : x ∈ ball (0 : E2) 2) : ‖cRot rate t x‖ ≤ 2 * max B 0 + 8 := by
  have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
  have hx_sq : ‖x‖ ^ 2 ≤ 4 := by nlinarith [hx2, norm_nonneg x]
  have hx1_2 : x 1 ^ 2 ≤ 4 := by
    nlinarith [(abs_coord_le_norm x 1).trans hx2.le, sq_abs (x 1), abs_nonneg (x 1)]
  have hn2 : ‖e2 (-x 0 * x 1 ^ 2) (-x 1 ^ 3)‖ ≤ 8 := by
    have : ‖e2 (-x 0 * x 1 ^ 2) (-x 1 ^ 3)‖ ^ 2 ≤ 64 := by
      rw [norm_sq_e2_eq, e2_apply_zero, e2_apply_one,
        show (-x 0 * x 1 ^ 2) ^ 2 + (-x 1 ^ 3) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * (x 1 ^ 2) ^ 2 by ring,
        ← norm_sq_e2_eq]; nlinarith [hx_sq, sq_nonneg (x 1), sq_nonneg ‖x‖]
    nlinarith [norm_nonneg (e2 (-x 0 * x 1 ^ 2) (-x 1 ^ 3))]
  rw [cubicRot_decomp]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, norm_rot_e2]
  nlinarith [hB.trans (le_max_left B 0), norm_nonneg x, le_max_right B 0]

private lemma int_sin_sq_le_half {Θ g g' : ℝ → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hΘ : Continuous Θ) (hg_cont : ContinuousOn g (Icc t₀ t)) (hg2 : 2 ≤ g t₀)
    (hg_ge : ∀ τ ∈ Icc t₀ t, 2 ≤ g τ) (hg_d : ∀ τ ∈ Ioo t₀ t, HasDerivAt g (g' τ) τ)
    (hg'_int : IntervalIntegrable (fun τ ↦ g' τ / g τ ^ 2) volume t₀ t)
    (hle : ∀ τ ∈ Icc t₀ t, Real.sin (Θ τ) ^ 2 ≤ g' τ / g τ ^ 2) :
    ∫ τ in t₀..t, Real.sin (Θ τ) ^ 2 ≤ 1 / 2 := by
  have hint1 : IntervalIntegrable (fun τ ↦ Real.sin (Θ τ) ^ 2) volume t₀ t :=
    ((Real.continuous_sin.comp hΘ).pow 2).intervalIntegrable (μ := volume) t₀ t
  have hftc : ∫ τ in t₀..t, g' τ / g τ ^ 2 = -(g t)⁻¹ - -(g t₀)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((hg_cont.inv₀ fun τ hτ ↦ by linarith [hg_ge τ hτ]).neg)
      (fun τ hτ ↦ by
        have hne : g τ ≠ 0 := by linarith [hg_ge τ ⟨hτ.1.le, hτ.2.le⟩]
        exact (((hg_d τ hτ).inv hne).neg).congr_deriv (by field_simp [hne])) hg'_int
  have hgt0_inv : (g t₀)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using (inv_le_inv₀ (by linarith) zero_lt_two).mpr hg2
  have hmono : ∫ τ in t₀..t, Real.sin (Θ τ) ^ 2 ≤ ∫ τ in t₀..t, g' τ / g τ ^ 2 :=
    intervalIntegral.integral_mono_on ht hint1 hg'_int hle
  linarith [hmono, hftc, hgt0_inv,
    show 0 ≤ (g t)⁻¹ from inv_nonneg.mpr (by linarith [hg_ge t (right_mem_Icc.mpr ht)])]

private lemma not_uas_of_phase {Θ rate : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hΘ : Continuous Θ)
    (hpiece : ∀ b ≥ t₀, ∃ S : Finset ℝ, ContinuousOn rate (Icc t₀ b \ S) ∧
      (∃ B : ℝ, ∀ t ∈ Icc t₀ b, |rate t| ≤ B) ∧ ∀ t ∈ Ioo t₀ b \ S, HasDerivAt Θ (rate t) t)
    (hint_le : ∀ t ≥ t₀, ∫ τ in t₀..t, Real.sin (Θ τ) ^ 2 ≤ 1 / 2) :
    ¬ IsNonautUniformlyAsymptoticallyStable (cRot rate) (ball 0 2) := by
  intro huas; obtain ⟨_, c, hc_pos, _, hattr⟩ := isNonautUniformlyAsymptoticallyStable_iff.mp huas
  let r₀ : ℝ := min (c / 2) 1; have hr₀_pos : 0 < r₀ := lt_min (half_pos hc_pos) zero_lt_one
  have hs_cont : Continuous fun τ ↦ Real.sin (Θ τ) ^ 2 := (Real.continuous_sin.comp hΘ).pow 2
  let I : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, Real.sin (Θ τ) ^ 2
  have hI_deriv : ∀ t, HasDerivAt I (Real.sin (Θ t) ^ 2) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hs_cont.intervalIntegrable t₀ t)
      (hs_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hs_cont.continuousAt
  let q : ℝ → ℝ := fun t ↦ 1 + 2 * r₀ ^ 2 * I t
  have hq_ge1 : ∀ {t : ℝ}, t₀ ≤ t → 1 ≤ q t := fun {t} ht ↦ by
    have : 0 ≤ I t := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    dsimp only [q]; nlinarith [sq_nonneg r₀]
  let rad : ℝ → ℝ := fun t ↦ r₀ * (Real.sqrt (q t))⁻¹
  let x : ℝ → E2 := fun t ↦ e2 (rad t * Real.cos (Θ t)) (rad t * Real.sin (Θ t))
  have hx_norm : ∀ {t : ℝ}, t₀ ≤ t → ‖x t‖ = rad t := fun {t} _ ↦
    norm_e2_cos_sin (mul_nonneg hr₀_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Θ t)
  have hxB : ∀ {t : ℝ}, t₀ ≤ t → x t ∈ ball (0 : E2) 2 := fun {t} ht ↦ by
    rw [mem_ball_zero_iff, hx_norm ht]; dsimp only [rad]
    have hsq1 : 1 ≤ Real.sqrt (q t) := by simpa using Real.sqrt_le_sqrt (hq_ge1 ht)
    linarith [min_le_right (c / 2) 1,
      mul_le_of_le_one_right hr₀_pos.le (inv_le_one_of_one_le₀ hsq1)]
  have hglob : IsNonautGlobalSol (cRot rate) (ball 0 2) t₀ (x t₀) x := by
    refine isNonautGlobalSol_iff.mpr ⟨ht₀, fun t₁ ht₁ ↦ ?_⟩
    obtain ⟨S, hrc, ⟨B, hB⟩, hΘ_deriv⟩ := hpiece t₁ ht₁
    have hq_cont : Continuous q := continuous_const.add
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ (hI_deriv t).continuousAt))
    have hrad_cont : ContinuousOn rad (Icc t₀ t₁) :=
      continuousOn_const.mul ((Real.continuous_sqrt.comp hq_cont).continuousOn.inv₀
        fun t ht ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (hq_ge1 ht.1))).ne')
    have hx_cont : ContinuousOn x (Icc t₀ t₁) := continuousOn_e2
      (hrad_cont.mul (Real.continuous_cos.comp hΘ).continuousOn)
      (hrad_cont.mul (Real.continuous_sin.comp hΘ).continuousOn)
    have hfx_int : IntegrableOn (fun τ ↦ cRot rate τ (x τ)) (Icc t₀ t₁) := by
      have hx0c := (proj0.continuous.comp_continuousOn hx_cont).mono (sdiff_subset (t := ↑S))
      have hx1c := (proj1.continuous.comp_continuousOn hx_cont).mono (sdiff_subset (t := ↑S))
      have hm := (continuousOn_e2 ((hrc.neg.mul hx1c).sub (hx0c.mul (hx1c.pow 2)))
        ((hrc.mul hx0c).sub (hx1c.pow 3))).aestronglyMeasurable (μ := volume)
        (measurableSet_Icc.diff S.measurableSet)
      rw [Measure.restrict_congr_set
        (sdiff_null_ae_eq_self (S.finite_toSet.measure_zero volume))] at hm
      refine (integrableOn_const (C := 2 * max B 0 + 8) (hs := by simp)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact norm_cubicRot_le (hB τ hτ) (hxB hτ.1)
    have hx_deriv : ∀ τ ∈ Ioo t₀ t₁ \ S, HasDerivAt x (cRot rate τ (x τ)) τ := fun τ hτ ↦ by
      have hq_pos : 0 < q τ := lt_of_lt_of_le zero_lt_one (hq_ge1 hτ.1.1.le)
      have hq_d : HasDerivAt q (2 * r₀ ^ 2 * Real.sin (Θ τ) ^ 2) τ :=
        ((hI_deriv τ).const_mul (2 * r₀ ^ 2)).const_add 1
      have hne : Real.sqrt (q τ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      have hrad_d : HasDerivAt rad (-rad τ * (rad τ * Real.sin (Θ τ)) ^ 2) τ :=
        (((hq_d.sqrt hq_pos.ne').inv hne).const_mul r₀).congr_deriv
          (by dsimp only [rad]; field_simp [hne])
      exact hasDerivAt_e2
        ((hrad_d.mul ((Real.hasDerivAt_cos (Θ τ)).comp τ (hΘ_deriv τ hτ))).congr_deriv
          (by dsimp only [comp_def, planarCubicRotField_apply_zero, x,
            e2_apply_zero, e2_apply_one]; ring))
        ((hrad_d.mul ((Real.hasDerivAt_sin (Θ τ)).comp τ (hΘ_deriv τ hτ))).congr_deriv
          (by dsimp only [comp_def, planarCubicRotField_apply_one, x,
            e2_apply_zero, e2_apply_one]; ring))
    refine isNonautLocalSol_iff.mpr ⟨ht₀, ht₁, hx_cont, rfl, fun t ht ↦ hxB ht.1, fun t ht ↦ ?_⟩
    have hint_t : IntervalIntegrable (fun τ ↦ cRot rate τ (x τ)) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfx_int.mono_set (Icc_subset_Icc_right ht.2))
    exact ⟨hint_t, by rw [ftc_off_finset_e2 S ht.1 (hx_cont.mono (Icc_subset_Icc_right ht.2))
      hint_t (fun τ hτ ↦ hx_deriv τ ⟨⟨hτ.1.1, hτ.1.2.trans_le ht.2⟩, hτ.2⟩), add_sub_cancel]⟩
  obtain ⟨T, hT_pos, hT_bnd⟩ := hattr (r₀ / 2) (half_pos hr₀_pos)
  have htT : t₀ ≤ t₀ + T := le_add_of_nonneg_right hT_pos.le
  have hx0_lt : ‖x t₀‖ < c := by
    rw [hx_norm le_rfl]; simp only [rad, q, I, intervalIntegral.integral_same, mul_zero, add_zero,
      Real.sqrt_one, inv_one, mul_one]; exact (min_le_left _ _).trans_lt (half_lt_self hc_pos)
  have hlt := hT_bnd t₀ ht₀ (x t₀) (hxB le_rfl) x hglob hx0_lt (t₀ + T) le_rfl
  have hqT : Real.sqrt (q (t₀ + T)) < 2 := (Real.sqrt_lt' zero_lt_two).mpr
    (by dsimp only [q]; nlinarith [hint_le (t₀ + T) htT, min_le_right (c / 2) 1, hr₀_pos])
  rw [hx_norm htT] at hlt; dsimp only [rad] at hlt; rw [← div_eq_mul_inv] at hlt
  have hgt : r₀ / 2 < r₀ / Real.sqrt (q (t₀ + T)) :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (hq_ge1 htT)))).mpr
      (by nlinarith [hqT, hr₀_pos])
  linarith

private lemma contDiff_cubicDamp : ContDiff ℝ (⊤ : ℕ∞)
    (Function.uncurry fun (_ : ℝ) (x : E2) ↦ e2 (-x 0 * x 1 ^ 2) (-x 1 ^ 3)) :=
  contDiff_e2 ((proj0.contDiff.comp (contDiff_snd (E := ℝ) (F := E2))).neg.mul
    ((proj1.contDiff.comp contDiff_snd).pow 2)) (((proj1.contDiff.comp contDiff_snd).pow 3).neg)

private lemma locLip_cubicRot {rate : ℝ → ℝ}
    (hbnd : ∀ b ≥ 0, ∃ B : ℝ, ∀ t ∈ Icc 0 b, |rate t| ≤ B) :
    IsLocallyLipschitzInState (cRot rate) (ball 0 2) := by
  have hrot : IsLocallyLipschitzInState (fun t (x : E2) ↦ rate t • e2 (-x 1) (x 0))
      (ball 0 2) := by
    refine isLocallyLipschitzInState_iff.mpr fun b hb _ _ ↦ ?_; obtain ⟨B, hB⟩ := hbnd b hb
    refine ⟨1, zero_lt_one, ⟨max B 0, le_max_right B 0⟩,
      fun t ht ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun y _ z _ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      show e2 (-y 1) (y 0) - e2 (-z 1) (z 0) = e2 (-(y - z) 1) ((y - z) 0) by
        ext i; fin_cases i <;> simp [e2]; ring, norm_rot_e2]
    exact mul_le_mul_of_nonneg_right ((hB t ht).trans (le_max_left B 0)) (norm_nonneg _)
  rw [show cRot rate = fun t x ↦ rate t • e2 (-x 1) (x 0) + e2 (-x 0 * x 1 ^ 2) (-x 1 ^ 3) from
    funext fun t ↦ funext (cubicRot_decomp rate t)]
  exact hrot.add (IsLocallyLipschitzInState.of_contDiffOn (D := ball (0 : E2) 2) isOpen_ball
    ((contDiff_cubicDamp.of_le (by norm_num)).contDiffOn))

private lemma cubicRot_core {f : ℝ → E2 → E2} {rate : ℝ → ℝ}
    (hf : f = cRot rate) (hrate : ∀ t ≥ 0, 1 ≤ |rate t|)
    (hnuas : ¬ IsNonautUniformlyAsymptoticallyStable f (ball 0 2)) :
    let D : Set E2 := ball 0 2
    0 < (2 : ℝ) ∧ (∀ t ≥ 0, f t 0 = 0) ∧
    ContDiffOn ℝ 1 (Function.uncurry fun (_ : ℝ) x ↦ hNSq x) (Ici 0 ×ˢ D) ∧
    ContDiffOn ℝ 1 (Function.uncurry fun (_ : ℝ) x ↦ cProd x) (Ici 0 ×ˢ D) ∧
    ContinuousOn hNSq D ∧ IsPositiveDefiniteOn hNSq D ∧ ContinuousOn (fun x : E2 ↦ -(x 1) ^ 4) D ∧
    (∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv (fun _ x ↦ hNSq x) f t x ≤ -(x 1) ^ 4) ∧
    (∀ x ∈ D, -(x 1) ^ 4 ≤ (0 : ℝ)) ∧ (∀ t : ℝ, t ≥ 0 → ∀ x ∈ D, |cProd x| ≤ 2) ∧
    IsDefinitelyNonzeroOn (lyapunovDeriv (fun _ x ↦ cProd x) f) {x ∈ D | -(x 1) ^ 4 = 0} 2 ∧
    ¬ IsNonautUniformlyAsymptoticallyStable f D := by
  subst hf
  exact ⟨zero_lt_two, fun _ _ ↦ by ext i; fin_cases i <;> simp [planarCubicRotField_def],
    (contDiff_hNSq.of_le (by norm_num)).contDiffOn,
    (contDiff_cProd.of_le (by norm_num)).contDiffOn,
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn, isPosDef_hNSq _,
    (continuous_neg.comp (proj1.continuous.pow 4)).continuousOn,
    fun t _ x _ ↦ lyap_hNSq_le_pow4 rate t x, fun x _ ↦ neg_nonpos.mpr (by positivity),
    fun _ _ x hx ↦ (abs_cProd_le x).trans (by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]),
    isDefinitelyNonzeroOn_planarCubicRotField hrate, hnuas⟩

private noncomputable def parW (u : ℝ) : ℝ := if Int.floor u % 2 = 0 then 1 else -1

private noncomputable def triW (u : ℝ) : ℝ :=
  if Int.floor u % 2 = 0 then u - Int.floor u else Int.floor u + 1 - u

private lemma tri_bnds (u : ℝ) : 0 ≤ triW u ∧ triW u ≤ 1 := by
  dsimp only [triW]; split_ifs <;> constructor <;>
    linarith [Int.floor_le u, Int.lt_floor_add_one u]

private lemma cont_tri : Continuous triW := by
  let br : ℤ → ℝ → ℝ := fun k v ↦ if k % 2 = 0 then v - (k : ℝ) else (k : ℝ) + 1 - v
  have hbr : ∀ k : ℤ, Continuous (br k) := fun k ↦ by dsimp only [br]; split_ifs <;> fun_prop
  have htri : ∀ v : ℝ, triW v = br (Int.floor v) v := fun _ ↦ rfl
  refine continuous_iff_continuousAt.mpr fun u ↦
    continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
  · rcases (Int.floor_le u).eq_or_lt with heq | hlt
    · have hev : ∀ v ∈ Ioc ((Int.floor u : ℝ) - 1) u, br (Int.floor u - 1) v = triW v :=
        fun v hv ↦ hv.2.eq_or_lt.elim (fun hvu ↦ by
          rw [hvu]; dsimp only [triW, br]; rw [← heq, Int.floor_intCast]; push_cast
          by_cases hp : Int.floor u % 2 = 0 <;>
            simp [hp, show ((Int.floor u - 1) % 2 = 0) ↔ ¬ (Int.floor u % 2 = 0) by omega])
          fun hv_lt ↦ by
            have hfl : Int.floor v = Int.floor u - 1 := Int.floor_eq_iff.mpr
              ⟨by push_cast; linarith [hv.1], by push_cast; linarith [heq, hv_lt]⟩
            rw [htri, hfl]
      have hju : (Int.floor u : ℝ) - 1 < u := by linarith [heq]
      rw [ContinuousWithinAt, ← hev u (right_mem_Ioc.mpr hju)]
      exact (hbr _).continuousWithinAt.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsLE hju) hev)
    · have hev : ∀ v ∈ Ioc (Int.floor u : ℝ) u, br (Int.floor u) v = triW v := fun v hv ↦ by
        rw [htri, Int.floor_eq_iff.mpr ⟨hv.1.le, hv.2.trans_lt (Int.lt_floor_add_one u)⟩]
      rw [ContinuousWithinAt, ← hev u (right_mem_Ioc.mpr hlt)]
      exact (hbr _).continuousWithinAt.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsLE hlt) hev)
  · have hhi : u < (Int.floor u : ℝ) + 1 := Int.lt_floor_add_one u
    have hev : ∀ v ∈ Ico u ((Int.floor u : ℝ) + 1), br (Int.floor u) v = triW v := fun v hv ↦ by
      rw [htri, Int.floor_eq_iff.mpr ⟨(Int.floor_le u).trans hv.1, hv.2⟩]
    rw [ContinuousWithinAt, ← hev u (left_mem_Ico.mpr hhi)]
    exact (hbr _).continuousWithinAt.congr' (eventuallyEq_of_mem (Ico_mem_nhdsGE hhi) hev)

/-- Piecewise-continuous bounded chirp switching rate on `[0, ∞)`. -/
noncomputable def switchedMatrosovRate (t : ℝ) : ℝ :=
  if t < 0 then 2 else 2 * parW ((t + 4) ^ 2) - triW ((t + 4) ^ 2) / (t + 4) ^ 2

theorem switchedMatrosovRate_def (t : ℝ) :
    switchedMatrosovRate t = (if t < 0 then 2 else
      2 * (if Int.floor ((t + 4) ^ 2) % 2 = 0 then 1 else -1) -
        (if Int.floor ((t + 4) ^ 2) % 2 = 0 then (t + 4) ^ 2 - Int.floor ((t + 4) ^ 2)
          else Int.floor ((t + 4) ^ 2) + 1 - (t + 4) ^ 2) / (t + 4) ^ 2) := by rfl

private noncomputable abbrev swRt := switchedMatrosovRate

private noncomputable def cPh (t : ℝ) : ℝ := (max t 0 + 4)⁻¹ * triW ((max t 0 + 4) ^ 2)

private def cC1 (m : ℕ) : ℝ := if (m : ℤ) % 2 = 0 then 1 else -1

private def cC2 (m : ℕ) : ℝ := if (m : ℤ) % 2 = 0 then -(m : ℝ) else (m : ℝ) + 1

private lemma swRate_bnds {t : ℝ} (ht : 0 ≤ t) : 1 ≤ |swRt t| ∧ |swRt t| ≤ 3 := by
  have hdiv0 : 0 ≤ triW ((t + 4) ^ 2) / (t + 4) ^ 2 := div_nonneg (tri_bnds _).1 (by positivity)
  have hdiv1 : triW ((t + 4) ^ 2) / (t + 4) ^ 2 ≤ 1 / 16 := (div_le_div_iff₀ (by positivity)
    (by norm_num)).mpr (by nlinarith [(tri_bnds ((t + 4) ^ 2)).2])
  have hp : |2 * parW ((t + 4) ^ 2)| = 2 := by dsimp only [parW]; split_ifs <;> norm_num
  rw [swRt, switchedMatrosovRate, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht h)]
  have hsub := abs_sub_abs_le_abs_sub (2 * parW ((t + 4) ^ 2)) (triW ((t + 4) ^ 2) / (t + 4) ^ 2)
  have hadd := abs_sub (2 * parW ((t + 4) ^ 2)) (triW ((t + 4) ^ 2) / (t + 4) ^ 2)
  rw [hp, abs_of_nonneg hdiv0] at hsub hadd; constructor <;> linarith

private lemma chirp_cell_eq (m : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt m - 4) (Real.sqrt ((m + 1 : ℕ) : ℝ) - 4)) (hs0 : 0 ≤ s) :
    swRt s = cC1 m - cC2 m / (s + 4) ^ 2 ∧ cPh s = cC1 m * (s + 4) + cC2 m * (s + 4)⁻¹ := by
  have hs4 : 0 < s + 4 := by linarith
  have hlo : (m : ℝ) < (s + 4) ^ 2 := (Real.sqrt_lt' hs4).mp (by linarith [hs.1])
  have hhi : (s + 4) ^ 2 < ((m : ℤ) : ℝ) + 1 := by
    have h2 := (Real.lt_sqrt hs4.le).mp (by linarith [hs.2] : s + 4 < Real.sqrt ((m + 1 : ℕ) : ℝ))
    push_cast at h2 ⊢; exact h2
  have hfl : Int.floor ((s + 4) ^ 2) = (m : ℤ) := Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩
  dsimp only [swRt, switchedMatrosovRate, cPh, parW, triW, cC1, cC2]
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hs0 h), max_eq_left hs0]
  simp only [hfl]; constructor <;> (split_ifs <;> (push_cast; field_simp [hs4.ne']; ring))

private lemma pcScalar_swRate :
    IsPiecewiseContinuousScalar swRt ∧ ∀ b ≥ 0, ∃ S : Finset ℝ,
      ContinuousOn swRt (Icc 0 b \ S) ∧ ∀ t ∈ Ioo 0 b \ S, HasDerivAt cPh (swRt t) t := by
  classical
  let br : ℕ → ℝ → ℝ := fun m s ↦ cC1 m - cC2 m / (s + 4) ^ 2
  have hbr_at : ∀ (m : ℕ) {r : ℝ}, 0 ≤ r → ContinuousAt (br m) r := fun m {r} hr ↦
    continuousAt_const.sub (continuousAt_const.div
      ((by fun_prop : Continuous fun s : ℝ ↦ (s + 4) ^ 2).continuousAt) (by positivity))
  have hcell_hi : ∀ {r : ℝ}, 0 ≤ r → r < Real.sqrt ((⌊(r + 4) ^ 2⌋₊ + 1 : ℕ) : ℝ) - 4 :=
    fun {r} hr ↦ by
      have h1 : (r + 4) ^ 2 < ((⌊(r + 4) ^ 2⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      linarith [(Real.lt_sqrt (by linarith : 0 ≤ r + 4)).mpr h1]
  have hmain : ∀ b ≥ 0, ∃ S : Finset ℝ, ContinuousOn swRt (Icc 0 b \ S) ∧
      (∀ t ∈ Ioo 0 b \ S, HasDerivAt cPh (swRt t) t) ∧
      (∀ r ∈ Ico 0 b, ∃ y, Tendsto swRt (𝓝[>] r) (𝓝 y)) ∧
      (∀ r ∈ Ioc 0 b, ∃ y, Tendsto swRt (𝓝[<] r) (𝓝 y)) := fun b hb ↦ by
    let M : ℕ := ⌈(b + 4) ^ 2⌉₊ + 2
    let S : Finset ℝ := insert 0 ((Finset.range M).image fun m : ℕ ↦ Real.sqrt m - 4)
    have hng : ∀ {t : ℝ}, t ∈ Icc 0 b \ (S : Set ℝ) →
        0 < t ∧ Real.sqrt (⌊(t + 4) ^ 2⌋₊ : ℝ) - 4 < t := fun {t} ht ↦ by
      have ht0 : 0 < t := ht.1.1.lt_of_ne fun h0 ↦
        ht.2 (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl h0.symm)))
      let m : ℕ := ⌊(t + 4) ^ 2⌋₊
      have hm_lt : m < M := by
        have : m ≤ ⌈(b + 4) ^ 2⌉₊ := Nat.cast_le.mp <|
          ((Nat.floor_le (by positivity)).trans (by nlinarith [ht.1.2, hb])).trans (Nat.le_ceil _)
        dsimp only [M]; omega
      have hlt : (m : ℝ) < (t + 4) ^ 2 := (Nat.floor_le (by positivity)).lt_of_ne fun heq ↦
        ht.2 <| Finset.mem_coe.mpr <| Finset.mem_insert_of_mem <| Finset.mem_image.mpr ⟨m,
          Finset.mem_range.mpr hm_lt,
          by rw [heq, Real.sqrt_sq (by linarith : 0 ≤ t + 4), add_sub_cancel_right]⟩
      exact ⟨ht0, by linarith [(Real.sqrt_lt' (by linarith : 0 < t + 4)).mpr hlt]⟩
    refine ⟨S, fun t ht ↦ ?_, fun t ht ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨ht0, ht_lo⟩ := hng ht
      refine ((hbr_at ⌊(t + 4) ^ 2⌋₊ ht0.le).congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds ht_lo (hcell_hi ht0.le), Ioi_mem_nhds ht0] with s hs hs0
      exact (chirp_cell_eq _ hs hs0.le).1.symm
    · obtain ⟨ht0, ht_lo⟩ := hng ⟨⟨ht.1.1.le, ht.1.2.le⟩, ht.2⟩
      let m : ℕ := ⌊(t + 4) ^ 2⌋₊; have ht4 : t + 4 ≠ 0 := by linarith
      rw [(chirp_cell_eq m ⟨ht_lo, hcell_hi ht0.le⟩ ht0.le).1]
      refine (((((hasDerivAt_id' t).add_const (4 : ℝ)).const_mul (cC1 m)).add
        ((((hasDerivAt_id' t).add_const (4 : ℝ)).inv ht4).const_mul (cC2 m))).congr_deriv
        (by field_simp [ht4]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_lo (hcell_hi ht0.le), Ioi_mem_nhds ht0] with s hs hs0
      exact (chirp_cell_eq m hs hs0.le).2
    · let m : ℕ := ⌊(r + 4) ^ 2⌋₊
      have hr_lo : Real.sqrt m - 4 ≤ r := by
        have := Real.sqrt_le_sqrt (Nat.floor_le (a := (r + 4) ^ 2) (by positivity))
        rw [Real.sqrt_sq (by linarith [hr.1])] at this; linarith
      refine ⟨br m r, (hbr_at m hr.1).continuousWithinAt.tendsto.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (hcell_hi hr.1)] with s hs
      exact (chirp_cell_eq m ⟨hr_lo.trans_lt hs.1, hs.2⟩ (hr.1.trans hs.1.le)).1.symm
    · let m : ℕ := ⌈(r + 4) ^ 2⌉₊ - 1
      have hc_pos : 0 < ⌈(r + 4) ^ 2⌉₊ := Nat.ceil_pos.mpr (sq_pos_of_pos (by linarith [hr.1]))
      have hm_lt : (m : ℝ) < (r + 4) ^ 2 := Nat.lt_ceil.mp (by dsimp only [m]; omega)
      have hm_le : (r + 4) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [show m + 1 = ⌈(r + 4) ^ 2⌉₊ by dsimp only [m]; omega]; exact Nat.le_ceil _
      have hr_lo : Real.sqrt m - 4 < r := by
        linarith [(Real.sqrt_lt' (by linarith [hr.1])).mpr hm_lt]
      have hr_hi : r ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - 4 := by
        have := Real.sqrt_le_sqrt hm_le; rw [Real.sqrt_sq (by linarith [hr.1])] at this; linarith
      refine ⟨br m r, (hbr_at m hr.1.le).continuousWithinAt.tendsto.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (max_lt hr.1 hr_lo)] with s hs
      exact (chirp_cell_eq m ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans_le hr_hi⟩
        ((le_max_left _ _).trans_lt hs.1).le).1.symm
  exact ⟨isPiecewiseContinuousScalar_iff.mpr fun a b ha hab ↦
    let ⟨S, hc, _, hR, hL⟩ := hmain b (ha.trans hab)
    ⟨S, hc.mono (sdiff_le_sdiff_right (Icc_subset_Icc_left ha)),
      fun r hr ↦ hR r ⟨ha.trans hr.1, hr.2⟩, fun r hr ↦ hL r ⟨lt_of_le_of_lt ha hr.1, hr.2⟩⟩,
    fun b hb ↦ let ⟨S, hc, hd, _, _⟩ := hmain b hb; ⟨S, hc, hd⟩⟩

/-- Piecewise-continuous bounded planar vector field showing joint continuity in `t` is needed. -/
noncomputable def switchedMatrosovField (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := planarCubicRotField switchedMatrosovRate t x

theorem switchedMatrosovField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    switchedMatrosovField t x = planarCubicRotField switchedMatrosovRate t x := by rfl

@[simp, grind =] theorem switchedMatrosovField_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : switchedMatrosovField t x i =
      planarCubicRotField switchedMatrosovRate t x i := by rfl

/-- **Sharpness of continuity in `t`**: `ODE.switchedMatrosovField` is piecewise continuous in
`t`, locally Lipschitz in `x`, bounded by `14`, satisfies (1)–(4), yet is not UAS. -/
theorem switchedMatrosovField_not_uas_spec :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
    let V : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 * x 1
    let Vstar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 1) ^ 4
    (∀ t ≥ 0, switchedMatrosovField t 0 = 0) ∧
    IsPiecewiseContinuousInTime switchedMatrosovField D ∧
    IsLocallyLipschitzInState switchedMatrosovField D ∧
    (∀ t ≥ 0, ∀ x ∈ D, ‖switchedMatrosovField t x‖ ≤ 14) ∧
    (∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V switchedMatrosovField t x ≤ Vstar x) ∧
    IsDefinitelyNonzeroOn (lyapunovDeriv W switchedMatrosovField) {x ∈ D | Vstar x = 0} 2 ∧
    ¬ IsNonautUniformlyAsymptoticallyStable switchedMatrosovField D := by
  intro D V W Vstar; obtain ⟨hpc_s, hderiv_s⟩ := pcScalar_swRate
  have hpc_f : IsPiecewiseContinuousInTime switchedMatrosovField D := by
    rw [show switchedMatrosovField = fun t x ↦
      swRt t • e2 (-x 1) (x 0) + e2 (-x 0 * x 1 ^ 2) (-x 1 ^ 3) from
        funext fun t ↦ funext (cubicRot_decomp swRt t)]
    exact (hpc_s.smul_state (fun x : E2 ↦ e2 (-x 1) (x 0)) D).add
      (IsPiecewiseContinuousInTime.of_continuousOn contDiff_cubicDamp.continuous.continuousOn)
  have hbnd_f : ∀ t ≥ 0, ∀ x ∈ D, ‖switchedMatrosovField t x‖ ≤ 14 := fun t ht x hx ↦ by
    have h := norm_cubicRot_le (swRate_bnds ht).2 hx; norm_num [switchedMatrosovField_def] at h ⊢
    exact h
  let u4 : ℝ → ℝ := fun t ↦ max t 0 + 4
  have hu4 : Continuous u4 := (continuous_id.max continuous_const).add continuous_const
  have hch_cont : Continuous cPh := (hu4.inv₀ fun t ↦ by
    dsimp only [u4]; linarith [le_max_right t (0 : ℝ)]).mul (cont_tri.comp (hu4.pow 2))
  have hnot_uas : ¬ IsNonautUniformlyAsymptoticallyStable switchedMatrosovField D := by
    refine not_uas_of_phase (Θ := cPh) le_rfl hch_cont
      (fun b hb ↦ let ⟨S, hc, hd⟩ := hderiv_s b hb
        ⟨S, hc, ⟨3, fun t ht ↦ (swRate_bnds ht.1).2⟩, hd⟩) fun t ht ↦ ?_
    refine int_sin_sq_le_half (g := fun s ↦ s + 4) (g' := fun _ ↦ 1) ht hch_cont
      (by fun_prop : Continuous fun s : ℝ ↦ s + 4).continuousOn (by norm_num)
      (fun τ hτ ↦ by linarith [hτ.1]) (fun τ _ ↦ (hasDerivAt_id' τ).add_const 4)
      (ContinuousOn.intervalIntegrable_of_Icc ht <| continuousOn_const.div
        ((by fun_prop : Continuous fun s : ℝ ↦ (s + 4) ^ 2).continuousOn)
        fun s hs ↦ (sq_pos_of_pos (by linarith [hs.1] : 0 < s + 4)).ne') fun τ hτ ↦ ?_
    have hτ4 : 0 < τ + 4 := by linarith [hτ.1]
    have hsin : |Real.sin (cPh τ)| ≤ (τ + 4)⁻¹ := Real.abs_sin_le_abs.trans <| by
      dsimp only [cPh]; rw [max_eq_left hτ.1]
      exact (abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hτ4.le) (tri_bnds _).1)).trans_le
        (mul_le_of_le_one_right (inv_nonneg.mpr hτ4.le) (tri_bnds _).2)
    rw [one_div, ← inv_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  obtain ⟨_, hf0, _, _, _, _, _, hdV, _, _, hdefW, _⟩ := cubicRot_core rfl
    (fun _ ht ↦ (swRate_bnds ht).1) hnot_uas
  exact ⟨hf0, hpc_f, locLip_cubicRot fun _ _ ↦ ⟨3, fun t ht ↦ (swRate_bnds ht.1).2⟩,
    hbnd_f, hdV, hdefW, hnot_uas⟩

/-- Existential piecewise-continuous sharpness counterexample on `ball 0 2`. -/
theorem exists_piecewiseContinuous_matrosov_not_uas :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (X L : ℝ)
      (V W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (V₁ V₂ Vstar : EuclideanSpace ℝ (Fin 2) → ℝ),
      let D : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
      0 < X ∧ 0 < L ∧ (∀ t ≥ 0, f t 0 = 0) ∧
      IsPiecewiseContinuousInTime f D ∧ IsLocallyLipschitzInState f D ∧
      (∀ t ≥ 0, ∀ x ∈ D, ‖f t x‖ ≤ X) ∧ ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D) ∧
      ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ D) ∧ ContinuousOn V₁ D ∧
      IsPositiveDefiniteOn V₁ D ∧ ContinuousOn V₂ D ∧ IsPositiveDefiniteOn V₂ D ∧
      ContinuousOn Vstar D ∧ (∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) ∧ (∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x) ∧
      (∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x ≤ Vstar x) ∧ (∀ x ∈ D, Vstar x ≤ 0) ∧
      (∀ t ≥ 0, ∀ x ∈ D, |W t x| ≤ L) ∧
      IsDefinitelyNonzeroOn (lyapunovDeriv W f) {x ∈ D | Vstar x = 0} 2 ∧
      ¬ IsNonautUniformlyAsymptoticallyStable f D := by
  obtain ⟨_, hpc, hlip, hbnd, _, _, hnuas⟩ := switchedMatrosovField_not_uas_spec
  obtain ⟨hL, hf0, hV, hW, hVc, hVpd, hVsc, hdV, hVsn, hWb, hdefW, _⟩ :=
    cubicRot_core (f := switchedMatrosovField) rfl (fun _ ht ↦ (swRate_bnds ht).1) hnuas
  exact ⟨switchedMatrosovField, 14, 2, fun _ x ↦ hNSq x, fun _ x ↦ cProd x, hNSq, hNSq,
    fun x ↦ -(x 1) ^ 4, by norm_num, hL, hf0, hpc, hlip, hbnd, hV, hW, hVc, hVpd, hVc, hVpd,
    hVsc, fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl, hdV, hVsn, hWb, hdefW, hnuas⟩

/-- Inverse burst-phase integral `u ↦ ∫ s in 0..u, (1 + s ^ 2 * Real.sin s ^ 2)⁻¹`. -/
noncomputable def smoothBurstInvPhase (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, (1 + s ^ 2 * Real.sin s ^ 2)⁻¹

theorem smoothBurstInvPhase_def (u : ℝ) :
    smoothBurstInvPhase u = ∫ s in (0 : ℝ)..u, (1 + s ^ 2 * Real.sin s ^ 2)⁻¹ := by rfl

private noncomputable abbrev bInv := smoothBurstInvPhase

private noncomputable def invK (s : ℝ) : ℝ := (1 + s ^ 2 * Real.sin s ^ 2)⁻¹

private lemma invK_pos (s : ℝ) : 0 < invK s := by dsimp only [invK]; positivity

private lemma cont_invK : Continuous invK :=
  (continuous_const.add ((continuous_id'.pow 2).mul (Real.continuous_sin.pow 2))).inv₀
    fun _ ↦ (by positivity : 0 < 1 + _ ^ 2 * Real.sin _ ^ 2).ne'

private lemma deriv_invPhase (u : ℝ) : HasDerivAt bInv (invK u) u :=
  intervalIntegral.integral_hasDerivAt_right (cont_invK.intervalIntegrable 0 u)
    (cont_invK.stronglyMeasurableAtFilter volume (𝓝 u)) cont_invK.continuousAt

private lemma strictMono_invPhase : StrictMono bInv :=
  strictMono_of_deriv_pos fun u ↦ by rw [(deriv_invPhase u).deriv]; exact invK_pos u

private lemma surj_invPhase : Function.Surjective bInv := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hstep : ∀ m : ℕ, (5 * Real.pi)⁻¹ * (1 / ((m : ℝ) + 1)) ≤
      ∫ s in (((m + 1 : ℕ) : ℝ) * Real.pi)..(((m + 2 : ℕ) : ℝ) * Real.pi), invK s := fun m ↦ by
    let a : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi; let b : ℝ := a + a⁻¹
    have ha_gt3 : 3 < a := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
    have hinv_lt1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hbc : b ≤ ((m + 2 : ℕ) : ℝ) * Real.pi := by
      have : ((m + 2 : ℕ) : ℝ) * Real.pi = a + Real.pi := by dsimp only [a]; push_cast; ring
      dsimp only [b]; linarith
    have h_lo : ∀ s ∈ Icc a b, (5 : ℝ)⁻¹ ≤ invK s := fun s hs ↦ by
      have hsin_le : |Real.sin s| ≤ a⁻¹ := by
        rw [show s = (s - a) + ((m + 1 : ℕ) : ℝ) * Real.pi by dsimp only [a]; ring,
          Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact Real.abs_sin_le_abs.trans ((abs_of_nonneg (sub_nonneg.mpr hs.1)).trans_le
          (by dsimp only [b] at hs; linarith [hs.2]))
      have hprod : s * |Real.sin s| ≤ 2 :=
        (mul_le_mul (by dsimp only [b] at hs; linarith [hs.2] : s ≤ 2 * a) hsin_le
          (abs_nonneg _) (by positivity)).trans_eq (by field_simp [(show a ≠ 0 by positivity)])
      have hsq4 : s ^ 2 * Real.sin s ^ 2 ≤ 4 := by
        rw [← sq_abs (Real.sin s), ← mul_pow]
        nlinarith [mul_nonneg (by linarith [hs.1] : 0 ≤ s) (abs_nonneg (Real.sin s))]
      dsimp only [invK]; exact (inv_le_inv₀ (by norm_num) (by positivity)).mpr (by linarith)
    have hint1 := cont_invK.intervalIntegrable (μ := volume) a b
    have hint2 := cont_invK.intervalIntegrable (μ := volume) b (((m + 2 : ℕ) : ℝ) * Real.pi)
    have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint1 h_lo
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show b - a = a⁻¹ by dsimp only [b]; ring] at h1
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hbc fun s _ ↦ (invK_pos s).le
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    linarith [show a⁻¹ * (5 : ℝ)⁻¹ = (5 * Real.pi)⁻¹ * (1 / ((m : ℝ) + 1)) by
      dsimp only [a]; push_cast; field_simp [hpi_pos.ne']]
  have hsum : ∀ N : ℕ, (5 * Real.pi)⁻¹ * (∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))) ≤
      bInv (((N + 1 : ℕ) : ℝ) * Real.pi) := Nat.rec
    (by simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.zero_add,
          Nat.cast_one, one_mul]
        exact intervalIntegral.integral_nonneg (μ := volume) hpi_pos.le fun s _ ↦ (invK_pos s).le)
    fun N ih ↦ by
      rw [Finset.sum_range_succ, mul_add]
      let c1 : ℝ := ((N + 1 : ℕ) : ℝ) * Real.pi; let c2 : ℝ := ((N + 2 : ℕ) : ℝ) * Real.pi
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (cont_invK.intervalIntegrable (μ := volume) 0 c1)
        (cont_invK.intervalIntegrable (μ := volume) c1 c2)
      have hsN := hstep N; dsimp only [bInv, smoothBurstInvPhase, invK, c1, c2] at hsplit hsN ih ⊢
      change _ ≤ ∫ s in (0 : ℝ)..(((N + 2 : ℕ) : ℝ) * Real.pi), (1 + s ^ 2 * Real.sin s ^ 2)⁻¹
      linarith
  have hatTop := tendsto_atTop_mono hsum
    ((Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop (by positivity))
  have heven : (fun s : ℝ ↦ invK (-s)) = invK := by ext s; simp [invK, Real.sin_neg]
  have hodd : ∀ u : ℝ, bInv (-u) = -bInv u := fun u ↦ by
    dsimp only [bInv, smoothBurstInvPhase]
    change ∫ s in (0 : ℝ)..(-u), invK s = -∫ s in (0 : ℝ)..u, invK s
    rw [intervalIntegral.integral_symm (-u) 0]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg invK (a := (0 : ℝ)) (b := u)
    rw [neg_zero, heven] at hcomp
    exact hcomp.symm
  have hcont : Continuous bInv :=
    continuous_iff_continuousAt.mpr fun u ↦ (deriv_invPhase u).continuousAt
  have hnonneg : ∀ {y : ℝ}, 0 ≤ y → ∃ u, bInv u = y := fun {y} hy ↦ by
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hatTop y).exists
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ) * Real.pi)
      hcont.continuousOn ⟨by simpa [bInv, smoothBurstInvPhase] using hy, hN⟩
    exact ⟨u, hu⟩
  intro y; rcases le_total 0 y with hy | hy
  · exact hnonneg hy
  · obtain ⟨u, hu⟩ := hnonneg (neg_nonneg.mpr hy); exact ⟨-u, by rw [hodd, hu, neg_neg]⟩

private noncomputable def burstIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective bInv strictMono_invPhase surj_invPhase

/-- Global order-isomorphism inverse of `ODE.smoothBurstInvPhase`. -/
noncomputable def smoothBurstPhase : ℝ → ℝ := burstIso.symm

/-- Smooth unbounded rate `1 + smoothBurstPhase t ^ 2 * Real.sin (smoothBurstPhase t) ^ 2`. -/
noncomputable def smoothBurstRate (t : ℝ) : ℝ :=
  1 + smoothBurstPhase t ^ 2 * Real.sin (smoothBurstPhase t) ^ 2

theorem smoothBurstRate_def (t : ℝ) :
    smoothBurstRate t = 1 + smoothBurstPhase t ^ 2 * Real.sin (smoothBurstPhase t) ^ 2 := by rfl

private noncomputable abbrev bPh := smoothBurstPhase

private noncomputable abbrev bRt := smoothBurstRate

private lemma bPhase_linv (u : ℝ) : bPh (bInv u) = u := burstIso.symm_apply_apply u

private lemma bPhase_rinv (t : ℝ) : bInv (bPh t) = t := burstIso.apply_symm_apply t

private lemma cont_bPhase : Continuous bPh := burstIso.symm.toHomeomorph.continuous

private lemma deriv_bPhase (t : ℝ) : HasDerivAt bPh (bRt t) t := by
  simpa only [invK, inv_inv, bRt, smoothBurstRate_def] using
    HasDerivAt.of_local_left_inverse cont_bPhase.continuousAt (deriv_invPhase (bPh t))
      (invK_pos (bPh t)).ne' (Filter.Eventually.of_forall bPhase_rinv)

private lemma smooth_bPhase : ContDiff ℝ (⊤ : ℕ∞) bPh :=
  contDiff_infty.mpr <| Nat.rec (contDiff_zero.mpr cont_bPhase) fun n ih ↦ by
    refine (contDiff_succ_iff_deriv (n := (n : ℕ∞))).mpr
      ⟨fun t ↦ (deriv_bPhase t).differentiableAt, by simp, ?_⟩
    rw [show deriv bPh = bRt from funext fun t ↦ (deriv_bPhase t).deriv]
    exact contDiff_const.add ((ih.pow 2).mul ((Real.contDiff_sin.comp ih).pow 2))

/-- Smooth unbounded planar vector field showing `‖f t x‖ ≤ X` cannot be omitted. -/
noncomputable def unboundedMatrosovField (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := planarCubicRotField smoothBurstRate t x

theorem unboundedMatrosovField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unboundedMatrosovField t x = planarCubicRotField smoothBurstRate t x := by rfl

@[simp, grind =] theorem unboundedMatrosovField_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : unboundedMatrosovField t x i =
      planarCubicRotField smoothBurstRate t x i := by rfl

/-- **Sharpness of uniform boundedness `‖f t x‖ ≤ X`**: `ODE.unboundedMatrosovField` is `C^∞`,
locally Lipschitz in `x`, unbounded on `[0, ∞) × ball 0 2`, and not UAS on `ball 0 2`. -/
theorem unboundedMatrosovField_not_uas_spec :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
    let V : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 * x 1
    let Vstar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 1) ^ 4
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry unboundedMatrosovField) ∧
    (∀ t ≥ 0, unboundedMatrosovField t 0 = 0) ∧
    IsLocallyLipschitzInState unboundedMatrosovField D ∧
    ¬ (∃ X > 0, ∀ t ≥ 0, ∀ x ∈ D, ‖unboundedMatrosovField t x‖ ≤ X) ∧
    (∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V unboundedMatrosovField t x ≤ Vstar x) ∧
    IsDefinitelyNonzeroOn (lyapunovDeriv W unboundedMatrosovField) {x ∈ D | Vstar x = 0} 2 ∧
    ¬ IsNonautUniformlyAsymptoticallyStable unboundedMatrosovField D := by
  intro D V W Vstar
  have hrate_sm : ContDiff ℝ (⊤ : ℕ∞) bRt :=
    contDiff_const.add ((smooth_bPhase.pow 2).mul ((Real.contDiff_sin.comp smooth_bPhase).pow 2))
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry unboundedMatrosovField) := by
    have hr := hrate_sm.comp (contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : ℝ × E2 → ℝ))
    have hx0 := proj0.contDiff.comp (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : ℝ × E2 → E2))
    have hx1 := proj1.contDiff.comp (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : ℝ × E2 → E2))
    exact contDiff_e2 ((hr.neg.mul hx1).sub (hx0.mul (hx1.pow 2))) ((hr.mul hx0).sub (hx1.pow 3))
  have hrate_ge1 : ∀ t, 1 ≤ bRt t := fun _ ↦ le_add_of_nonneg_right (by positivity)
  have hInv0 : bInv 0 = 0 := by simp [bInv, smoothBurstInvPhase]
  have hunbnd : ¬ (∃ X > 0, ∀ t ≥ 0, ∀ x ∈ D, ‖unboundedMatrosovField t x‖ ≤ X) := by
    rintro ⟨X, _, hX⟩; let k : ℕ := ⌈X⌉₊ + 1; let u : ℝ := Real.pi / 2 + (k : ℝ) * Real.pi
    have hpi : 0 < Real.pi := Real.pi_pos; have hu_pos : 0 < u := by dsimp only [u]; positivity
    let t : ℝ := bInv u
    have ht0 : 0 ≤ t := hInv0 ▸ strictMono_invPhase.monotone hu_pos.le
    have he10 : e2 1 0 ∈ D := by
      rw [mem_ball_zero_iff]; have : ‖e2 1 0‖ ^ 2 = 1 := by simp [norm_sq_e2_eq, e2]
      nlinarith [norm_nonneg (e2 1 0)]
    have hle := hX t ht0 (e2 1 0) he10
    have hnorm_sq : ‖unboundedMatrosovField t (e2 1 0)‖ ^ 2 = bRt t ^ 2 := by
      simp [norm_sq_e2_eq, unboundedMatrosovField_def, e2]
    have hsin_sq : Real.sin u ^ 2 = 1 := by
      dsimp only [u]; rw [Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one,
        ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
    have hrate_val : bRt t = 1 + u ^ 2 := by
      change 1 + bPh (bInv u) ^ 2 * Real.sin (bPh (bInv u)) ^ 2 = 1 + u ^ 2
      rw [bPhase_linv, hsin_sq, mul_one]
    have hk_gt : X < (k : ℝ) := by dsimp only [k]; push_cast; linarith [Nat.le_ceil X]
    have hu_gt : (k : ℝ) < u := by
      dsimp only [u]; nlinarith [Real.pi_gt_d2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hrate_val] at hnorm_sq
    nlinarith [norm_nonneg (unboundedMatrosovField t (e2 1 0)), sq_nonneg (u - 1)]
  have hnot_uas : ¬ IsNonautUniformlyAsymptoticallyStable unboundedMatrosovField D := by
    let t₀ : ℝ := bInv 2
    have ht₀ : 0 ≤ t₀ := hInv0 ▸ strictMono_invPhase.monotone (by norm_num)
    refine not_uas_of_phase (Θ := bPh) ht₀ cont_bPhase (fun b hb ↦ ⟨∅, by
      simpa using hrate_sm.continuous.continuousOn, ?_, fun t _ ↦ deriv_bPhase t⟩) fun t ht ↦ ?_
    · obtain ⟨tm, _, htm⟩ := (isCompact_Icc (a := t₀) (b := b)).exists_isMaxOn
        (nonempty_Icc.mpr hb) hrate_sm.continuous.continuousOn
      exact ⟨bRt tm, fun t ht ↦ by
        rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (hrate_ge1 t))]; exact htm ht⟩
    · have hΘ_ge2 : ∀ τ ≥ t₀, 2 ≤ bPh τ := fun _ hτ ↦ burstIso.le_symm_apply.mpr hτ
      exact int_sin_sq_le_half ht cont_bPhase cont_bPhase.continuousOn (by rw [bPhase_linv])
        (fun τ hτ ↦ hΘ_ge2 τ hτ.1) (fun τ _ ↦ deriv_bPhase τ)
        (ContinuousOn.intervalIntegrable_of_Icc ht <| hrate_sm.continuous.continuousOn.div
          (cont_bPhase.pow 2).continuousOn
          fun τ hτ ↦ (sq_pos_of_pos (by linarith [hΘ_ge2 τ hτ.1])).ne')
        fun τ hτ ↦ by
          rw [le_div_iff₀ (sq_pos_of_pos (by linarith [hΘ_ge2 τ hτ.1])),
            mul_comm, bRt, smoothBurstRate_def]; linarith
  obtain ⟨_, hf0, _, _, _, _, _, hdV, _, _, hdefW, _⟩ := cubicRot_core rfl
    (fun t _ ↦ (hrate_ge1 t).trans (le_abs_self _)) hnot_uas
  exact ⟨hf_sm, hf0, IsLocallyLipschitzInState.of_contDiffOn isOpen_ball
    ((hf_sm.of_le (by norm_num)).contDiffOn), hunbnd, hdV, hdefW, hnot_uas⟩

/-- Existential smooth unbounded-vector-field sharpness counterexample on `ball 0 2`. -/
theorem exists_unbounded_continuous_matrosov_not_uas :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
      (V W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (V₁ V₂ Vstar : EuclideanSpace ℝ (Fin 2) → ℝ),
      let D : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
      0 < L ∧ (∀ t ≥ 0, f t 0 = 0) ∧ ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ D) ∧
      IsLocallyLipschitzInState f D ∧ ¬ (∃ X > 0, ∀ t ≥ 0, ∀ x ∈ D, ‖f t x‖ ≤ X) ∧
      ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D) ∧
      ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ D) ∧ ContinuousOn V₁ D ∧
      IsPositiveDefiniteOn V₁ D ∧ ContinuousOn V₂ D ∧ IsPositiveDefiniteOn V₂ D ∧
      ContinuousOn Vstar D ∧ (∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) ∧ (∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x) ∧
      (∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x ≤ Vstar x) ∧ (∀ x ∈ D, Vstar x ≤ 0) ∧
      (∀ t ≥ 0, ∀ x ∈ D, |W t x| ≤ L) ∧
      IsDefinitelyNonzeroOn (lyapunovDeriv W f) {x ∈ D | Vstar x = 0} 2 ∧
      ¬ IsNonautUniformlyAsymptoticallyStable f D := by
  obtain ⟨hf_sm, _, hlip, hunbnd, _, _, hnuas⟩ := unboundedMatrosovField_not_uas_spec
  obtain ⟨hL, hf0, hV, hW, hVc, hVpd, hVsc, hdV, hVsn, hWb, hdefW, _⟩ :=
    cubicRot_core (f := unboundedMatrosovField) rfl
      (fun t _ ↦ (le_add_of_nonneg_right (by positivity :
        0 ≤ bPh t ^ 2 * Real.sin (bPh t) ^ 2)).trans (le_abs_self _)) hnuas
  exact ⟨unboundedMatrosovField, 2, fun _ x ↦ hNSq x, fun _ x ↦ cProd x, hNSq, hNSq,
    fun x ↦ -(x 1) ^ 4, hL, hf0, hf_sm.continuous.continuousOn, hlip, hunbnd, hV, hW, hVc, hVpd,
    hVc, hVpd, hVsc, fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl, hdV, hVsn, hWb, hdefW, hnuas⟩

end PlanarWitnesses

end ODE
