module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Projected Gradient Descent Direction and Armijo Backtracking

First-order stationarity characterization for projected gradient steps on closed convex subsets of
a real Hilbert space and existence, minimal exponent selection, and feasibility of Armijo
backtracking along descent directions:

1. **Projected gradient descent direction**: for closed convex `C ⊆ H`, `x ∈ C`,
   `HasGradientAt g gx x`, and `β > 0`, the projected step `d = metricProj C (x - β • gx) - x`
   satisfies `⟪gx, d⟫_ℝ ≤ -(1 / β) * ‖d‖ ^ 2 ≤ 0`, with strict inequality whenever
   `metricProj C (x - β • gx) ≠ x`.
2. **Stationarity equivalence**: when `g : H → ℝ` is globally convex on `Set.univ` and admits
   gradient `gx` at `x ∈ C`, `⟪gx, metricProj C (x - β • gx) - x⟫_ℝ = 0` holds if and only if
   `IsMinOn g C x`, via `Optimization.criticality_tfae` and the convex tangent inequality at `x`.
3. **Armijo backtracking line search**: for `σ ∈ (0, 1)`, `HasGradientAt g gx x`, and a strict
   descent direction `⟪gx, v⟫_ℝ < 0`, there exists a threshold `γBar ∈ (0, 1)` such that
   `g (x + γ • v) < g x + σ * γ * ⟪gx, v⟫_ℝ` for all `γ ∈ (0, γBar]`, hence a minimal dyadic
   backtracking exponent `armijoBacktrackExp` (`Nat.find`) preserving feasibility in convex `C`
   along `v = z - x` (`z ∈ C`) and strictly decreasing `g`.

## Main declarations

- `Optimization.inner_grad_metricProj_sub_le_zero`,
  `Optimization.inner_grad_metricProj_sub_nonpos`,
  `Optimization.inner_grad_metricProj_sub_lt_zero_of_ne`,
  `Optimization.inner_grad_metricProj_sub_eq_zero_iff`.
- `Optimization.exists_armijo_threshold`, `Optimization.exists_armijo_dyadic_exp`,
  `Optimization.armijoBacktrackExp`, `Optimization.armijoBacktrackExp_spec`,
  `Optimization.armijoBacktrackExp_minimal`, `Optimization.armijoBacktrackStep_mem`,
  `Optimization.armijoBacktrack_lt_of_neg`.

## References

* Stephan Dempe, Joydeep Dutta, Tanushree Pandit, K. S. Mallikarjuna Rao, *A simple algorithm
  for the simple bilevel programming (SBP) problem*, arXiv:2504.12168 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Topology

namespace Optimization

section DirectionalHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_line_of_hasGradientAt {g : H → ℝ} {gx x d : H}
    (hg : HasGradientAt g gx x) :
    HasDerivAt (fun t : ℝ ↦ g (x + t • d)) ⟪gx, d⟫_ℝ 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hfd : HasFDerivAt g (innerSL ℝ gx) (x + (0 : ℝ) • d) := by
    simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  simpa [Function.comp_def, innerSL_apply_apply] using (hfd.comp 0 hpath.hasFDerivAt).hasDerivAt

private lemma tangent_le_of_convexOn_of_hasGradientAt {g : H → ℝ} {gx x : H}
    (hgconv : ConvexOn ℝ Set.univ g) (hg : HasGradientAt g gx x) (y : H) :
    g x + ⟪gx, y - x⟫_ℝ ≤ g y := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hderiv : HasDerivAt φ ⟪gx, y - x⟫_ℝ 0 := hasDerivAt_line_of_hasGradientAt hg
  have htendsto := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope φ 0 t ≤ g y - g x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv_step := hgconv.2
    have hconv := hconv_step (Set.mem_univ x) (Set.mem_univ y) (a := 1 - t) (b := t)
      (by linarith [ht.2]) ht.1.le (by ring)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hpt] at hconv
    change g (x + t • (y - x)) ≤ (1 - t) * g x + t * g y at hconv
    rw [slope_def_field, sub_zero]
    change (g (x + t • (y - x)) - g (x + (0 : ℝ) • (y - x))) / t ≤ g y - g x
    rw [zero_smul, add_zero]
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  have hle : ⟪gx, y - x⟫_ℝ ≤ g y - g x := le_of_tendsto htendsto hslope_le
  linarith

private lemma inner_grad_sub_nonneg_of_isMinOn {C : Set H} (hconv : Convex ℝ C) {g : H → ℝ}
    {gx x : H} (hx : x ∈ C) (hg : HasGradientAt g gx x) (hmin : IsMinOn g C x)
    {y : H} (hy : y ∈ C) : 0 ≤ ⟪gx, y - x⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hderiv : HasDerivAt φ ⟪gx, y - x⟫_ℝ 0 := hasDerivAt_line_of_hasGradientAt hg
  have htendsto := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : x + t • (y - x) ∈ C := by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by rw [sub_smul, one_smul, smul_sub]; abel]
      have hconv_C := hconv
      exact hconv_C hx hy (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1.le (by ring)
    rw [slope_def_field, sub_zero]
    change 0 ≤ (g (x + t • (y - x)) - g (x + (0 : ℝ) • (y - x))) / t
    rw [zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
  exact ge_of_tendsto htendsto hslope_ge

end DirectionalHelpers

/-! ### Projected gradient descent direction and stationarity -/

section ProjectedGradientStationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quadratic descent bound along the projected gradient direction: for closed convex `C`, `x ∈ C`,
`HasGradientAt g gx x`, and `0 < β`,
`⟪gx, metricProj C (x - β • gx) - x⟫_ℝ ≤ -(1 / β) * ‖metricProj C (x - β • gx) - x‖ ^ 2`. -/
theorem inner_grad_metricProj_sub_le_zero {C : Set H} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {g : H → ℝ} {gx x : H} (hx : x ∈ C) (_hg : HasGradientAt g gx x) {β : ℝ} (hβ : 0 < β) :
    ⟪gx, metricProj C (x - β • gx) - x⟫_ℝ ≤ -(1 / β) * ‖metricProj C (x - β • gx) - x‖ ^ 2 :=
  inner_neg_smul_metricProj_le hclosed hconv hx gx hβ

/-- Nonpositivity of the directional derivative along the projected gradient displacement:
`⟪gx, metricProj C (x - β • gx) - x⟫_ℝ ≤ 0` for `0 < β`. -/
theorem inner_grad_metricProj_sub_nonpos {C : Set H} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {g : H → ℝ} {gx x : H} (hx : x ∈ C) (hg : HasGradientAt g gx x) {β : ℝ} (hβ : 0 < β) :
    ⟪gx, metricProj C (x - β • gx) - x⟫_ℝ ≤ 0 :=
  (inner_grad_metricProj_sub_le_zero hclosed hconv hx hg hβ).trans <|
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- Strict descent along the projected gradient displacement whenever `x` is not a projected
gradient fixed point (`metricProj C (x - β • gx) ≠ x`). -/
theorem inner_grad_metricProj_sub_lt_zero_of_ne {C : Set H} (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {g : H → ℝ} {gx x : H} (hx : x ∈ C) (hg : HasGradientAt g gx x)
    {β : ℝ} (hβ : 0 < β) (hne : metricProj C (x - β • gx) ≠ x) :
    ⟪gx, metricProj C (x - β • gx) - x⟫_ℝ < 0 := by
  have hnorm_pos : 0 < ‖metricProj C (x - β • gx) - x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hquad := inner_grad_metricProj_sub_le_zero hclosed hconv hx hg hβ
  have hrhs : -(1 / β) * ‖metricProj C (x - β • gx) - x‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (sq_pos_of_pos hnorm_pos)
  exact lt_of_le_of_lt hquad hrhs

/-- **Projected gradient stationarity equivalence**: for closed convex `C`, globally convex
`g : H → ℝ` on `Set.univ`, `x ∈ C`, `HasGradientAt g gx x`, and `0 < β`, vanishing of
`⟪gx, metricProj C (x - β • gx) - x⟫_ℝ` is equivalent to `IsMinOn g C x`. -/
theorem inner_grad_metricProj_sub_eq_zero_iff {C : Set H} (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {g : H → ℝ} (hgconv : ConvexOn ℝ Set.univ g) {gx x : H}
    (hx : x ∈ C) (hg : HasGradientAt g gx x) {β : ℝ} (hβ : 0 < β) :
    ⟪gx, metricProj C (x - β • gx) - x⟫_ℝ = 0 ↔ IsMinOn g C x := by
  have hvi_iff : ⟪gx, metricProj C (x - β • gx) - x⟫_ℝ = 0 ↔ ∀ y ∈ C, 0 ≤ ⟪gx, y - x⟫_ℝ := by
    constructor
    · intro hzero
      have hquad := inner_grad_metricProj_sub_le_zero hclosed hconv hx hg hβ
      rw [hzero] at hquad
      have hnorm_sq : ‖metricProj C (x - β • gx) - x‖ ^ 2 ≤ 0 := by
        have hpos : 0 < 1 / β := by positivity
        nlinarith
      have hfix : metricProj C (x - β • gx) = x :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))))
      have hcone : -(β • gx) ∈ normalCone C x :=
        ((criticality_tfae hclosed hconv hx (β • gx)).out 1 3).mp hfix
      have hcone' : -gx ∈ normalCone C x := by
        have hsmul := smul_mem_normalCone (inv_nonneg.mpr hβ.le) hcone
        have heq : β⁻¹ • -(β • gx) = -gx := by
          rw [smul_neg, ← mul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
        rwa [heq] at hsmul
      exact ((criticality_tfae hclosed hconv hx gx).out 3 2).mp hcone'
    · intro hvi
      have hcone : -gx ∈ normalCone C x :=
        ((criticality_tfae hclosed hconv hx gx).out 2 3).mp hvi
      have hcone' : -(β • gx) ∈ normalCone C x := by
        have hsmul := smul_mem_normalCone hβ.le hcone
        have heq : β • (-gx) = -(β • gx) := smul_neg β gx
        rwa [heq] at hsmul
      have hfix : metricProj C (x - β • gx) = x :=
        ((criticality_tfae hclosed hconv hx (β • gx)).out 3 1).mp hcone'
      simp [hfix]
  rw [hvi_iff]
  exact ⟨fun hvi _ hy ↦ le_trans (le_add_of_nonneg_right (hvi _ hy))
      (tangent_le_of_convexOn_of_hasGradientAt hgconv hg _),
    fun hmin _ hy ↦ inner_grad_sub_nonneg_of_isMinOn hconv hx hg hmin hy⟩

end ProjectedGradientStationarity

/-! ### Armijo backtracking along descent directions -/

section ArmijoBacktracking

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Positive Armijo step-size threshold**: for `σ ∈ (0, 1)`, `HasGradientAt g gx x`, and a strict
descent direction `⟪gx, v⟫_ℝ < 0`, there exists `γBar ∈ (0, 1)` such that strict Armijo sufficient
decrease holds for every `γ ∈ (0, γBar]`. -/
theorem exists_armijo_threshold {g : H → ℝ} {gx x v : H} {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g gx x) (hv : ⟪gx, v⟫_ℝ < 0) :
    ∃ γBar ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioc (0 : ℝ) γBar,
      g (x + γ • v) < g x + σ * γ * ⟪gx, v⟫_ℝ := by
  let ψ : ℝ → ℝ := fun t ↦ g (x + t • v) - (g x + σ * t * ⟪gx, v⟫_ℝ)
  have hderiv_g : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) ⟪gx, v⟫_ℝ 0 :=
    hasDerivAt_line_of_hasGradientAt hg
  have hderiv_lin : HasDerivAt (fun t : ℝ ↦ g x + σ * t * ⟪gx, v⟫_ℝ) (σ * ⟪gx, v⟫_ℝ) 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (σ * ⟪gx, v⟫_ℝ) * t) (σ * ⟪gx, v⟫_ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (σ * ⟪gx, v⟫_ℝ)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul.const_add (g x)
  have hderiv_ψ : HasDerivAt ψ ((1 - σ) * ⟪gx, v⟫_ℝ) 0 := by
    convert hderiv_g.sub hderiv_lin using 1
    ring
  have hslope_tendsto := (hasDerivAt_iff_tendsto_slope.mp hderiv_ψ).mono_left
    (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hneg_slope : (1 - σ) * ⟪gx, v⟫_ℝ < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hσ.2) hv
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope ψ 0 t < 0 :=
    hslope_tendsto.eventually (Iio_mem_nhds hneg_slope)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let γBar : ℝ := min (δ / 2) (1 / 2)
  have hγBar_pos : 0 < γBar := lt_min (by positivity) (by norm_num)
  have hγBar_lt : γBar < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨γBar, ⟨hγBar_pos, hγBar_lt⟩, fun γ hγ ↦ ?_⟩
  have hγ_lt_δ : γ < δ := hγ.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hγ_ball : γ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hγ.1] using hγ_lt_δ, hγ.1⟩
  have hslope_lt : slope ψ 0 γ < 0 := hδ hγ_ball
  rw [slope_def_field, sub_zero] at hslope_lt
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0, sub_zero] at hslope_lt
  have hψ_lt : ψ γ < 0 := (div_neg_iff.mp hslope_lt).elim
    (fun h ↦ absurd h.2 (not_lt.mpr hγ.1.le)) And.left
  dsimp only [ψ] at hψ_lt
  linarith

/-- **Existence of a dyadic Armijo exponent**: under `σ ∈ (0, 1)`, `HasGradientAt g gx x`, and
`⟪gx, v⟫_ℝ < 0`, there exists `j : ℕ` such that `γ = 2 ^ (-j)` satisfies strict Armijo decrease. -/
theorem exists_armijo_dyadic_exp {g : H → ℝ} {gx x v : H} {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g gx x) (hv : ⟪gx, v⟫_ℝ < 0) :
    ∃ j : ℕ, g (x + (2 : ℝ) ^ (-(j : ℤ)) • v) < g x + σ * (2 : ℝ) ^ (-(j : ℤ)) * ⟪gx, v⟫_ℝ := by
  obtain ⟨γBar, hγBar, harm⟩ := exists_armijo_threshold hσ hg hv
  obtain ⟨j, hj⟩ := exists_nat_ge (γBar⁻¹)
  have hpow_ge : γBar⁻¹ ≤ (2 : ℝ) ^ j := by
    have hj' : (j : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    simpa using hj.trans hj'
  have hstep_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos zero_lt_two _
  have hstep_le : (2 : ℝ) ^ (-(j : ℤ)) ≤ γBar := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_of_inv_le₀ hγBar.1 hpow_ge
  exact ⟨j, harm _ ⟨hstep_pos, hstep_le⟩⟩

/-- Minimal nonnegative dyadic backtracking exponent `j : ℕ` (`γ = 2 ^ (-j)`) satisfying the strict
Armijo condition `g (x + 2 ^ (-j) • v) < g x + σ * 2 ^ (-j) * ⟪gx, v⟫_ℝ`. -/
noncomputable def armijoBacktrackExp (g : H → ℝ) (gx x v : H) (σ : ℝ)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g gx x) (hv : ⟪gx, v⟫_ℝ < 0) : ℕ :=
  @Nat.find
    (fun j : ℕ ↦ g (x + (2 : ℝ) ^ (-(j : ℤ)) • v) < g x + σ * (2 : ℝ) ^ (-(j : ℤ)) * ⟪gx, v⟫_ℝ)
    (Classical.decPred _) (exists_armijo_dyadic_exp hσ hg hv)

/-- The minimal dyadic exponent `armijoBacktrackExp` satisfies the strict Armijo decrease bound. -/
theorem armijoBacktrackExp_spec (g : H → ℝ) (gx x v : H) (σ : ℝ)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g gx x) (hv : ⟪gx, v⟫_ℝ < 0) :
    g (x + (2 : ℝ) ^ (-(armijoBacktrackExp g gx x v σ hσ hg hv : ℤ)) • v) <
      g x + σ * (2 : ℝ) ^ (-(armijoBacktrackExp g gx x v σ hσ hg hv : ℤ)) * ⟪gx, v⟫_ℝ :=
  @Nat.find_spec _ (Classical.decPred _) (exists_armijo_dyadic_exp hσ hg hv)

/-- Minimality of `armijoBacktrackExp`: every smaller exponent `k` violates the strict Armijo
decrease inequality. -/
theorem armijoBacktrackExp_minimal (g : H → ℝ) (gx x v : H) (σ : ℝ)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g gx x) (hv : ⟪gx, v⟫_ℝ < 0)
    {k : ℕ} (hk : k < armijoBacktrackExp g gx x v σ hσ hg hv) :
    g x + σ * (2 : ℝ) ^ (-(k : ℤ)) * ⟪gx, v⟫_ℝ ≤ g (x + (2 : ℝ) ^ (-(k : ℤ)) • v) :=
  not_lt.mp (@Nat.find_min _ (Classical.decPred _) (exists_armijo_dyadic_exp hσ hg hv) k hk)

/-- **Strict objective decrease at the Armijo backtracking step**: along `v = z - x` with
`⟪gx, z - x⟫_ℝ < 0`, the selected backtracking step strictly decreases `g`. -/
theorem armijoBacktrack_lt_of_neg {g : H → ℝ} {gx x z : H} {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g gx x) (hv : ⟪gx, z - x⟫_ℝ < 0) :
    g (x + (2 : ℝ) ^ (-(armijoBacktrackExp g gx x (z - x) σ hσ hg hv : ℤ)) • (z - x)) < g x := by
  have hspec := armijoBacktrackExp_spec g gx x (z - x) σ hσ hg hv
  have hstep_pos :
      (0 : ℝ) < (2 : ℝ) ^ (-(armijoBacktrackExp g gx x (z - x) σ hσ hg hv : ℤ)) :=
    zpow_pos zero_lt_two _
  have hneg :
      σ * (2 : ℝ) ^ (-(armijoBacktrackExp g gx x (z - x) σ hσ hg hv : ℤ)) * ⟪gx, z - x⟫_ℝ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hσ.1 hstep_pos) hv
  linarith

end ArmijoBacktracking

section ConvexFeasibility

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- **Convex feasibility of dyadic backtracking steps**: if `C` is convex and `x, z ∈ C`, then
`x + 2 ^ (-j) • (z - x) ∈ C` for every `j : ℕ`. -/
theorem armijoBacktrackStep_mem {C : Set H} (hconv : Convex ℝ C) {x z : H}
    (hx : x ∈ C) (hz : z ∈ C) (j : ℕ) :
    x + (2 : ℝ) ^ (-(j : ℤ)) • (z - x) ∈ C := by
  have ht0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) := zpow_nonneg zero_le_two _
  have ht1 : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg j))
  rw [show x + (2 : ℝ) ^ (-(j : ℤ)) • (z - x) =
    (1 - (2 : ℝ) ^ (-(j : ℤ))) • x + (2 : ℝ) ^ (-(j : ℤ)) • z by
      rw [sub_smul, one_smul, smul_sub]; abel]
  exact hconv hx hz (sub_nonneg.mpr ht1) ht0 (sub_add_cancel _ _)

end ConvexFeasibility

end Optimization
