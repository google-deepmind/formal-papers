/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Two-Block Alternating Direction Method of Multipliers with Golden-Ratio Step Length

Convergence theory for the two-block alternating direction method of multipliers (ADMM) on
linearly constrained extended-real problems `min_{A y + B z = c} f(y) + g(z)` over real Hilbert
spaces `Y`, `Z`, `W` with penalty `σ > 0` and dual step length `τ ∈ (0, (1 + √5) / 2)` under
`L_σ(y, z; x) = f(y) + g(z) - ⟪x, A y + B z - c⟫ + (σ / 2) ‖A y + B z - c‖²` (Fortin and
Glowinski, 1983; Glowinski, 1984; Fazel, Pong, Sun, and Tseng, 2013).

## Main declarations

* `Optimization.IsTwoBlockAdmmKKT`, `Optimization.le_add_of_isTwoBlockAdmmKKT`,
  `Optimization.isMinOn_of_isTwoBlockAdmmKKT`: KKT saddle optimality and global primal optimality.
* `Optimization.IsTwoBlockAdmmSeq`, `Optimization.adjoint_mem_subdifferential_of_isMinOn_augLag`,
  `Optimization.isMinOn_augLag_of_adjoint_mem_subdifferential`,
  `Optimization.isTwoBlockAdmmSeq_of_isMinOn_augLag`: ADMM iterate predicate and subproblem laws.
* `Optimization.one_lt_goldenRatioStep`, `Optimization.goldenRatioStep_lt_two`,
  `Optimization.goldenRatio_quad_eq_zero_iff`, `Optimization.goldenRatio_quad_neg_iff`,
  `Optimization.goldenRatio_lyapunov_barrier_sharpness`: golden-ratio step-length algebra.
* `Optimization.exists_lyapunov_descent_of_isTwoBlockAdmmSeq`,
  `Optimization.tendsto_residual_of_isTwoBlockAdmmSeq`, `Optimization.twoBlockAdmm_convergence`,
  `Optimization.twoBlockAdmm_overrelaxed_witness`: Hilbert-space Lyapunov descent,
  finite-dimensional iterate convergence under standard Lean axioms, and over-relaxed witness.

## References

* Chengjing Wang, Peipei Tang, Wenling He, Meixia Lin, *Learning the Hub Graphical Lasso Model
  with the Structured Sparsity via an Efficient Algorithm*, arXiv:2308.08852 (2023) (source
  licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

section GoldenRatioAlgebra

private lemma goldenRatio_quad_factor (τ : ℝ) :
    τ ^ 2 - τ - 1 = (τ - (1 + Real.sqrt 5) / 2) * (τ - (1 - Real.sqrt 5) / 2) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf; linarith

/-- The golden-ratio ADMM step-length threshold `(1 + √5) / 2` strictly exceeds `1`. -/
theorem one_lt_goldenRatioStep : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

/-- The golden-ratio ADMM step-length threshold `(1 + √5) / 2` is strictly less than `2`. -/
theorem goldenRatioStep_lt_two : (1 + Real.sqrt 5) / 2 < (2 : ℝ) := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

/-- Among positive step lengths `τ > 0`, `(1 + √5) / 2` is the unique root of
`τ ^ 2 - τ - 1 = 0`. -/
theorem goldenRatio_quad_eq_zero_iff {τ : ℝ} (hτ0 : 0 < τ) :
    τ ^ 2 - τ - 1 = 0 ↔ τ = (1 + Real.sqrt 5) / 2 := by
  have hpos : 0 < τ - (1 - Real.sqrt 5) / 2 := by linarith [one_lt_goldenRatioStep]
  rw [goldenRatio_quad_factor, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ Or.inl (by linarith)⟩

/-- For `τ > 0`, `τ ^ 2 - τ - 1 < 0` holds if and only if `τ < (1 + √5) / 2`. -/
theorem goldenRatio_quad_neg_iff {τ : ℝ} (hτ0 : 0 < τ) :
    τ ^ 2 - τ - 1 < 0 ↔ τ < (1 + Real.sqrt 5) / 2 := by
  have hpos : 0 < τ - (1 - Real.sqrt 5) / 2 := by linarith [one_lt_goldenRatioStep]
  rw [goldenRatio_quad_factor, mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ by linarith),
    fun h ↦ Or.inr ⟨by linarith, hpos⟩⟩

/-- Sharpness of the golden-ratio threshold: for `τ ≥ (1 + √5) / 2`, no `γ > 0` satisfies both
`(τ - 1) * γ < 2 - τ` and `τ - 1 < γ`. -/
theorem goldenRatio_lyapunov_barrier_sharpness {τ : ℝ} (hτ : (1 + Real.sqrt 5) / 2 ≤ τ) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ (τ - 1) * γ < 2 - τ ∧ τ - 1 < γ := by
  have h1 : 1 < τ := lt_of_lt_of_le one_lt_goldenRatioStep hτ
  have hquad : 0 ≤ τ ^ 2 - τ - 1 := by
    by_contra hneg; push Not at hneg; linarith [(goldenRatio_quad_neg_iff (by linarith)).mp hneg]
  rintro ⟨γ, _, hγ1, hγ2⟩; nlinarith [mul_lt_mul_of_pos_left hγ2 (sub_pos.mpr h1)]

end GoldenRatioAlgebra

section NormHelpers

private lemma two_inner_le_inv_mul_norm_sq_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} {γ : ℝ} (hγ : 0 < γ) :
    2 * ⟪u, v⟫ ≤ (1 / γ) * ‖u‖ ^ 2 + γ * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖u - γ • v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  have hdiv := div_nonneg hsq hγ.le
  have heq : (‖u‖ ^ 2 - 2 * (γ * ⟪u, v⟫) + γ ^ 2 * ‖v‖ ^ 2) / γ =
      (1 / γ) * ‖u‖ ^ 2 + γ * ‖v‖ ^ 2 - 2 * ⟪u, v⟫ := by field_simp [hγ.ne']; ring
  linarith

private lemma norm_le_of_sub_norm_le {E : Type*} [SeminormedAddCommGroup E] (u u₀ : E) {C : ℝ}
    (h : ‖u - u₀‖ ≤ C) : ‖u‖ ≤ ‖u₀‖ + C := by
  have htri := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at htri; linarith

private lemma norm_le_of_mul_sq_le {E : Type*} [SeminormedAddCommGroup E] {v : E} {c C : ℝ}
    (hc : 0 < c) (h : c * ‖v‖ ^ 2 ≤ C) : ‖v‖ ≤ C / c + 1 := by
  have hsq : ‖v‖ ^ 2 ≤ C / c := (le_div_iff₀ hc).mpr (by linarith)
  nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg ‖v‖]

private lemma tendsto_zero_of_mul_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] {v : ℕ → E}
    {M : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hle : ∀ k, c * ‖v k‖ ^ 2 ≤ M k)
    (hM : Tendsto M atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) := by
  have hbd : ∀ k, ‖v k‖ ^ 2 ≤ M k / c := fun k ↦ (le_div_iff₀ hc).mpr (by linarith [hle k])
  have hsq := squeeze_zero (fun _ ↦ sq_nonneg _) hbd (by simpa [zero_div] using hM.div_const c)
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at hrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hrt

private lemma tendsto_zero_of_antitone_subseq {M : ℕ → ℝ} (h0 : ∀ k, 0 ≤ M k) (hanti : Antitone M)
    {φ : ℕ → ℕ} (hsub : Tendsto (fun n ↦ M (φ n)) atTop (𝓝 0)) : Tendsto M atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hsub ε hε; refine ⟨φ N, fun k hk ↦ ?_⟩
  have hd := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 _)] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k)]; exact lt_of_le_of_lt (hanti hk) hd

private lemma exists_norm_sub_le_and_tendsto {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : E →L[ℝ] W} (hL : Function.Injective L) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ u v : E, ‖u - v‖ ≤ K * ‖L (u - v)‖) ∧
      ∀ {u : ℕ → E} {uBar : E},
        Tendsto (fun k ↦ L (u (k + 1) - uBar)) atTop (𝓝 0) → Tendsto u atTop (𝓝 uBar) := by
  obtain ⟨KL, _, hKL⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
  have hbd : ∀ u v : E, ‖u - v‖ ≤ (KL : ℝ) * ‖L (u - v)‖ := fun u v ↦ by
    simpa [dist_eq_norm, map_sub] using hKL.le_mul_dist u v
  refine ⟨KL, NNReal.coe_nonneg KL, hbd, fun {u uBar} hlim ↦ ?_⟩
  have hd : Tendsto (fun k ↦ u (k + 1) - uBar) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ hbd (u (k + 1)) uBar) (by simpa using hlim.norm.const_mul (KL : ℝ))
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa using hd.add (tendsto_const_nhds (x := uBar)))

end NormHelpers

section HilbertSpaces

variable {Y Z W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- KKT optimality conditions at `(yBar, zBar, xBar)` for `min_{A y + B z = c} f(y) + g(z)`
under augmented Lagrangian sign `-⟪x, A y + B z - c⟫`. -/
def IsTwoBlockAdmmKKT (f : Y → EReal) (g : Z → EReal) (A : Y →L[ℝ] W) (B : Z →L[ℝ] W)
    (c : W) (yBar : Y) (zBar : Z) (xBar : W) : Prop :=
  f yBar ≠ ⊤ ∧ f yBar ≠ ⊥ ∧ g zBar ≠ ⊤ ∧ g zBar ≠ ⊥ ∧
    A.adjoint xBar ∈ TauCeti.subdifferential (innerₗ Y) f yBar ∧
    B.adjoint xBar ∈ TauCeti.subdifferential (innerₗ Z) g zBar ∧ A yBar + B zBar = c

/-- Unfolding characterization of `IsTwoBlockAdmmKKT`. -/
theorem isTwoBlockAdmmKKT_def (f : Y → EReal) (g : Z → EReal) (A : Y →L[ℝ] W) (B : Z →L[ℝ] W)
    (c : W) (yBar : Y) (zBar : Z) (xBar : W) : IsTwoBlockAdmmKKT f g A B c yBar zBar xBar ↔
      f yBar ≠ ⊤ ∧ f yBar ≠ ⊥ ∧ g zBar ≠ ⊤ ∧ g zBar ≠ ⊥ ∧
        A.adjoint xBar ∈ TauCeti.subdifferential (innerₗ Y) f yBar ∧
        B.adjoint xBar ∈ TauCeti.subdifferential (innerₗ Z) g zBar ∧ A yBar + B zBar = c := Iff.rfl

/-- Simp characterization of `IsTwoBlockAdmmKKT`. -/
@[simp, grind =]
theorem isTwoBlockAdmmKKT_iff {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W} {B : Z →L[ℝ] W}
    {c : W} {yBar : Y} {zBar : Z} {xBar : W} : IsTwoBlockAdmmKKT f g A B c yBar zBar xBar ↔
      f yBar ≠ ⊤ ∧ f yBar ≠ ⊥ ∧ g zBar ≠ ⊤ ∧ g zBar ≠ ⊥ ∧
        A.adjoint xBar ∈ TauCeti.subdifferential (innerₗ Y) f yBar ∧
        B.adjoint xBar ∈ TauCeti.subdifferential (innerₗ Z) g zBar ∧ A yBar + B zBar = c := Iff.rfl

/-- Every KKT triple `(yBar, zBar, xBar)` satisfies `f yBar + g zBar ≤ f y + g z` whenever
`A y + B z = c`. -/
theorem le_add_of_isTwoBlockAdmmKKT {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W}
    {B : Z →L[ℝ] W} {c : W} {yBar y : Y} {zBar z : Z} {xBar : W}
    (hkkt : IsTwoBlockAdmmKKT f g A B c yBar zBar xBar) (hfeas : A y + B z = c) :
    f yBar + g zBar ≤ f y + g z := by
  rcases hkkt with ⟨hy_top, hy_bot, hz_top, hz_bot, hsub_y, hsub_z, hfeas_bar⟩
  have hfy_bot := TauCeti.apply_ne_bot_of_mem_subdifferential _ hsub_y y
  have hgz_bot := TauCeti.apply_ne_bot_of_mem_subdifferential _ hsub_z z
  by_cases hfy_top : f y = ⊤; · rw [hfy_top, EReal.top_add_of_ne_bot hgz_bot]; exact le_top
  by_cases hgz_top : g z = ⊤; · rw [hgz_top, EReal.add_top_of_ne_bot hfy_bot]; exact le_top
  have hy_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hsub_y hfy_top
  have hz_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hsub_z hgz_top
  rw [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right] at hy_ineq hz_ineq
  have hzero : ⟪A (y - yBar), xBar⟫ + ⟪B (z - zBar), xBar⟫ = 0 := by
    rw [← inner_add_left, map_sub, map_sub,
      show A y - A yBar + (B z - B zBar) = (A y + B z) - (A yBar + B zBar) by abel,
      hfeas, hfeas_bar, sub_self, inner_zero_left]
  rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hz_top hz_bot,
    ← EReal.coe_toReal hfy_top hfy_bot, ← EReal.coe_toReal hgz_top hgz_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- Global optimality (`IsMinOn`) of `(yBar, zBar)` over `{p : Y × Z | A p.1 + B p.2 = c}`. -/
theorem isMinOn_of_isTwoBlockAdmmKKT {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W}
    {B : Z →L[ℝ] W} {c : W} {yBar : Y} {zBar : Z} {xBar : W}
    (hkkt : IsTwoBlockAdmmKKT f g A B c yBar zBar xBar) :
    IsMinOn (fun p : Y × Z ↦ f p.1 + g p.2) {p : Y × Z | A p.1 + B p.2 = c} (yBar, zBar) :=
  fun _ hp ↦ le_add_of_isTwoBlockAdmmKKT hkkt hp

/-- Subdifferential iterate predicate for two-block ADMM with penalty `σ` and step length `τ`. -/
def IsTwoBlockAdmmSeq (f : Y → EReal) (g : Z → EReal) (A : Y →L[ℝ] W) (B : Z →L[ℝ] W)
    (c : W) (σ τ : ℝ) (y : ℕ → Y) (z : ℕ → Z) (x : ℕ → W) : Prop :=
  ∀ k : ℕ, f (y (k + 1)) ≠ ⊤ ∧ f (y (k + 1)) ≠ ⊥ ∧ g (z (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊥ ∧
    A.adjoint (x k - σ • (A (y (k + 1)) + B (z k) - c)) ∈
      TauCeti.subdifferential (innerₗ Y) f (y (k + 1)) ∧
    B.adjoint (x k - σ • (A (y (k + 1)) + B (z (k + 1)) - c)) ∈
      TauCeti.subdifferential (innerₗ Z) g (z (k + 1)) ∧
    x (k + 1) = x k - (τ * σ) • (A (y (k + 1)) + B (z (k + 1)) - c)

/-- Unfolding characterization of `IsTwoBlockAdmmSeq`. -/
theorem isTwoBlockAdmmSeq_def (f : Y → EReal) (g : Z → EReal) (A : Y →L[ℝ] W) (B : Z →L[ℝ] W)
    (c : W) (σ τ : ℝ) (y : ℕ → Y) (z : ℕ → Z) (x : ℕ → W) :
    IsTwoBlockAdmmSeq f g A B c σ τ y z x ↔ ∀ k : ℕ,
      f (y (k + 1)) ≠ ⊤ ∧ f (y (k + 1)) ≠ ⊥ ∧ g (z (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊥ ∧
        A.adjoint (x k - σ • (A (y (k + 1)) + B (z k) - c)) ∈
          TauCeti.subdifferential (innerₗ Y) f (y (k + 1)) ∧
        B.adjoint (x k - σ • (A (y (k + 1)) + B (z (k + 1)) - c)) ∈
          TauCeti.subdifferential (innerₗ Z) g (z (k + 1)) ∧
        x (k + 1) = x k - (τ * σ) • (A (y (k + 1)) + B (z (k + 1)) - c) := Iff.rfl

/-- Simp characterization of `IsTwoBlockAdmmSeq`. -/
@[simp, grind =]
theorem isTwoBlockAdmmSeq_iff {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W} {B : Z →L[ℝ] W}
    {c : W} {σ τ : ℝ} {y : ℕ → Y} {z : ℕ → Z} {x : ℕ → W} :
    IsTwoBlockAdmmSeq f g A B c σ τ y z x ↔ ∀ k : ℕ,
      f (y (k + 1)) ≠ ⊤ ∧ f (y (k + 1)) ≠ ⊥ ∧ g (z (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊥ ∧
        A.adjoint (x k - σ • (A (y (k + 1)) + B (z k) - c)) ∈
          TauCeti.subdifferential (innerₗ Y) f (y (k + 1)) ∧
        B.adjoint (x k - σ • (A (y (k + 1)) + B (z (k + 1)) - c)) ∈
          TauCeti.subdifferential (innerₗ Z) g (z (k + 1)) ∧
        x (k + 1) = x k - (τ * σ) • (A (y (k + 1)) + B (z (k + 1)) - c) := Iff.rfl

/-- Qualification-free subproblem stationarity: if `φ` has convex epigraph and `uBar` globally
minimizes `u ↦ φ u + (-⟪x, A u⟫ + (σ / 2) ‖A u + d‖²)` with `φ uBar` finite, then
`A.adjoint (x - σ • (A uBar + d)) ∈ ∂φ(uBar)`. -/
theorem adjoint_mem_subdifferential_of_isMinOn_augLag {φ : Y → EReal}
    (hconv : Convex ℝ {p : Y × ℝ | φ p.1 ≤ p.2}) (A : Y →L[ℝ] W) (d x : W) (σ : ℝ) {uBar : Y}
    (htop : φ uBar ≠ ⊤) (hbot : φ uBar ≠ ⊥)
    (hmin : IsMinOn (fun u : Y ↦ φ u + (((-⟪x, A u⟫ + (σ / 2) * ‖A u + d‖ ^ 2) : ℝ) : EReal))
      univ uBar) :
    A.adjoint (x - σ • (A uBar + d)) ∈ TauCeti.subdifferential (innerₗ Y) φ uBar := by
  rw [TauCeti.mem_subdifferential_iff]; refine ⟨hbot, htop, fun u ↦ ?_⟩
  have hmin_u : φ uBar + (((-⟪x, A uBar⟫ + (σ / 2) * ‖A uBar + d‖ ^ 2) : ℝ) : EReal) ≤
      φ u + (((-⟪x, A u⟫ + (σ / 2) * ‖A u + d‖ ^ 2) : ℝ) : EReal) := hmin (mem_univ u)
  by_cases hu_top : φ u = ⊤; · rw [hu_top]; exact le_top
  have hu_bot : φ u ≠ ⊥ := fun h ↦ by
    rw [h, EReal.bot_add, ← EReal.coe_toReal htop hbot, ← EReal.coe_add] at hmin_u
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hmin_u)
  set r₀ := (φ uBar).toReal; set ru := (φ u).toReal
  have hr₀ : φ uBar = (r₀ : EReal) := (EReal.coe_toReal htop hbot).symm
  have hru : φ u = (ru : EReal) := (EReal.coe_toReal hu_top hu_bot).symm
  rw [hr₀, hru, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlin : ∀ t : ℝ, 0 < t → t < 1 → ⟪u - uBar, A.adjoint (x - σ • (A uBar + d))⟫ ≤
      (ru - r₀) + t * |(σ / 2) * ‖A (u - uBar)‖ ^ 2| := fun t ht0 ht1 ↦ by
    set ut : Y := (1 - t) • uBar + t • u
    have hepi : φ ut ≤ (((1 - t) * r₀ + t * ru : ℝ) : EReal) := by
      simpa [ut] using @hconv (uBar, r₀) (by simp [hr₀]) (u, ru) (by simp [hru])
        (1 - t) t (by linarith) (by linarith) (by ring)
    have hstep : φ uBar + (((-⟪x, A uBar⟫ + (σ / 2) * ‖A uBar + d‖ ^ 2) : ℝ) : EReal) ≤
        (((1 - t) * r₀ + t * ru : ℝ) : EReal) +
          (((-⟪x, A ut⟫ + (σ / 2) * ‖A ut + d‖ ^ 2) : ℝ) : EReal) :=
      (hmin (mem_univ ut)).trans (add_le_add_left hepi _)
    rw [hr₀, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    have hAut : A ut = A uBar + t • A (u - uBar) := by simp [ut, map_sub]; module
    have hnorm : ‖A ut + d‖ ^ 2 = ‖A uBar + d‖ ^ 2 +
        2 * t * ⟪A uBar + d, A (u - uBar)⟫ + t ^ 2 * ‖A (u - uBar)‖ ^ 2 := by
      rw [show A ut + d = (A uBar + d) + t • A (u - uBar) by rw [hAut]; abel,
        norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]; ring
    have hadj : ⟪u - uBar, A.adjoint (x - σ • (A uBar + d))⟫ =
        ⟪x, A (u - uBar)⟫ - σ * ⟪A uBar + d, A (u - uBar)⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, inner_smul_right,
        real_inner_comm x (A (u - uBar)), real_inner_comm (A uBar + d) (A (u - uBar))]
    rw [hnorm, hAut, inner_add_right, inner_smul_right] at hstep
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self ((σ / 2) * ‖A (u - uBar)‖ ^ 2)) (sq_nonneg t)]
  by_contra hlt; push Not at hlt
  set δ := r₀ + ⟪u - uBar, A.adjoint (x - σ • (A uBar + d))⟫ - ru
  set C := |(σ / 2) * ‖A (u - uBar)‖ ^ 2|
  set t₀ := min (1 / 2) (δ / (2 * (C + 1)))
  have ht0 : 0 < t₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hle : t₀ * (2 * (C + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).mp (min_le_right _ _)
  nlinarith [hlin t₀ ht0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num)),
    abs_nonneg ((σ / 2) * ‖A (u - uBar)‖ ^ 2)]

/-- Converse block optimality: when `0 ≤ σ` and `A.adjoint (x - σ • (A uBar + d)) ∈ ∂φ(uBar)`,
`uBar` globally minimizes `u ↦ φ u + (-⟪x, A u⟫ + (σ / 2) ‖A u + d‖²)`. -/
theorem isMinOn_augLag_of_adjoint_mem_subdifferential {φ : Y → EReal} (A : Y →L[ℝ] W) (d x : W)
    {σ : ℝ} (hσ : 0 ≤ σ) {uBar : Y}
    (hsub : A.adjoint (x - σ • (A uBar + d)) ∈ TauCeti.subdifferential (innerₗ Y) φ uBar) :
    IsMinOn (fun u : Y ↦ φ u + (((-⟪x, A u⟫ + (σ / 2) * ‖A u + d‖ ^ 2) : ℝ) : EReal))
      univ uBar := by
  intro u _
  change φ uBar + (((-⟪x, A uBar⟫ + (σ / 2) * ‖A uBar + d‖ ^ 2) : ℝ) : EReal) ≤
    φ u + (((-⟪x, A u⟫ + (σ / 2) * ‖A u + d‖ ^ 2) : ℝ) : EReal)
  have htop := TauCeti.ne_top_of_mem_subdifferential _ hsub
  have hbot := TauCeti.ne_bot_of_mem_subdifferential _ hsub
  have hu_bot := TauCeti.apply_ne_bot_of_mem_subdifferential _ hsub u
  by_cases hu_top : φ u = ⊤
  · rw [hu_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hsub hu_top
  rw [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_right,
    inner_smul_right, real_inner_comm x (A u - A uBar), inner_sub_right,
    real_inner_comm (A uBar + d) (A u - A uBar)] at hineq
  have hnorm : ‖A u + d‖ ^ 2 =
      ‖A uBar + d‖ ^ 2 + 2 * ⟪A uBar + d, A u - A uBar⟫ + ‖A u - A uBar‖ ^ 2 := by
    rw [show A u + d = (A uBar + d) + (A u - A uBar) by abel, norm_add_sq_real]
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hu_top hu_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ σ / 2) (sq_nonneg ‖A u - A uBar‖)]

/-- Sequential global minimization of the `y`- and `z`-block augmented Lagrangians for convex
extended-real objectives `f`, `g` produces a valid `IsTwoBlockAdmmSeq`. -/
theorem isTwoBlockAdmmSeq_of_isMinOn_augLag {f : Y → EReal} {g : Z → EReal}
    (hconv_f : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2}) (hconv_g : Convex ℝ {p : Z × ℝ | g p.1 ≤ p.2})
    (A : Y →L[ℝ] W) (B : Z →L[ℝ] W) (c : W) (σ τ : ℝ) (y : ℕ → Y) (z : ℕ → Z) (x : ℕ → W)
    (hfy : ∀ k, f (y (k + 1)) ≠ ⊤ ∧ f (y (k + 1)) ≠ ⊥)
    (hgz : ∀ k, g (z (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊥)
    (hy_min : ∀ k, IsMinOn
      (fun u : Y ↦ f u + (((-⟪x k, A u⟫ + (σ / 2) * ‖A u + B (z k) - c‖ ^ 2) : ℝ) : EReal))
      univ (y (k + 1)))
    (hz_min : ∀ k, IsMinOn
      (fun v : Z ↦ g v + (((-⟪x k, B v⟫ + (σ / 2) * ‖A (y (k + 1)) + B v - c‖ ^ 2) : ℝ) : EReal))
      univ (z (k + 1)))
    (hx_step : ∀ k, x (k + 1) = x k - (τ * σ) • (A (y (k + 1)) + B (z (k + 1)) - c)) :
    IsTwoBlockAdmmSeq f g A B c σ τ y z x := fun k ↦ by
  refine ⟨(hfy k).1, (hfy k).2, (hgz k).1, (hgz k).2, ?_, ?_, hx_step k⟩
  · simpa [add_sub_assoc] using adjoint_mem_subdifferential_of_isMinOn_augLag hconv_f A
      (B (z k) - c) (x k) σ (hfy k).1 (hfy k).2 (by simpa [add_sub_assoc] using hy_min k)
  · have hc0 : ∀ v : Z, B v + (A (y (k + 1)) - c) = A (y (k + 1)) + B v - c := fun _ ↦ by abel
    simpa [hc0] using adjoint_mem_subdifferential_of_isMinOn_augLag hconv_g B (A (y (k + 1)) - c)
      (x k) σ (hgz k).1 (hgz k).2 (fun v hv ↦ by simpa [hc0] using hz_min k hv)

private lemma base_energy_descent_step {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W}
    {B : Z →L[ℝ] W} {c : W} {σ τ : ℝ} {y : ℕ → Y} {z : ℕ → Z} {x : ℕ → W}
    {yStar : Y} {zStar : Z} {xStar : W} (hσ : 0 < σ) (hτ0 : 0 < τ)
    (hkkt : IsTwoBlockAdmmKKT f g A B c yStar zStar xStar)
    (hseq : IsTwoBlockAdmmSeq f g A B c σ τ y z x) (k : ℕ) :
    let rk := A (y (k + 1)) + B (z (k + 1)) - c; let dz := B (z (k + 1) - z k)
    (2 - τ) * σ * ‖rk‖ ^ 2 + σ * ‖dz‖ ^ 2 - 2 * σ * ⟪rk, dz⟫ ≤
      ((1 / (τ * σ)) * ‖x k - xStar‖ ^ 2 + σ * ‖B (z k - zStar)‖ ^ 2) -
        ((1 / (τ * σ)) * ‖x (k + 1) - xStar‖ ^ 2 + σ * ‖B (z (k + 1) - zStar)‖ ^ 2) := by
  intro rk dz
  rcases hkkt with ⟨_, _, _, _, hsub_yStar, hsub_zStar, hfeas_star⟩
  rcases hseq k with ⟨_, _, _, _, hsub_yk, hsub_zk, hx_next⟩
  set xHat : W := x k - σ • rk
  rw [show x k - σ • (A (y (k + 1)) + B (z k) - c) = xHat + σ • dz by
    simp only [xHat, rk, dz, map_sub]; module] at hsub_yk
  have hmono_y :=
    sub_nonneg.mpr (TauCeti.apply_le_apply_of_mem_subdifferential _ hsub_yStar hsub_yk)
  have hmono_z :=
    sub_nonneg.mpr (TauCeti.apply_le_apply_of_mem_subdifferential _ hsub_zStar hsub_zk)
  rw [innerₗ_apply_apply, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ← inner_sub_right] at hmono_y hmono_z
  rw [show xHat + σ • dz - xStar = (xHat - xStar) + σ • dz by abel,
    inner_add_right, inner_smul_right] at hmono_y
  have hrk_decomp : A (y (k + 1) - yStar) + B (z (k + 1) - zStar) = rk := by
    simp only [rk, map_sub, ← hfeas_star]; abel
  have hsum_mono : 0 ≤ ⟪rk, x k - xStar⟫ - σ * ‖rk‖ ^ 2 + σ * ⟪rk, dz⟫ -
      σ * ⟪B (z (k + 1) - zStar), dz⟫ := by
    have h1 : ⟪A (y (k + 1) - yStar), xHat - xStar⟫ +
        ⟪B (z (k + 1) - zStar), xHat - xStar⟫ + σ * ⟪A (y (k + 1) - yStar), dz⟫ =
        ⟪rk, x k - xStar⟫ - σ * ‖rk‖ ^ 2 + σ * ⟪rk, dz⟫ - σ * ⟪B (z (k + 1) - zStar), dz⟫ := by
      rw [← inner_add_left, hrk_decomp,
        show A (y (k + 1) - yStar) = rk - B (z (k + 1) - zStar) by rw [← hrk_decomp]; abel,
        inner_sub_left rk (B (z (k + 1) - zStar)) dz,
        show xHat - xStar = (x k - xStar) - σ • rk by simp only [xHat]; abel,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    linarith
  have hx_norm_sq : ‖x (k + 1) - xStar‖ ^ 2 =
      ‖x k - xStar‖ ^ 2 - 2 * (τ * σ) * ⟪rk, x k - xStar⟫ + (τ * σ) ^ 2 * ‖rk‖ ^ 2 := by
    rw [show x (k + 1) - xStar = (x k - xStar) - (τ * σ) • rk by simp only [hx_next, rk]; abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (x k - xStar) rk]; ring
  have hx_polar : 2 * ⟪rk, x k - xStar⟫ =
      (1 / (τ * σ)) * (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) + (τ * σ) * ‖rk‖ ^ 2 := by
    field_simp [(mul_pos hτ0 hσ).ne']; linarith
  have hBz_norm_sq : ‖B (z k - zStar)‖ ^ 2 =
      ‖B (z (k + 1) - zStar)‖ ^ 2 - 2 * ⟪B (z (k + 1) - zStar), dz⟫ + ‖dz‖ ^ 2 := by
    rw [show B (z k - zStar) = B (z (k + 1) - zStar) - dz by
      simp only [dz, ← map_sub]; congr 1; abel, norm_sub_sq_real]
  nlinarith

private lemma cross_inner_step_bound {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W}
    {B : Z →L[ℝ] W} {c : W} {σ τ : ℝ} {y : ℕ → Y} {z : ℕ → Z} {x : ℕ → W}
    (hseq : IsTwoBlockAdmmSeq f g A B c σ τ y z x) (k : ℕ) :
    let rk := A (y (k + 1)) + B (z (k + 1)) - c; let rk1 := A (y (k + 2)) + B (z (k + 2)) - c
    let dz1 := B (z (k + 2) - z (k + 1))
    2 * (τ - 1) * σ * ⟪rk, dz1⟫ ≤ -2 * σ * ⟪rk1, dz1⟫ := by
  intro rk rk1 dz1
  rcases hseq k with ⟨_, _, _, _, _, hsub_zk, hx_k1⟩
  rcases hseq (k + 1) with ⟨_, _, _, _, _, hsub_zk1, _⟩
  have hmono := sub_nonneg.mpr (TauCeti.apply_le_apply_of_mem_subdifferential _ hsub_zk hsub_zk1)
  rw [innerₗ_apply_apply, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ← inner_sub_right,
    show (x (k + 1) - σ • rk1) - (x k - σ • rk) = ((1 - τ) * σ) • rk - σ • rk1 by
      simp only [hx_k1, rk]; module,
    inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_comm rk dz1, real_inner_comm rk1 dz1] at hmono; linarith

/-- Golden-ratio Lyapunov descent on Hilbert spaces: for `σ > 0` and `0 < τ < (1 + √5) / 2`,
there exist `μ ≥ 0`, `c₁ > 0`, `c₂ > 0` depending only on `τ` such that
`Φ_k = (1 / (τ * σ)) ‖x_{k+1} - xStar‖² + σ ‖B (z_{k+1} - zStar)‖² + μ σ ‖r_{k+1}‖²` decreases
by at least `c₁ σ ‖r_{k+2}‖² + c₂ σ ‖B (z_{k+2} - z_{k+1})‖²`. -/
theorem exists_lyapunov_descent_of_isTwoBlockAdmmSeq {σ τ : ℝ} (hσ : 0 < σ) (hτ0 : 0 < τ)
    (hτ_gold : τ < (1 + Real.sqrt 5) / 2) :
    ∃ μ c₁ c₂ : ℝ, 0 ≤ μ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W} {B : Z →L[ℝ] W} {c : W}
        {y : ℕ → Y} {z : ℕ → Z} {x : ℕ → W} {yStar : Y} {zStar : Z} {xStar : W},
        IsTwoBlockAdmmKKT f g A B c yStar zStar xStar →
        IsTwoBlockAdmmSeq f g A B c σ τ y z x → ∀ k : ℕ,
          let rk := A (y (k + 1)) + B (z (k + 1)) - c
          let rk1 := A (y (k + 2)) + B (z (k + 2)) - c; let dz1 := B (z (k + 2) - z (k + 1))
          c₁ * σ * ‖rk1‖ ^ 2 + c₂ * σ * ‖dz1‖ ^ 2 ≤
            ((1 / (τ * σ)) * ‖x (k + 1) - xStar‖ ^ 2 + σ * ‖B (z (k + 1) - zStar)‖ ^ 2 +
                μ * σ * ‖rk‖ ^ 2) -
              ((1 / (τ * σ)) * ‖x (k + 2) - xStar‖ ^ 2 + σ * ‖B (z (k + 2) - zStar)‖ ^ 2 +
                μ * σ * ‖rk1‖ ^ 2) := by
  rcases le_or_gt τ 1 with hτ_le1 | hτ_gt1
  · refine ⟨1 - τ, 1, τ, sub_nonneg.mpr hτ_le1, zero_lt_one, hτ0, ?_⟩
    intro f g A B c y z x yStar zStar xStar hkkt hseq k rk rk1 dz1
    have hbase := base_energy_descent_step hσ hτ0 hkkt hseq (k + 1)
    have hcross := cross_inner_step_bound hseq k
    have hyoung := two_inner_le_inv_mul_norm_sq_add (u := dz1) (v := rk) zero_lt_one
    rw [real_inner_comm rk dz1] at hyoung
    have hm := mul_le_mul_of_nonneg_left hyoung (mul_nonneg (sub_nonneg.mpr hτ_le1) hσ.le)
    dsimp at hbase hcross ⊢; nlinarith
  · have hτ_lt2 : τ < 2 := lt_trans hτ_gold goldenRatioStep_lt_two
    have hτ1 : 0 < τ - 1 := by linarith
    have hgap : τ - 1 < (2 - τ) / (τ - 1) := by
      rw [lt_div_iff₀ hτ1]; nlinarith [(goldenRatio_quad_neg_iff hτ0).mpr hτ_gold]
    set γ : ℝ := ((τ - 1) + (2 - τ) / (τ - 1)) / 2
    have hγ_gt : τ - 1 < γ := by dsimp [γ]; linarith
    have hγ_lt : γ < (2 - τ) / (τ - 1) := by dsimp [γ]; linarith
    have hγ_pos : 0 < γ := lt_trans hτ1 hγ_gt; set μ : ℝ := (τ - 1) * γ
    have hc₁ : 0 < (2 - τ) - μ := by have hm := (lt_div_iff₀ hτ1).mp hγ_lt; dsimp [μ]; linarith
    have hc₂ : 0 < 1 - (τ - 1) / γ := by have hd := (div_lt_one hγ_pos).mpr hγ_gt; linarith
    refine ⟨μ, (2 - τ) - μ, 1 - (τ - 1) / γ, mul_nonneg hτ1.le hγ_pos.le, hc₁, hc₂, ?_⟩
    intro f g A B c y z x yStar zStar xStar hkkt hseq k rk rk1 dz1
    have hbase := base_energy_descent_step hσ hτ0 hkkt hseq (k + 1)
    have hcross := cross_inner_step_bound hseq k
    have hyoung := two_inner_le_inv_mul_norm_sq_add (u := -dz1) (v := rk) hγ_pos
    rw [inner_neg_left, norm_neg, real_inner_comm rk dz1] at hyoung
    have hm := mul_le_mul_of_nonneg_left hyoung (mul_pos hτ1 hσ).le
    have heq : ((τ - 1) * σ) * ((1 / γ) * ‖dz1‖ ^ 2 + γ * ‖rk‖ ^ 2) =
        μ * σ * ‖rk‖ ^ 2 + ((τ - 1) / γ) * σ * ‖dz1‖ ^ 2 := by dsimp [μ]; ring
    dsimp at hbase hcross ⊢; linarith

/-- Asymptotic primal and dual residual vanishing on general Hilbert spaces for `σ > 0` and
`0 < τ < (1 + √5) / 2` whenever a KKT point exists. -/
theorem tendsto_residual_of_isTwoBlockAdmmSeq {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W}
    {B : Z →L[ℝ] W} {c : W} {σ τ : ℝ} {y : ℕ → Y} {z : ℕ → Z} {x : ℕ → W}
    (hσ : 0 < σ) (hτ0 : 0 < τ) (hτ_gold : τ < (1 + Real.sqrt 5) / 2)
    (hkkt : ∃ y₀ z₀ x₀, IsTwoBlockAdmmKKT f g A B c y₀ z₀ x₀)
    (hseq : IsTwoBlockAdmmSeq f g A B c σ τ y z x) :
    Tendsto (fun k ↦ A (y (k + 1)) + B (z (k + 1)) - c) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B (z (k + 1) - z k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
  rcases hkkt with ⟨y₀, z₀, x₀, hkkt₀⟩
  obtain ⟨μ, c₁, c₂, hμ, hc₁, hc₂, hdesc⟩ :=
    exists_lyapunov_descent_of_isTwoBlockAdmmSeq (Y := Y) (Z := Z) (W := W) hσ hτ0 hτ_gold
  set r : ℕ → W := fun k ↦ A (y (k + 1)) + B (z (k + 1)) - c
  set dz : ℕ → W := fun k ↦ B (z (k + 1) - z k)
  set M : ℕ → ℝ := fun k ↦
    (1 / (τ * σ)) * ‖x (k + 1) - x₀‖ ^ 2 + σ * ‖B (z (k + 1) - z₀)‖ ^ 2 + μ * σ * ‖r k‖ ^ 2
  set D : ℕ → ℝ := fun k ↦ c₁ * σ * ‖r (k + 1)‖ ^ 2 + c₂ * σ * ‖dz (k + 1)‖ ^ 2
  have hsum_le : ∀ N, ∑ k ∈ Finset.range N, D k ≤ M 0 := fun N ↦ by
    have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hdesc hkkt₀ hseq k
    rw [Finset.sum_range_sub'] at hle; linarith [show 0 ≤ M N by dsimp [M]; positivity]
  have hD_zero : Tendsto D atTop (𝓝 0) :=
    (summable_of_sum_range_le (fun _ ↦ by dsimp [D]; positivity) hsum_le).tendsto_atTop_zero
  have hr_zero : Tendsto r atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_zero_of_mul_norm_sq_le (mul_pos hc₁ hσ)
      (fun _ ↦ le_add_of_nonneg_right (by positivity)) hD_zero
  have hdz_zero : Tendsto dz atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_zero_of_mul_norm_sq_le (mul_pos hc₂ hσ)
      (fun _ ↦ le_add_of_nonneg_left (by positivity)) hD_zero
  have hdx_eq : (fun k ↦ x (k + 1) - x k) = fun k ↦ -(τ * σ) • r k := by
    ext k; rw [(hseq k).2.2.2.2.2.2]; simp only [r]; module
  exact ⟨hr_zero, hdz_zero, hdx_eq ▸ by simpa using hr_zero.const_smul (-(τ * σ))⟩


private lemma mem_subdifferential_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hproper : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) {u : ℕ → H} {uBar : H} (hu : Tendsto u atTop (𝓝 uBar))
    {ξ : ℕ → H} {ξBar : H} (hξ : Tendsto ξ atTop (𝓝 ξBar))
    (hmem : ∀ n, ξ n ∈ TauCeti.subdifferential (innerₗ H) φ (u n)) :
    ξBar ∈ TauCeti.subdifferential (innerₗ H) φ uBar := by
  have hub_bot := hproper.ne_bot uBar
  have heps : ∀ w : H, φ w ≠ ⊤ → ∀ ε : ℝ, 0 < ε →
      φ uBar ≤ (((φ w).toReal - ⟪w - uBar, ξBar⟫ + ε : ℝ) : EReal) := fun w hw_top ε hε ↦ by
    have hev : ∀ᶠ n in atTop,
        u n ∈ φ ⁻¹' Iic (((φ w).toReal - ⟪w - uBar, ξBar⟫ + ε : ℝ) : EReal) := by
      filter_upwards [((tendsto_const_nhds.sub hu).inner hξ).eventually
        (Ioi_mem_nhds (by linarith : ⟪w - uBar, ξBar⟫ - ε < ⟪w - uBar, ξBar⟫))] with n hn
      have hsub_n := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ (hmem n) hw_top
      rw [innerₗ_apply_apply] at hsub_n; change φ (u n) ≤ _
      rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential _ (hmem n))
        (TauCeti.ne_bot_of_mem_subdifferential _ (hmem n)), EReal.coe_le_coe_iff]; linarith
    exact (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc _).mem_of_tendsto hu hev
  obtain ⟨w₀, hw₀_top⟩ := hproper.exists_ne_top
  have hub_top : φ uBar ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top _ (top_le_iff.mp (htop ▸ heps w₀ hw₀_top 1 zero_lt_one))
  rw [TauCeti.mem_subdifferential_iff]; refine ⟨hub_bot, hub_top, fun w ↦ ?_⟩
  by_cases hw_top : φ w = ⊤
  · rw [hw_top]; exact le_top
  set rBar := (φ uBar).toReal; set rw := (φ w).toReal
  have hrBar : φ uBar = (rBar : EReal) := (EReal.coe_toReal hub_top hub_bot).symm
  rw [hrBar, ← EReal.coe_toReal hw_top (hproper.ne_bot w), innerₗ_apply_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  by_contra hlt; push Not at hlt
  have hhalf := heps w hw_top ((rBar + ⟪w - uBar, ξBar⟫ - rw) / 2) (by linarith)
  rw [hrBar, EReal.coe_le_coe_iff] at hhalf; linarith

end HilbertSpaces

section FiniteDimensionalConvergence

variable {Y Z W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Global primal–dual iterate convergence of two-block ADMM on finite-dimensional real inner
product spaces for proper lower semicontinuous `f`, `g`, injective `A`, `B`, penalty `σ > 0`, and
golden-ratio step length `0 < τ < (1 + √5) / 2`. -/
theorem twoBlockAdmm_convergence {f : Y → EReal} {g : Z → EReal} {A : Y →L[ℝ] W} {B : Z →L[ℝ] W}
    {c : W} {σ τ : ℝ} {y : ℕ → Y} {z : ℕ → Z} {x : ℕ → W}
    (hproper_f : TauCeti.IsProper f) (hlsc_f : LowerSemicontinuous f)
    (hproper_g : TauCeti.IsProper g) (hlsc_g : LowerSemicontinuous g)
    (hA : Function.Injective A) (hB : Function.Injective B)
    (hσ : 0 < σ) (hτ0 : 0 < τ) (hτ_gold : τ < (1 + Real.sqrt 5) / 2)
    (hkkt : ∃ y₀ z₀ x₀, IsTwoBlockAdmmKKT f g A B c y₀ z₀ x₀)
    (hseq : IsTwoBlockAdmmSeq f g A B c σ τ y z x) :
    ∃ yBar zBar xBar, IsTwoBlockAdmmKKT f g A B c yBar zBar xBar ∧
      Tendsto y atTop (𝓝 yBar) ∧ Tendsto z atTop (𝓝 zBar) ∧ Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨KA, hKA0, hA_bd, hA_tend⟩ := exists_norm_sub_le_and_tendsto hA
  obtain ⟨KB, hKB0, hB_bd, hB_tend⟩ := exists_norm_sub_le_and_tendsto hB
  obtain ⟨hr_zero, hdz_zero, hdx_zero⟩ :=
    tendsto_residual_of_isTwoBlockAdmmSeq hσ hτ0 hτ_gold hkkt hseq
  rcases hkkt with ⟨y₀, z₀, x₀, hkkt₀⟩
  obtain ⟨μ, c₁, c₂, hμ, hc₁, hc₂, hdesc⟩ :=
    exists_lyapunov_descent_of_isTwoBlockAdmmSeq (Y := Y) (Z := Z) (W := W) hσ hτ0 hτ_gold
  set r : ℕ → W := fun k ↦ A (y (k + 1)) + B (z (k + 1)) - c
  set M : Z → W → ℕ → ℝ := fun zS xS k ↦
    (1 / (τ * σ)) * ‖x (k + 1) - xS‖ ^ 2 + σ * ‖B (z (k + 1) - zS)‖ ^ 2 + μ * σ * ‖r k‖ ^ 2
  have hM_nn : ∀ zS xS k, 0 ≤ M zS xS k := fun _ _ _ ↦ by dsimp [M]; positivity
  have hM_anti : ∀ {yS zS xS}, IsTwoBlockAdmmKKT f g A B c yS zS xS → Antitone (M zS xS) :=
    fun hk ↦ antitone_nat_of_succ_le fun k ↦ by
      have hd := hdesc hk hseq k
      linarith [show 0 ≤ c₁ * σ * ‖r (k + 1)‖ ^ 2 + c₂ * σ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 by
        positivity]
  have hM₀_le : ∀ k, M z₀ x₀ k ≤ M z₀ x₀ 0 := fun k ↦ hM_anti hkkt₀ (Nat.zero_le k)
  have hτσ_pos : 0 < τ * σ := mul_pos hτ0 hσ; have hc₁σ_pos : 0 < c₁ * σ := mul_pos hc₁ hσ
  set Rx : ℝ := ‖x₀‖ + (M z₀ x₀ 0 / (1 / (τ * σ)) + 1); set RBz : ℝ := M z₀ x₀ 0 / σ + 1
  set Rz : ℝ := ‖z₀‖ + KB * RBz; set Rr : ℝ := max ‖r 0‖ (M z₀ x₀ 0 / (c₁ * σ) + 1)
  set Ry : ℝ := ‖y₀‖ + KA * (Rr + RBz)
  have hx_bdd : ∀ k, ‖x (k + 1)‖ ≤ Rx := fun k ↦ norm_le_of_sub_norm_le _ _ <|
    norm_le_of_mul_sq_le (one_div_pos.mpr hτσ_pos) <| by
      have hk := hM₀_le k; dsimp [M] at hk
      linarith [mul_nonneg hσ.le (sq_nonneg ‖B (z (k + 1) - z₀)‖),
        mul_nonneg (mul_nonneg hμ hσ.le) (sq_nonneg ‖r k‖)]
  have hBz_bdd : ∀ k, ‖B (z (k + 1) - z₀)‖ ≤ RBz := fun k ↦ norm_le_of_mul_sq_le hσ <| by
    have hk := hM₀_le k; dsimp [M] at hk
    linarith [mul_nonneg (one_div_nonneg.mpr hτσ_pos.le) (sq_nonneg ‖x (k + 1) - x₀‖),
      mul_nonneg (mul_nonneg hμ hσ.le) (sq_nonneg ‖r k‖)]
  have hz_bdd : ∀ k, ‖z (k + 1)‖ ≤ Rz := fun k ↦
    norm_le_of_sub_norm_le _ _ <| (hB_bd _ _).trans (mul_le_mul_of_nonneg_left (hBz_bdd k) hKB0)
  have hr_bdd : ∀ k, ‖r k‖ ≤ Rr := by
    rintro (_ | k); · exact le_max_left _ _
    refine (norm_le_of_mul_sq_le hc₁σ_pos ?_).trans (le_max_right _ _)
    have hd := hdesc hkkt₀ hseq k; dsimp [r, M] at hd ⊢
    linarith [hM₀_le k, hM_nn z₀ x₀ (k + 1),
      show 0 ≤ c₂ * σ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 by positivity]
  have hy_bdd : ∀ k, ‖y (k + 1)‖ ≤ Ry := fun k ↦ by
    have hAy : A (y (k + 1) - y₀) = r k - B (z (k + 1) - z₀) := by
      simp only [r, map_sub, ← hkkt₀.2.2.2.2.2.2]; abel
    exact norm_le_of_sub_norm_le _ _ <| (hA_bd _ _).trans <| mul_le_mul_of_nonneg_left
      (hAy ▸ (norm_sub_le _ _).trans (add_le_add (hr_bdd k) (hBz_bdd k))) hKA0
  have hball : ∀ k,
      (y (k + 1), z (k + 1), x (k + 1)) ∈ Metric.closedBall (0 : Y × Z × W) (max Ry (max Rz Rx)) :=
    fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
      exact max_le ((hy_bdd k).trans (le_max_left _ _))
        (max_le ((hz_bdd k).trans ((le_max_left _ _).trans (le_max_right _ _)))
          ((hx_bdd k).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨⟨yBar, zBar, xBar⟩, _, φ, hφ, hsub_lim⟩ :=
    (isCompact_closedBall (0 : Y × Z × W) (max Ry (max Rz Rx))).tendsto_subseq hball
  have hy_sub := (continuous_fst.tendsto _).comp hsub_lim
  have hz_sub := ((continuous_fst.comp continuous_snd).tendsto _).comp hsub_lim
  have hx_sub := ((continuous_snd.comp continuous_snd).tendsto _).comp hsub_lim
  have hr_sub : Tendsto (fun n ↦ r (φ n)) atTop (𝓝 0) := hr_zero.comp hφ.tendsto_atTop
  have hdz_sub := hdz_zero.comp hφ.tendsto_atTop
  have hx_prev : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 xBar) := by
    have heq : (fun n ↦ x (φ n)) = fun n ↦ x (φ n + 1) - (x (φ n + 1) - x (φ n)) := by ext n; abel
    exact heq ▸ by simpa using hx_sub.sub (hdx_zero.comp hφ.tendsto_atTop)
  have hfeas_bar : A yBar + B zBar = c := sub_eq_zero.mp <| tendsto_nhds_unique
    ((((A.continuous.tendsto yBar).comp hy_sub).add
      ((B.continuous.tendsto zBar).comp hz_sub)).sub tendsto_const_nhds) hr_sub
  have hsub_z_bar : B.adjoint xBar ∈ TauCeti.subdifferential (innerₗ Z) g zBar :=
    mem_subdifferential_of_tendsto hproper_g hlsc_g hz_sub
      ((B.adjoint.continuous.tendsto xBar).comp
        (by simpa using hx_prev.sub (hr_sub.const_smul σ))) (fun n ↦ (hseq (φ n)).2.2.2.2.2.1)
  have hsub_y_bar : A.adjoint xBar ∈ TauCeti.subdifferential (innerₗ Y) f yBar := by
    have hin_eq : ∀ n, x (φ n) - σ • (A (y (φ n + 1)) + B (z (φ n)) - c) =
        x (φ n) - σ • (r (φ n) - B (z (φ n + 1) - z (φ n))) := fun n ↦ by
      simp only [r, map_sub]; module
    have hξ : Tendsto (fun n ↦ A.adjoint (x (φ n) - σ • (A (y (φ n + 1)) + B (z (φ n)) - c)))
        atTop (𝓝 (A.adjoint xBar)) := by
      simp_rw [hin_eq]; exact (A.adjoint.continuous.tendsto xBar).comp
        (by simpa using hx_prev.sub ((hr_sub.sub hdz_sub).const_smul σ))
    exact mem_subdifferential_of_tendsto hproper_f hlsc_f hy_sub hξ
      (fun n ↦ (hseq (φ n)).2.2.2.2.1)
  have hkkt_bar : IsTwoBlockAdmmKKT f g A B c yBar zBar xBar :=
    ⟨TauCeti.ne_top_of_mem_subdifferential _ hsub_y_bar,
      TauCeti.ne_bot_of_mem_subdifferential _ hsub_y_bar,
      TauCeti.ne_top_of_mem_subdifferential _ hsub_z_bar,
      TauCeti.ne_bot_of_mem_subdifferential _ hsub_z_bar, hsub_y_bar, hsub_z_bar, hfeas_bar⟩
  have hMBar_sub : Tendsto (fun n ↦ M zBar xBar (φ n)) atTop (𝓝 0) := by
    have hx_n : Tendsto (fun n ↦ ‖x (φ n + 1) - xBar‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hx_sub.sub (tendsto_const_nhds (x := xBar))).norm).pow 2
    have hz_n : Tendsto (fun n ↦ ‖B (z (φ n + 1) - zBar)‖ ^ 2) atTop (𝓝 0) := by
      have hBz := ((B.continuous.tendsto zBar).comp hz_sub).sub (tendsto_const_nhds (x := B zBar))
      simpa [map_sub] using hBz.norm.pow 2
    have hr_n : Tendsto (fun n ↦ ‖r (φ n)‖ ^ 2) atTop (𝓝 0) := by
      simpa using hr_sub.norm.pow 2
    simpa [M] using
      ((hx_n.const_mul (1 / (τ * σ))).add (hz_n.const_mul σ)).add (hr_n.const_mul (μ * σ))
  have hMBar_zero : Tendsto (M zBar xBar) atTop (𝓝 0) :=
    tendsto_zero_of_antitone_subseq (hM_nn zBar xBar) (hM_anti hkkt_bar) hMBar_sub
  have hx_diff : Tendsto (fun k ↦ x (k + 1) - xBar) atTop (𝓝 0) :=
    tendsto_zero_of_mul_norm_sq_le (one_div_pos.mpr hτσ_pos) (fun k ↦ by
      dsimp [M]; linarith [mul_nonneg hσ.le (sq_nonneg ‖B (z (k + 1) - zBar)‖),
        mul_nonneg (mul_nonneg hμ hσ.le) (sq_nonneg ‖r k‖)]) hMBar_zero
  have hBz_lim : Tendsto (fun k ↦ B (z (k + 1) - zBar)) atTop (𝓝 0) :=
    tendsto_zero_of_mul_norm_sq_le hσ (fun k ↦ by
      have h1 := mul_nonneg (one_div_nonneg.mpr hτσ_pos.le) (sq_nonneg ‖x (k + 1) - xBar‖)
      dsimp [M]; linarith [mul_nonneg (mul_nonneg hμ hσ.le) (sq_nonneg ‖r k‖)]) hMBar_zero
  have hAy_lim : Tendsto (fun k ↦ A (y (k + 1) - yBar)) atTop (𝓝 0) := by
    have heq : (fun k ↦ A (y (k + 1) - yBar)) = fun k ↦ r k - B (z (k + 1) - zBar) := by
      ext k; simp only [r, map_sub, ← hfeas_bar]; abel
    exact heq ▸ by simpa using hr_zero.sub hBz_lim
  exact ⟨yBar, zBar, xBar, hkkt_bar, hA_tend hAy_lim, hB_tend hBz_lim,
    (tendsto_add_atTop_iff_nat 1).mp
      (by simpa using hx_diff.add (tendsto_const_nhds (x := xBar)))⟩

end FiniteDimensionalConvergence

section Witness

private def witnessState : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, 0)
  | k + 1 =>
    let (_, zk, xk) := witnessState k; let y1 := (xk - zk + 5) / 2; let z1 := (xk - y1 + 5) / 2
    (y1, z1, xk - (3 / 2) * (y1 + z1 - 4))

private lemma mem_subdifferential_shifted_sq (u gVal : ℝ) (hg : gVal = u - 1) :
    gVal ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun w : ℝ ↦ (((w - 1) ^ 2 / 2 : ℝ) : EReal)) u := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro w
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, hg]; nlinarith [sq_nonneg (w - u)]

/-- Non-stationary over-relaxed ADMM convergence witness on `ℝ` at `τ = 3 / 2 ∈ (1, (1 + √5) / 2)`:
minimizing `(y - 1)² / 2 + (z - 1)² / 2` subject to `y + z = 4` from `(0, 0, 0)` with `σ = 1`
moves nontrivially (`y₁ = 5 / 2 ≠ 2`), satisfies `IsTwoBlockAdmmSeq`, and converges to
`(2, 2, 1)`. -/
theorem twoBlockAdmm_overrelaxed_witness :
    let f : ℝ → EReal := fun u ↦ (((u - 1) ^ 2 / 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun v ↦ (((v - 1) ^ 2 / 2 : ℝ) : EReal)
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let B : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < (1 + Real.sqrt 5) / 2 ∧
      ∃ (y z x : ℕ → ℝ), y 0 = 0 ∧ y 1 = 5 / 2 ∧ y 1 ≠ 2 ∧
        IsTwoBlockAdmmSeq f g A B 4 1 (3 / 2) y z x ∧ IsTwoBlockAdmmKKT f g A B 4 2 2 1 ∧
        Tendsto y atTop (𝓝 2) ∧ Tendsto z atTop (𝓝 2) ∧ Tendsto x atTop (𝓝 1) := by
  intro f g A B
  have hτ_gold : (3 / 2 : ℝ) < (1 + Real.sqrt 5) / 2 :=
    (goldenRatio_quad_neg_iff (by norm_num : (0 : ℝ) < 3 / 2)).mp (by norm_num)
  set y : ℕ → ℝ := fun k ↦ (witnessState k).1; set z : ℕ → ℝ := fun k ↦ (witnessState k).2.1
  set x : ℕ → ℝ := fun k ↦ (witnessState k).2.2
  have hadj_id : ∀ w : ℝ, (ContinuousLinearMap.id ℝ ℝ).adjoint w = w := fun w ↦
    ext_inner_left ℝ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.id_apply]
  have hkkt221 : IsTwoBlockAdmmKKT f g A B 4 2 2 1 :=
    ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _,
      (hadj_id 1).symm ▸ mem_subdifferential_shifted_sq 2 1 (by norm_num),
      (hadj_id 1).symm ▸ mem_subdifferential_shifted_sq 2 1 (by norm_num), by norm_num [A, B]⟩
  have hseq : IsTwoBlockAdmmSeq f g A B 4 1 (3 / 2) y z x := fun k ↦ by
    have hyk : y (k + 1) = (x k - z k + 5) / 2 := rfl
    have hzk : z (k + 1) = (x k - y (k + 1) + 5) / 2 := rfl
    have hxk : x (k + 1) = x k - (3 / 2) * (y (k + 1) + z (k + 1) - 4) := rfl
    refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _,
      ?_, ?_, by simp only [A, B, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, hxk]⟩
    · rw [hadj_id]; apply mem_subdifferential_shifted_sq
      simp only [A, B, ContinuousLinearMap.id_apply, one_smul, hyk]; ring
    · rw [hadj_id]; apply mem_subdifferential_shifted_sq
      simp only [A, B, ContinuousLinearMap.id_apply, one_smul, hzk]; ring
  have hproper_f : TauCeti.IsProper f := TauCeti.isProper_coe _
  have hlsc_f : LowerSemicontinuous f := (EReal.continuous_coe_iff.mpr
    (((continuous_id.sub continuous_const).pow 2).div_const 2)).lowerSemicontinuous
  obtain ⟨yBar, zBar, xBar, hkkt_bar, hy_lim, hz_lim, hx_lim⟩ :=
    twoBlockAdmm_convergence hproper_f hlsc_f hproper_f hlsc_f Function.injective_id
      Function.injective_id zero_lt_one (by norm_num) hτ_gold ⟨2, 2, 1, hkkt221⟩ hseq
  have hmin22 := le_add_of_isTwoBlockAdmmKKT hkkt_bar (y := 2) (z := 2) (by norm_num [A, B])
  dsimp [f, g] at hmin22; rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin22
  rcases hkkt_bar with ⟨_, _, _, _, hsub_y, _, hfeas⟩
  have hfeas' : yBar + zBar = 4 := by simpa [A, B] using hfeas
  have hyBar : yBar = 2 := by nlinarith [sq_nonneg (yBar - 2)]
  have hzBar : zBar = 2 := by linarith
  subst hyBar hzBar; rw [hadj_id, TauCeti.mem_subdifferential_coe_iff] at hsub_y
  have hx_conj := hsub_y (xBar + 1)
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hx_conj
  have hxBar : xBar = 1 := by nlinarith [sq_nonneg (xBar - 1)]
  subst hxBar; have hy1_eq : y 1 = 5 / 2 := by norm_num [y, witnessState]
  exact ⟨by norm_num, hτ_gold, y, z, x, rfl, hy1_eq, by rw [hy1_eq]; norm_num,
    hseq, hkkt221, hy_lim, hz_lim, hx_lim⟩

end Witness

end Optimization
