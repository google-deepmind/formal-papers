/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.CoordinateDescent.AcceleratedDescent
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Restarted Accelerated Randomized Coordinate Descent under PL / Quadratic Growth

This module develops monotone-restarted APPROX (`Optimization.monotoneRestartStep`,
`Optimization.restartedApproxIter`) for convex block-Lipschitz-smooth objectives satisfying a
Polyak–Łojasiewicz inequality:

1. **Block-smooth to global-smooth convexity bridge**:
   `Optimization.hasLipschitzGrad_of_hasBlockLipschitzGrad_convex` shows that a convex function
   with `HasBlockLipschitzGrad U L f g` along an orthogonal block family has globally
   `(M * maxBlockLip L)`-Lipschitz gradient, yielding global quadratic growth via
   `Optimization.hasQuadraticGrowthOn_of_isPolyakLojasiewicz_convex`.
2. **One-epoch conditional restart contraction**:
   `Optimization.approx_cond_restart_lyapunov_le` and
   `Optimization.approx_cond_restart_expectation_le`, proving expected contraction by `ζ ∈ (0, 1)`
   whenever the epoch length satisfies `2 M (√((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ k`.
3. **Multi-epoch schedules, fixed-period, and doubling restarts**:
   `Optimization.restartedApproxIter_schedule_expectation_le`,
   `Optimization.restartedApproxIter_fixed_expectation_le`, and
   `Optimization.restartedApproxIter_doubling_expectation_le` (recovering the explicit
   `exp (-4 / ((p + 2) * 2^i * K₀))` per-inner-iteration linear rate without knowing `μ`).
4. **Sharpness counterexample**: `Optimization.exists_approx_restart_short_epoch_failure` gives a
   concrete `EuclideanSpace ℝ (Fin 2)` example showing that an epoch length
   `K < 2 M (√((maxBlockLip L / μ + 1) / ζ) - 1) + 1` need not contract by `ζ`.

## References

* Lionel Tondji, Ion Necoara, Dirk A. Lorenz, *Acceleration and restart for the randomized
  Bregman-Kaczmarz method*, arXiv:2310.17338 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Optimization

section RestartedAPPROX

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

/-- Monotone restart acceptance step: keeps `yCand` iff `f yCand ≤ f y₀`. -/
@[expose]
noncomputable def monotoneRestartStep (f : E → ℝ) (y₀ yCand : E) : E :=
  if f yCand ≤ f y₀ then yCand else y₀

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Defining formula for `Optimization.monotoneRestartStep`. -/
theorem monotoneRestartStep_def (f : E → ℝ) (y₀ yCand : E) :
    monotoneRestartStep f y₀ yCand = if f yCand ≤ f y₀ then yCand else y₀ :=
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Objective value after `monotoneRestartStep` equals `min (f yCand) (f y₀)`. -/
theorem apply_monotoneRestartStep (f : E → ℝ) (y₀ yCand : E) :
    f (monotoneRestartStep f y₀ yCand) = min (f yCand) (f y₀) := by
  dsimp only [monotoneRestartStep]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- A convex function with `L`-block-Lipschitz gradient along an orthogonal block family has
globally `(M * maxBlockLip L)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_of_hasBlockLipschitzGrad_convex [NeZero M]
    {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E}
    (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i) :
    TauCeti.HasLipschitzGrad ((M : ℝ) * maxBlockLip L) f g := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hLmax_pos : 0 < maxBlockLip L := maxBlockLip_pos hL
  let Ltot : ℝ := (M : ℝ) * maxBlockLip L
  have hLtot_pos : 0 < Ltot := mul_pos hM_pos hLmax_pos
  have hquad : ∀ x d : E, f (x + d) - f x - ⟪g x, d⟫_ℝ ≤ (Ltot / 2) * ‖d‖ ^ 2 := by
    intro x d
    let φ : E → ℝ := fun z ↦ f (x + z) - f x - ⟪g x, z⟫_ℝ
    let gφ : E → E := fun z ↦ g (x + z) - g x
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [φ, smul_eq_mul]
      have hx_eq : x + (a • u + b • v) = a • (x + u) + b • (x + v) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      have hf_ab := hf.2 (mem_univ (x + u)) (mem_univ (x + v)) ha hb hab
      simp only [smul_eq_mul] at hf_ab
      rw [hx_eq]
      have hfx : f x = a * f x + b * f x := by rw [← add_mul, hab, one_mul]
      have hin : ⟪g x, a • u + b • v⟫_ℝ = a * ⟪g x, u⟫_ℝ + b * ⟪g x, v⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith
    have hφ_fderiv : ∀ z : E, HasFDerivAt φ (innerSL ℝ (gφ z)) z := fun z ↦ by
      have h1 := (hLip.hasFDerivAt (x + z)).comp z ((hasFDerivAt_id z).const_add x)
      have h2 := (innerSL ℝ (g x)).hasFDerivAt (x := z)
      have h4 := (h1.sub_const (f x)).sub h2
      refine h4.congr_fderiv ?_
      ext v; simp [gφ, innerSL_apply_apply]
    have hφ_Lip : HasBlockLipschitzGrad U L φ gφ := by
      refine ⟨hLip.nonneg, hφ_fderiv, fun i z h ↦ ?_⟩
      rw [← map_sub]
      have hrew : gφ (z + U i h) - gφ z = g (x + z + U i h) - g (x + z) := by
        dsimp only [gφ]; rw [add_assoc]; abel
      rw [hrew, map_sub]
      exact hLip.block_lipschitz i (x + z) h
    have hφ_min : IsMinOn φ Set.univ 0 := isMinOn_univ_iff.mpr fun z ↦ by
      have hsub := hf.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt x) (x + z)
      rw [add_sub_cancel_left] at hsub
      have hφ0 : φ 0 = 0 := by simp [φ]
      dsimp only [φ] at *
      linarith
    have hbd := sub_le_half_weighted_norm_sq_of_hasBlockLipschitzGrad hU hφ_conv hφ_Lip hL 0
      hφ_min d
    simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sub_zero, Real.rpow_one] at hbd
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero] at hbd
    have hW := blockWeightedNormSq_le_mul_norm_sq hU (fun i ↦ le_maxBlockLip L i) d
    have hbd' := hbd.trans (mul_le_mul_of_nonneg_left hW (by positivity))
    dsimp only [φ] at hbd'
    refine hbd'.trans_eq ?_
    dsimp only [Ltot]; ring
  have hcoc : ∀ x y : E, (2 * Ltot)⁻¹ * ‖g x - g y‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ :=
    fun x y ↦ by
      let d : E := Ltot⁻¹ • (g x - g y)
      have h1 := hquad y d
      have h2 := hf.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt x) (y + d)
      have hin : ⟪g x, y + d - x⟫_ℝ - ⟪g y, d⟫_ℝ = ⟪g x, y - x⟫_ℝ + ⟪g x - g y, d⟫_ℝ := by
        rw [show y + d - x = (y - x) + d by abel, inner_add_right, inner_sub_left]; ring
      have hd_in : ⟪g x - g y, d⟫_ℝ = Ltot⁻¹ * ‖g x - g y‖ ^ 2 := by
        dsimp only [d]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hd_norm : (Ltot / 2) * ‖d‖ ^ 2 = (2 * Ltot)⁻¹ * ‖g x - g y‖ ^ 2 := by
        dsimp only [d]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLtot_pos.le), mul_pow]
        field_simp [hLtot_pos.ne']
      have hcoeff : Ltot⁻¹ - (2 * Ltot)⁻¹ = (2 * Ltot)⁻¹ := by
        field_simp [hLtot_pos.ne']; ring
      have hcomb : Ltot⁻¹ * ‖g x - g y‖ ^ 2 - (2 * Ltot)⁻¹ * ‖g x - g y‖ ^ 2 =
          (2 * Ltot)⁻¹ * ‖g x - g y‖ ^ 2 := by
        rw [← sub_mul, hcoeff]
      linarith
  refine ⟨hLtot_pos.le, hLip.hasFDerivAt, fun x y ↦ ?_⟩
  have hxy := hcoc x y
  have hyx := hcoc y x
  rw [norm_sub_rev (g y) (g x)] at hyx
  have hadd : Ltot⁻¹ * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
    have h1 : 2 * ((2 * Ltot)⁻¹ * ‖g x - g y‖ ^ 2) = Ltot⁻¹ * ‖g x - g y‖ ^ 2 := by ring
    have h2 : -(⟪g x, y - x⟫_ℝ + ⟪g y, x - y⟫_ℝ) = ⟪g x - g y, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
    linarith
  have hcs := hadd.trans (real_inner_le_norm (g x - g y) (x - y))
  rcases eq_or_ne (g x - g y) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖g x - g y‖ := norm_pos_iff.mpr hne
    have hdiv : Ltot⁻¹ * ‖g x - g y‖ ≤ ‖x - y‖ := by
      have h' : (Ltot⁻¹ * ‖g x - g y‖) * ‖g x - g y‖ ≤ ‖x - y‖ * ‖g x - g y‖ := by
        nlinarith [sq (‖g x - g y‖)]
      exact le_of_mul_le_mul_right h' hpos
    exact (inv_mul_le_iff₀ hLtot_pos).mp hdiv

/-- **One-epoch conditional restart bound under PL / quadratic growth** (`k ≥ 1`):
`𝔼[f (monotoneRestartStep f y₀ (approxY ... y₀ y₀ ω k)) - fStar] ≤
  tsengTheta M⁻¹ (k - 1) ^ 2 * ((1 - M⁻¹) / (M⁻¹)^2 + maxBlockLip L / (μ * (M⁻¹)^2)) *
    (f y₀ - fStar)`. -/
theorem approx_cond_restart_lyapunov_le [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E}
    {L : Fin M → ℝ} {f : E → ℝ} {g : E → E} {μ fStar : ℝ}
    (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (y₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    let θ₀ : ℝ := (M : ℝ)⁻¹
    ∫ ω, (f (monotoneRestartStep f y₀ (approxY U L g y₀ y₀ ω k)) - fStar) ∂uniformIidMeasure M ≤
      tsengTheta θ₀ (k - 1) ^ 2 *
        ((1 - θ₀) / θ₀ ^ 2 + maxBlockLip L / (μ * θ₀ ^ 2)) * (f y₀ - fStar) := by
  intro θ₀
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hθ₀_pos : 0 < θ₀ := inv_pos.mpr hM_pos
  have hLmax_pos : 0 < maxBlockLip L := maxBlockLip_pos hL
  have hsmooth := hasLipschitzGrad_of_hasBlockLipschitzGrad_convex hU hf hLip hL
  have hLtot_pos : 0 < (M : ℝ) * maxBlockLip L := mul_pos hM_pos hLmax_pos
  have hQG := hasQuadraticGrowthOn_of_isPolyakLojasiewicz_convex hLtot_pos hf hsmooth hpl
  obtain ⟨yStar, -, hyStar_min, hgrowth⟩ := hQG.exists_isMinOn (mem_univ y₀)
  have hyStar_eq : f yStar = fStar := by
    obtain ⟨z0, hz0⟩ := (isPolyakLojasiewicz_infDist_sq_le hLtot_pos hsmooth hpl y₀).1
    exact le_antisymm (hz0 ▸ hyStar_min z0 (mem_univ z0)) (hpl.le_apply yStar)
  rw [hyStar_eq] at hgrowth
  have hnorm_bd : blockWeightedNormSq U L (y₀ - yStar) ≤
      (2 * maxBlockLip L / μ) * (f y₀ - fStar) := by
    have h1 := blockWeightedNormSq_le_mul_norm_sq hU (fun i ↦ le_maxBlockLip L i) (y₀ - yStar)
    have h2 : ‖y₀ - yStar‖ ^ 2 ≤ (2 / μ) * (f y₀ - fStar) := by
      have hμ : 0 < μ := hpl.pos
      have h' : ‖y₀ - yStar‖ ^ 2 ≤ (f y₀ - fStar) / (μ / 2) := (le_div_iff₀ (by positivity)).mpr
        (by linarith)
      exact h'.trans_eq (by field_simp [hμ.ne'])
    calc blockWeightedNormSq U L (y₀ - yStar)
        ≤ maxBlockLip L * ‖y₀ - yStar‖ ^ 2 := h1
      _ ≤ maxBlockLip L * ((2 / μ) * (f y₀ - fStar)) :=
          mul_le_mul_of_nonneg_left h2 hLmax_pos.le
      _ = (2 * maxBlockLip L / μ) * (f y₀ - fStar) := by ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmono_int :
      ∫ ω, (f (monotoneRestartStep f y₀ (approxY U L g y₀ y₀ ω (m + 1))) - fStar)
        ∂uniformIidMeasure M ≤
      ∫ ω, (f (approxY U L g y₀ y₀ ω (m + 1)) - fStar) ∂uniformIidMeasure M := by
    have hint1 : Integrable (fun ω ↦
        f (monotoneRestartStep f y₀ (approxY U L g y₀ y₀ ω (m + 1))) - fStar)
        (uniformIidMeasure M) := by
      have hrew : (fun ω ↦
          f (monotoneRestartStep f y₀ (approxY U L g y₀ y₀ ω (m + 1))) - fStar) =
          fun ω ↦ (fun u ↦ f (monotoneRestartStep f y₀
            (approxIterFin U L g y₀ y₀ (m + 1) u).1) - fStar) (prefixView (m + 1) ω) := by
        ext ω; rw [approxY_eq_approxIterFin]
      rw [hrew, uniformIidMeasure_def, iidSampleMeasure_def]
      exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (m + 1)
        (fun u ↦ f (monotoneRestartStep f y₀ (approxIterFin U L g y₀ y₀ (m + 1) u).1) - fStar)
    have hint2 : Integrable (fun ω ↦ f (approxY U L g y₀ y₀ ω (m + 1)) - fStar)
        (uniformIidMeasure M) := by
      have hrew : (fun ω ↦ f (approxY U L g y₀ y₀ ω (m + 1)) - fStar) =
          fun ω ↦ (fun u ↦ f (approxIterFin U L g y₀ y₀ (m + 1) u).1 - fStar)
            (prefixView (m + 1) ω) := by
        ext ω; rw [approxY_eq_approxIterFin]
      rw [hrew, uniformIidMeasure_def, iidSampleMeasure_def]
      exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (m + 1)
        (fun u ↦ f (approxIterFin U L g y₀ y₀ (m + 1) u).1 - fStar)
    refine integral_mono hint1 hint2 fun ω ↦ ?_
    rw [apply_monotoneRestartStep f]
    exact sub_le_sub_right (min_le_left _ _) fStar
  have hlyap := approx_lyapunov_recurrence hU hf hLip hL y₀ y₀ yStar m
  have hZ_nn : 0 ≤ 1 / (2 * θ₀ ^ 2) *
      ∫ ω, blockWeightedNormSq U L (approxZ U L g y₀ y₀ ω (m + 1) - yStar)
        ∂uniformIidMeasure M :=
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦
      blockWeightedNormSq_nonneg (fun i ↦ (hL i).le) _)
  have h1 : 1 / tsengTheta θ₀ m ^ 2 *
      ∫ ω, (f (approxY U L g y₀ y₀ ω (m + 1)) - fStar) ∂uniformIidMeasure M ≤
      (1 - θ₀) / θ₀ ^ 2 * (f y₀ - fStar) +
        1 / (2 * θ₀ ^ 2) * blockWeightedNormSq U L (y₀ - yStar) := by
    rw [hyStar_eq] at hlyap
    linarith
  have hθm_pos : 0 < tsengTheta θ₀ m := tsengTheta_pos hθ₀_pos m
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (tsengTheta θ₀ m))
  have hcancel : tsengTheta θ₀ m ^ 2 *
      (1 / tsengTheta θ₀ m ^ 2 *
        ∫ ω, (f (approxY U L g y₀ y₀ ω (m + 1)) - fStar) ∂uniformIidMeasure M) =
      ∫ ω, (f (approxY U L g y₀ y₀ ω (m + 1)) - fStar) ∂uniformIidMeasure M := by
    field_simp [hθm_pos.ne']
  rw [hcancel] at h2
  have hrhs_bd : (1 - θ₀) / θ₀ ^ 2 * (f y₀ - fStar) +
      1 / (2 * θ₀ ^ 2) * blockWeightedNormSq U L (y₀ - yStar) ≤
      ((1 - θ₀) / θ₀ ^ 2 + maxBlockLip L / (μ * θ₀ ^ 2)) * (f y₀ - fStar) := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_bd (by positivity : 0 ≤ 1 / (2 * θ₀ ^ 2))
    have hμ : μ ≠ 0 := hpl.pos.ne'
    have hθ₀_ne : θ₀ ≠ 0 := hθ₀_pos.ne'
    have heq : 1 / (2 * θ₀ ^ 2) * ((2 * maxBlockLip L / μ) * (f y₀ - fStar)) =
        (maxBlockLip L / (μ * θ₀ ^ 2)) * (f y₀ - fStar) := by
      field_simp [hμ, hθ₀_ne]
    linarith
  rw [show (m + 1 : ℕ) - 1 = m from Nat.add_sub_cancel m 1]
  exact hmono_int.trans (h2.trans ((mul_le_mul_of_nonneg_left hrhs_bd (sq_nonneg _)).trans_eq
    (by ring)))

/-- **One-epoch conditional restart contraction** (`0 < ζ < 1`): once the epoch length `k`
satisfies `2 * M * (√((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ k`, conditional restarting
contracts expected suboptimality by `ζ`. -/
theorem approx_cond_restart_expectation_le [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E}
    {L : Fin M → ℝ} {f : E → ℝ} {g : E → E} {μ fStar ζ : ℝ}
    (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (y₀ : E) {k : ℕ}
    (hk : 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ k) :
    ∫ ω, (f (monotoneRestartStep f y₀ (approxY U L g y₀ y₀ ω k)) - fStar) ∂uniformIidMeasure M ≤
      ζ * (f y₀ - fStar) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hLmax_pos : 0 < maxBlockLip L := maxBlockLip_pos hL
  have hμ : 0 < μ := hpl.pos
  have hratio_gt : 1 < (maxBlockLip L / μ + 1) / ζ := by
    have h1 : 1 < maxBlockLip L / μ + 1 := by linarith [div_pos hLmax_pos hμ]
    have h2 : maxBlockLip L / μ + 1 < (maxBlockLip L / μ + 1) / ζ := by
      rw [lt_div_iff₀ hζ.1]
      nlinarith [hζ.2]
    linarith
  have hsqrt_gt : 1 < Real.sqrt ((maxBlockLip L / μ + 1) / ζ) :=
    (Real.lt_sqrt (by norm_num)).mpr (by simpa using hratio_gt)
  have hk_real : (1 : ℝ) < k := by
    have hpos : 0 < 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) := by
      positivity
    linarith
  have hk_nat : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk_real
    linarith
  have hbd := approx_cond_restart_lyapunov_le hU hf hLip hL hpl y₀ hk_nat
  let θ₀ : ℝ := (M : ℝ)⁻¹
  have hθ₀_pos : 0 < θ₀ := inv_pos.mpr hM_pos
  have hθ₀_le : θ₀ ≤ 1 := inv_le_one_of_one_le₀ hM_ge1
  have hθ_ub : tsengTheta θ₀ (k - 1) ≤ 2 / (((k - 1 : ℕ) : ℝ) + 2 * (M : ℝ)) := by
    have h := tsengTheta_le_div hθ₀_pos hθ₀_le (k - 1)
    rwa [show 2 / θ₀ = 2 * (M : ℝ) by dsimp only [θ₀]; field_simp [hM_pos.ne']] at h
  have hk_cast : (((k - 1 : ℕ) : ℝ) + 2 * (M : ℝ)) = (k : ℝ) - 1 + 2 * (M : ℝ) := by
    rw [Nat.cast_sub hk_nat, Nat.cast_one]
  rw [hk_cast] at hθ_ub
  have hden_ge : 2 * (M : ℝ) * Real.sqrt ((maxBlockLip L / μ + 1) / ζ) ≤
      (k : ℝ) - 1 + 2 * (M : ℝ) := by
    linarith
  have hden_pos : 0 < 2 * (M : ℝ) * Real.sqrt ((maxBlockLip L / μ + 1) / ζ) := by positivity
  have hθ_le_inv : tsengTheta θ₀ (k - 1) ≤
      1 / ((M : ℝ) * Real.sqrt ((maxBlockLip L / μ + 1) / ζ)) := by
    refine hθ_ub.trans ?_
    have h1 := div_le_div_of_nonneg_left zero_le_two hden_pos hden_ge
    refine h1.trans_eq ?_
    have hne : (M : ℝ) * Real.sqrt ((maxBlockLip L / μ + 1) / ζ) ≠ 0 := by positivity
    field_simp [hM_pos.ne', hne]
  have hθ_sq : tsengTheta θ₀ (k - 1) ^ 2 ≤
      ζ / ((M : ℝ) ^ 2 * (maxBlockLip L / μ + 1)) := by
    have hsq := pow_le_pow_left₀ (tsengTheta_pos hθ₀_pos (k - 1)).le hθ_le_inv 2
    refine hsq.trans_eq ?_
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hne1 : (M : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hM_pos).ne'
    have hne2 : maxBlockLip L / μ + 1 ≠ 0 := by positivity
    field_simp [hne1, hne2, hζ.1.ne']
  have hcoeff_bd : (1 - θ₀) / θ₀ ^ 2 + maxBlockLip L / (μ * θ₀ ^ 2) ≤
      (M : ℝ) ^ 2 * (maxBlockLip L / μ + 1) := by
    have heq : (1 - θ₀) / θ₀ ^ 2 + maxBlockLip L / (μ * θ₀ ^ 2) =
        (M : ℝ) ^ 2 * (maxBlockLip L / μ + (1 - θ₀)) := by
      dsimp only [θ₀]
      field_simp [hM_pos.ne', hμ.ne']
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith [hθ₀_pos]
  have hcoeff_nn : 0 ≤ (1 - θ₀) / θ₀ ^ 2 + maxBlockLip L / (μ * θ₀ ^ 2) := by
    have h1 : 0 ≤ (1 - θ₀) / θ₀ ^ 2 := div_nonneg (sub_nonneg.mpr hθ₀_le) (sq_nonneg _)
    have h2 : 0 ≤ maxBlockLip L / (μ * θ₀ ^ 2) := by positivity
    linarith
  have hprod_le : tsengTheta θ₀ (k - 1) ^ 2 *
      ((1 - θ₀) / θ₀ ^ 2 + maxBlockLip L / (μ * θ₀ ^ 2)) ≤ ζ := by
    have hζ_nn : 0 ≤ ζ / ((M : ℝ) ^ 2 * (maxBlockLip L / μ + 1)) :=
      div_nonneg hζ.1.le (by positivity)
    calc tsengTheta θ₀ (k - 1) ^ 2 *
          ((1 - θ₀) / θ₀ ^ 2 + maxBlockLip L / (μ * θ₀ ^ 2))
        ≤ (ζ / ((M : ℝ) ^ 2 * (maxBlockLip L / μ + 1))) *
            ((M : ℝ) ^ 2 * (maxBlockLip L / μ + 1)) :=
          mul_le_mul hθ_sq hcoeff_bd hcoeff_nn hζ_nn
      _ = ζ := by
          have hne : (M : ℝ) ^ 2 * (maxBlockLip L / μ + 1) ≠ 0 := by positivity
          field_simp [hne]
  exact hbd.trans (mul_le_mul_of_nonneg_right hprod_le (hpl.sub_nonneg y₀))

/-- Cumulative number of inner steps after `r` restart epochs with schedule `K : ℕ → ℕ`. -/
@[expose]
def cumSteps (K : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, K j

/-- Defining formula for `Optimization.cumSteps`. -/
theorem cumSteps_def (K : ℕ → ℕ) (r : ℕ) :
    cumSteps K r = ∑ j ∈ Finset.range r, K j :=
  rfl

/-- Base value `cumSteps K 0 = 0`. -/
@[simp, grind =]
theorem cumSteps_zero (K : ℕ → ℕ) : cumSteps K 0 = 0 := by
  simp [cumSteps]

/-- Recurrence `cumSteps K (r + 1) = cumSteps K r + K r`. -/
@[simp, grind =]
theorem cumSteps_succ (K : ℕ → ℕ) (r : ℕ) :
    cumSteps K (r + 1) = cumSteps K r + K r :=
  Finset.sum_range_succ K r

/-- Multi-epoch monotone-restarted APPROX outer iterate sequence along sample path `ω`. -/
@[expose]
noncomputable def restartedApproxIter (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (f : E → ℝ) (K : ℕ → ℕ) (y₀ : E) (ω : ℕ → Fin M) : ℕ → E
  | 0 => y₀
  | r + 1 =>
    let yPrev := restartedApproxIter U L g f K y₀ ω r
    monotoneRestartStep f yPrev (approxY U L g yPrev yPrev (fun j ↦ ω (cumSteps K r + j)) (K r))

/-- Recursive characterization of `Optimization.restartedApproxIter`. -/
theorem restartedApproxIter_def (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (f : E → ℝ) (K : ℕ → ℕ) (y₀ : E) (ω : ℕ → Fin M) (r : ℕ) :
    restartedApproxIter U L g f K y₀ ω r =
      Nat.casesOn r y₀ fun m ↦
        let yPrev := restartedApproxIter U L g f K y₀ ω m
        monotoneRestartStep f yPrev
          (approxY U L g yPrev yPrev (fun j ↦ ω (cumSteps K m + j)) (K m)) := by
  cases r <;> rfl

/-- Initial outer iterate `restartedApproxIter ... 0 = y₀`. -/
@[simp, grind =]
theorem restartedApproxIter_zero (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (f : E → ℝ) (K : ℕ → ℕ) (y₀ : E) (ω : ℕ → Fin M) :
    restartedApproxIter U L g f K y₀ ω 0 = y₀ :=
  rfl

/-- Successor outer iterate for `restartedApproxIter`. -/
@[simp, grind =]
theorem restartedApproxIter_succ (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (f : E → ℝ) (K : ℕ → ℕ) (y₀ : E) (ω : ℕ → Fin M) (r : ℕ) :
    restartedApproxIter U L g f K y₀ ω (r + 1) =
      let yPrev := restartedApproxIter U L g f K y₀ ω r
      monotoneRestartStep f yPrev
        (approxY U L g yPrev yPrev (fun j ↦ ω (cumSteps K r + j)) (K r)) :=
  rfl

/-- Finite-prefix version of `restartedApproxIter` depending only on
`Fin (cumSteps K r) → Fin M`. -/
@[expose]
noncomputable def restartedApproxIterFin (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ)
    (g : E → E) (f : E → ℝ) (K : ℕ → ℕ) (y₀ : E) :
    ∀ r : ℕ, (Fin (cumSteps K r) → Fin M) → E
  | 0, _ => y₀
  | r + 1, w =>
    let u : Fin (cumSteps K r) → Fin M := fun j ↦
      w (Fin.cast (cumSteps_succ K r).symm (Fin.castAdd (K r) j))
    let v : Fin (K r) → Fin M := fun j ↦
      w (Fin.cast (cumSteps_succ K r).symm (Fin.natAdd (cumSteps K r) j))
    let yPrev := restartedApproxIterFin U L g f K y₀ r u
    monotoneRestartStep f yPrev (approxIterFin U L g yPrev yPrev (K r) v).1

/-- Exact prefix factorization for `restartedApproxIter`. -/
@[simp]
theorem restartedApproxIter_eq_restartedApproxIterFin (U : ∀ i : Fin M, B i →L[ℝ] E)
    (L : Fin M → ℝ) (g : E → E) (f : E → ℝ) (K : ℕ → ℕ) (y₀ : E) (ω : ℕ → Fin M) (r : ℕ) :
    restartedApproxIter U L g f K y₀ ω r =
      restartedApproxIterFin U L g f K y₀ r (prefixView (cumSteps K r) ω) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [restartedApproxIter_succ, restartedApproxIterFin]
    have hu : (fun j : Fin (cumSteps K r) ↦
        prefixView (cumSteps K (r + 1)) ω
          (Fin.cast (cumSteps_succ K r).symm (Fin.castAdd (K r) j))) =
        prefixView (cumSteps K r) ω := by
      ext j; simp [prefixView_apply]
    have hv : (fun j : Fin (K r) ↦
        prefixView (cumSteps K (r + 1)) ω
          (Fin.cast (cumSteps_succ K r).symm (Fin.natAdd (cumSteps K r) j))) =
        prefixView (K r) (fun j ↦ ω (cumSteps K r + j)) := by
      ext j; simp [prefixView_apply]
    dsimp only
    rw [ih, hu, hv, approxY_eq_approxIterFin]

/-- Pathwise monotonicity of `r ↦ f (restartedApproxIter ... ω r)`. -/
theorem antitone_restartedApproxIter_apply (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ)
    (g : E → E) (f : E → ℝ) (K : ℕ → ℕ) (y₀ : E) (ω : ℕ → Fin M) :
    Antitone (fun r ↦ f (restartedApproxIter U L g f K y₀ ω r)) :=
  antitone_nat_of_succ_le fun r ↦ by
    rw [restartedApproxIter_succ, apply_monotoneRestartStep f]
    exact min_le_right _ _

/-- **Schedule linear convergence for restarted APPROX**: if `ζ ∈ (0, 1)` and `c` epochs
in `Finset.range R` satisfy the step threshold `2 M (√((maxBlockLip L / μ + 1)/ζ) - 1) + 1 ≤ K r`,
then `𝔼[f(restartedApproxIter ... ω R) - fStar] ≤ ζ ^ c * (f y₀ - fStar)`. -/
theorem restartedApproxIter_schedule_expectation_le [NeZero M]
    {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E} {μ fStar ζ : ℝ}
    (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (K : ℕ → ℕ) (y₀ : E) (R : ℕ) :
    let good := (Finset.range R).filter
      (fun r ↦ 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ K r)
    ∫ ω, (f (restartedApproxIter U L g f K y₀ ω R) - fStar) ∂uniformIidMeasure M ≤
      ζ ^ good.card * (f y₀ - fStar) := by
  induction R with
  | zero =>
    have h0 : (fun ω ↦ f (restartedApproxIter U L g f K y₀ ω 0) - fStar) = fun _ ↦ f y₀ - fStar :=
      funext fun _ ↦ by rw [restartedApproxIter_zero]
    have hcard0 : ((Finset.range 0).filter
        (fun r ↦ 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ K r)).card =
        0 := by simp
    change ∫ ω, (f (restartedApproxIter U L g f K y₀ ω 0) - fStar) ∂uniformIidMeasure M ≤
      ζ ^ ((Finset.range 0).filter _).card * (f y₀ - fStar)
    rw [h0, hcard0, pow_zero, one_mul, integral_const]
    simp
  | succ R ih =>
    let goodR := (Finset.range R).filter
      (fun r ↦ 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ K r)
    let goodSucc := (Finset.range (R + 1)).filter
      (fun r ↦ 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ K r)
    have hsplit : (fun ω ↦ f (restartedApproxIter U L g f K y₀ ω (R + 1)) - fStar) =
        fun ω ↦ (fun (u : Fin (cumSteps K R) → Fin M) (v : Fin (K R) → Fin M) ↦
          let yPrev := restartedApproxIterFin U L g f K y₀ R u
          f (monotoneRestartStep f yPrev (approxIterFin U L g yPrev yPrev (K R) v).1) - fStar)
          (prefixView (cumSteps K R) ω) (blockView (cumSteps K R) (K R) ω) := by
      ext ω
      rw [restartedApproxIter_succ, restartedApproxIter_eq_restartedApproxIterFin]
      dsimp only
      rw [approxY_eq_approxIterFin]
      rfl
    have htower :
        ∫ ω, (f (restartedApproxIter U L g f K y₀ ω (R + 1)) - fStar) ∂uniformIidMeasure M =
        ∫ ω, (∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
          f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
          ∂uniformIidMeasure M) ∂uniformIidMeasure M := by
      have ht := integral_prefix_block_iid_eq (uniformFinPMF M) (cumSteps K R) (K R)
        (fun (u : Fin (cumSteps K R) → Fin M) (v : Fin (K R) → Fin M) ↦
          let yPrev := restartedApproxIterFin U L g f K y₀ R u
          f (monotoneRestartStep f yPrev (approxIterFin U L g yPrev yPrev (K R) v).1) - fStar)
      rw [hsplit, uniformIidMeasure_def, ht]
      congr 1; ext ω
      congr 1; ext η
      dsimp only
      rw [restartedApproxIter_eq_restartedApproxIterFin, approxY_eq_approxIterFin]
    rw [htower]
    by_cases hgood : 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ K R
    · have hnot : R ∉ goodR := by simp [goodR]
      have hcard : goodSucc.card = goodR.card + 1 := by
        simp only [goodSucc, goodR, Finset.range_add_one, Finset.filter_insert, hgood,
          ↓reduceIte, Finset.card_insert_of_notMem hnot]
      have hinner : ∀ ω : ℕ → Fin M,
          ∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
            f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
            ∂uniformIidMeasure M ≤
          ζ * (f (restartedApproxIter U L g f K y₀ ω R) - fStar) := fun ω ↦
        approx_cond_restart_expectation_le hU hf hLip hL hpl hζ _ hgood
      have hmono_int :
          ∫ ω, (∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
            f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
            ∂uniformIidMeasure M) ∂uniformIidMeasure M ≤
          ∫ ω, (ζ * (f (restartedApproxIter U L g f K y₀ ω R) - fStar))
            ∂uniformIidMeasure M := by
        have hint_lhs : Integrable (fun ω ↦
            ∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
              f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
              ∂uniformIidMeasure M) (uniformIidMeasure M) := by
          have hrew : (fun ω ↦
              ∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
                f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
                ∂uniformIidMeasure M) =
              fun ω ↦ (fun u ↦ ∫ η, (let yPrev := restartedApproxIterFin U L g f K y₀ R u
                f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
                ∂uniformIidMeasure M) (prefixView (cumSteps K R) ω) := by
            ext ω; rw [restartedApproxIter_eq_restartedApproxIterFin]
          rw [hrew, uniformIidMeasure_def, iidSampleMeasure_def]
          exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (cumSteps K R)
            (fun u ↦ ∫ η, (let yPrev := restartedApproxIterFin U L g f K y₀ R u
              f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
              ∂uniformIidMeasure M)
        have hint_rhs : Integrable (fun ω ↦
            ζ * (f (restartedApproxIter U L g f K y₀ ω R) - fStar)) (uniformIidMeasure M) := by
          have hrew : (fun ω ↦ ζ * (f (restartedApproxIter U L g f K y₀ ω R) - fStar)) =
              fun ω ↦ (fun u ↦ ζ * (f (restartedApproxIterFin U L g f K y₀ R u) - fStar))
                (prefixView (cumSteps K R) ω) := by
            ext ω; rw [restartedApproxIter_eq_restartedApproxIterFin]
          rw [hrew, uniformIidMeasure_def, iidSampleMeasure_def]
          exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (cumSteps K R)
            (fun u ↦ ζ * (f (restartedApproxIterFin U L g f K y₀ R u) - fStar))
        exact integral_mono hint_lhs hint_rhs hinner
      rw [integral_const_mul] at hmono_int
      change ∫ ω, (∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
          f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
          ∂uniformIidMeasure M) ∂uniformIidMeasure M ≤ ζ ^ goodSucc.card * (f y₀ - fStar)
      calc ∫ ω, (∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
              f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
              ∂uniformIidMeasure M) ∂uniformIidMeasure M
          ≤ ζ * ∫ ω, (f (restartedApproxIter U L g f K y₀ ω R) - fStar)
              ∂uniformIidMeasure M := hmono_int
        _ ≤ ζ * (ζ ^ goodR.card * (f y₀ - fStar)) :=
            mul_le_mul_of_nonneg_left ih hζ.1.le
        _ = ζ ^ goodSucc.card * (f y₀ - fStar) := by
            rw [hcard, pow_succ', mul_assoc]
    · have hcard : goodSucc.card = goodR.card := by
        simp only [goodSucc, goodR, Finset.range_add_one, Finset.filter_insert, hgood,
          ↓reduceIte]
      have hinner : ∀ ω : ℕ → Fin M,
          ∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
            f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
            ∂uniformIidMeasure M ≤
          f (restartedApproxIter U L g f K y₀ ω R) - fStar := fun ω ↦ by
        have hrew : (fun η ↦
            f (monotoneRestartStep f (restartedApproxIter U L g f K y₀ ω R)
              (approxY U L g (restartedApproxIter U L g f K y₀ ω R)
                (restartedApproxIter U L g f K y₀ ω R) η (K R))) - fStar) =
            fun η ↦ (fun v ↦ f (monotoneRestartStep f (restartedApproxIter U L g f K y₀ ω R)
              (approxIterFin U L g (restartedApproxIter U L g f K y₀ ω R)
                (restartedApproxIter U L g f K y₀ ω R) (K R) v).1) - fStar)
              (prefixView (K R) η) := by
          ext η; rw [approxY_eq_approxIterFin]
        have hint_eta : Integrable (fun η ↦
            f (monotoneRestartStep f (restartedApproxIter U L g f K y₀ ω R)
              (approxY U L g (restartedApproxIter U L g f K y₀ ω R)
                (restartedApproxIter U L g f K y₀ ω R) η (K R))) - fStar)
            (uniformIidMeasure M) := by
          rw [hrew, uniformIidMeasure_def, iidSampleMeasure_def]
          exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (K R)
            (fun v ↦ f (monotoneRestartStep f (restartedApproxIter U L g f K y₀ ω R)
              (approxIterFin U L g (restartedApproxIter U L g f K y₀ ω R)
                (restartedApproxIter U L g f K y₀ ω R) (K R) v).1) - fStar)
        let cR : ℝ := f (restartedApproxIter U L g f K y₀ ω R) - fStar
        have hle := integral_mono hint_eta (integrable_const cR) fun η ↦ by
          dsimp only [cR]
          rw [apply_monotoneRestartStep f]
          exact sub_le_sub_right (min_le_right _ _) fStar
        simpa [cR] using hle
      have hmono_int :
          ∫ ω, (∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
            f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
            ∂uniformIidMeasure M) ∂uniformIidMeasure M ≤
          ∫ ω, (f (restartedApproxIter U L g f K y₀ ω R) - fStar) ∂uniformIidMeasure M := by
        have hint_lhs : Integrable (fun ω ↦
            ∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
              f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
              ∂uniformIidMeasure M) (uniformIidMeasure M) := by
          have hrew : (fun ω ↦
              ∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
                f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
                ∂uniformIidMeasure M) =
              fun ω ↦ (fun u ↦ ∫ η, (let yPrev := restartedApproxIterFin U L g f K y₀ R u
                f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
                ∂uniformIidMeasure M) (prefixView (cumSteps K R) ω) := by
            ext ω; rw [restartedApproxIter_eq_restartedApproxIterFin]
          rw [hrew, uniformIidMeasure_def, iidSampleMeasure_def]
          exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (cumSteps K R)
            (fun u ↦ ∫ η, (let yPrev := restartedApproxIterFin U L g f K y₀ R u
              f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
              ∂uniformIidMeasure M)
        have hint_rhs : Integrable (fun ω ↦
            f (restartedApproxIter U L g f K y₀ ω R) - fStar) (uniformIidMeasure M) := by
          have hrew : (fun ω ↦ f (restartedApproxIter U L g f K y₀ ω R) - fStar) =
              fun ω ↦ (fun u ↦ f (restartedApproxIterFin U L g f K y₀ R u) - fStar)
                (prefixView (cumSteps K R) ω) := by
            ext ω; rw [restartedApproxIter_eq_restartedApproxIterFin]
          rw [hrew, uniformIidMeasure_def, iidSampleMeasure_def]
          exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (cumSteps K R)
            (fun u ↦ f (restartedApproxIterFin U L g f K y₀ R u) - fStar)
        exact integral_mono hint_lhs hint_rhs hinner
      change ∫ ω, (∫ η, (let yPrev := restartedApproxIter U L g f K y₀ ω R
          f (monotoneRestartStep f yPrev (approxY U L g yPrev yPrev η (K R))) - fStar)
          ∂uniformIidMeasure M) ∂uniformIidMeasure M ≤ ζ ^ goodSucc.card * (f y₀ - fStar)
      rw [hcard]
      exact hmono_int.trans ih

/-- **Fixed-period linear convergence of restarted APPROX**: if every epoch uses fixed length
`K_fix ≥ 2 M (√((maxBlockLip L / μ + 1) / ζ) - 1) + 1`, then
`𝔼[f(restartedApproxIter ... ω r) - fStar] ≤ ζ ^ r * (f y₀ - fStar)`. -/
theorem restartedApproxIter_fixed_expectation_le [NeZero M]
    {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E} {μ fStar ζ : ℝ}
    (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {K_fix : ℕ}
    (hK : 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ K_fix)
    (y₀ : E) (r : ℕ) :
    ∫ ω, (f (restartedApproxIter U L g f (fun _ ↦ K_fix) y₀ ω r) - fStar)
        ∂uniformIidMeasure M ≤
      ζ ^ r * (f y₀ - fStar) := by
  have h := restartedApproxIter_schedule_expectation_le hU hf hLip hL hpl hζ
    (fun _ ↦ K_fix) y₀ r
  have hcard : ((Finset.range r).filter
      (fun _ ↦ 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ K_fix)).card =
      r := by
    rw [Finset.filter_true_of_mem (fun _ _ ↦ hK), Finset.card_range]
  dsimp only at h
  rwa [hcard] at h

private lemma sum_pow_two_sub_eq (p : ℕ) :
    ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) = 2 ^ p - 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ']
    have hid : ∑ j ∈ Finset.range p, 2 ^ (p + 1 - 1 - (j + 1)) =
        ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; omega
    have h0 : p + 1 - 1 - 0 = p := by omega
    rw [h0, hid, ih]
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma one_add_sum_Ico_pow_two_sub {i p : ℕ} (hip : i ≤ p) :
    1 + ∑ j ∈ Finset.Ico i p, 2 ^ (p - 1 - j) = 2 ^ (p - i) := by
  induction p, hip using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    have hlt : i < p + 1 := Nat.lt_succ_of_le hp
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hlhs : ∑ j ∈ Finset.Ico (i + 1) (p + 1), 2 ^ (p + 1 - 1 - j) =
        ∑ j ∈ Finset.Ico (i + 1) (p + 1), 2 ^ (p - j) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hshift : ∑ j ∈ Finset.Ico (i + 1) (p + 1), 2 ^ (p - j) =
        ∑ j ∈ Finset.Ico i p, 2 ^ (p - 1 - j) := by
      rw [← Finset.sum_Ico_add (fun j ↦ 2 ^ (p - j)) i p 1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; omega
    have hfirst : p + 1 - 1 - i = p - i := by omega
    rw [hfirst, hlhs, hshift]
    have hsub : p + 1 - i = (p - i) + 1 := by omega
    rw [hsub, pow_succ']
    omega

private lemma cumSteps_doubling {K : ℕ → ℕ} {K₀ p : ℕ}
    (hK_last : K (2 ^ p - 1) = 2 ^ p * K₀)
    (hK_count : ∀ j < p, ({r ∈ Finset.range (2 ^ p - 1) | K r = 2 ^ j * K₀}).card = 2 ^ (p - 1 - j))
    (hK₀ : 0 < K₀) :
    cumSteps K (2 ^ p) = (p + 2) * 2 ^ p * K₀ / 2 := by
  have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa [cumSteps_def] using hK_last
  · conv_lhs => rw [cumSteps_def, show 2 ^ p = (2 ^ p - 1) + 1 by omega, Finset.sum_range_succ,
      hK_last]
    let S : ℕ → Finset ℕ := fun j ↦ (Finset.range (2 ^ p - 1)).filter (fun r ↦ K r = 2 ^ j * K₀)
    have hdisj : (Finset.range p : Set ℕ).PairwiseDisjoint S := by
      intro j₁ _ j₂ _ hj
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have heq : 2 ^ j₁ * K₀ = 2 ^ j₂ * K₀ := h1.symm.trans h2
      have hpow : 2 ^ j₁ = 2 ^ j₂ := Nat.eq_of_mul_eq_mul_right hK₀ heq
      exact hj (Nat.pow_right_injective (by norm_num) hpow)
    have hbi_sub : (Finset.range p).biUnion S ⊆ Finset.range (2 ^ p - 1) := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨j, _, hj⟩
      exact (Finset.mem_filter.mp hj).1
    have hbi_card : ((Finset.range p).biUnion S).card = (Finset.range (2 ^ p - 1)).card := by
      rw [Finset.card_biUnion hdisj, Finset.card_range]
      calc ∑ j ∈ Finset.range p, (S j).card
          = ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) :=
            Finset.sum_congr rfl fun j hj ↦ hK_count j (Finset.mem_range.mp hj)
        _ = 2 ^ p - 1 := sum_pow_two_sub_eq p
    have hbi_eq : (Finset.range p).biUnion S = Finset.range (2 ^ p - 1) :=
      Finset.eq_of_subset_of_card_le hbi_sub hbi_card.ge
    have hsum_pre : ∑ r ∈ Finset.range (2 ^ p - 1), K r =
        ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) * (2 ^ j * K₀) := by
      rw [← hbi_eq, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hval : ∑ r ∈ S j, K r = ∑ _r ∈ S j, 2 ^ j * K₀ :=
        Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2
      rw [hval, Finset.sum_const, smul_eq_mul, hK_count j (Finset.mem_range.mp hj)]
    have hsum_eval :
        ∑ j ∈ Finset.range p, 2 ^ (p - 1 - j) * (2 ^ j * K₀) = p * (2 ^ (p - 1) * K₀) := by
      have hconst : ∀ j ∈ Finset.range p, 2 ^ (p - 1 - j) * (2 ^ j * K₀) = 2 ^ (p - 1) * K₀ := by
        intro j hj
        have hjp : j ≤ p - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
        calc 2 ^ (p - 1 - j) * (2 ^ j * K₀)
            = (2 ^ (p - 1 - j) * 2 ^ j) * K₀ := by ring
          _ = 2 ^ ((p - 1 - j) + j) * K₀ := by rw [← pow_add]
          _ = 2 ^ (p - 1) * K₀ := by rw [Nat.sub_add_cancel hjp]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsum_pre, hsum_eval]
    have h2p_eq : 2 ^ p = 2 * 2 ^ (p - 1) := by
      cases p with
      | zero => omega
      | succ q => simp [pow_succ']
    have htot : p * (2 ^ (p - 1) * K₀) + 2 ^ p * K₀ = (p + 2) * 2 ^ (p - 1) * K₀ := by
      rw [h2p_eq]; ring
    rw [htot]
    have hnum : (p + 2) * 2 ^ p * K₀ = 2 * ((p + 2) * 2 ^ (p - 1) * K₀) := by
      rw [h2p_eq]; ring
    rw [hnum, Nat.mul_div_right _ (by norm_num)]

/-- **Doubling-schedule linear convergence for restarted APPROX** (Fercoq–Qu): under any
doubling epoch schedule `K` of length `2 ^ p` with initial epoch `K₀ > 0` satisfying
`K (2^p - 1) = 2^p K₀` and count `|{0 ≤ r < 2^p - 1 | K r = 2^j K₀}| = 2^{p-1-j}` for `j < p`,
if `i ≤ p` is large enough that `2 M (e √(maxBlockLip L / μ + 1) - 1) + 1 ≤ 2^i K₀`, then after
`2 ^ p` epochs (`k = cumSteps K (2 ^ p) = (p + 2) * 2 ^ p * K₀ / 2` inner steps),
`𝔼[f(restartedApproxIter ... ω (2 ^ p)) - fStar] ≤
  Real.exp (-4 / ((p + 2) * 2^i * K₀)) ^ k * (f y₀ - fStar)`. -/
theorem restartedApproxIter_doubling_expectation_le [NeZero M]
    {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ} {f : E → ℝ} {g : E → E} {μ fStar : ℝ}
    (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    {K : ℕ → ℕ} {K₀ p i : ℕ} (hK₀ : 0 < K₀) (hip : i ≤ p)
    (hK_last : K (2 ^ p - 1) = 2 ^ p * K₀)
    (hK_count : ∀ j < p,
      ({r ∈ Finset.range (2 ^ p - 1) | K r = 2 ^ j * K₀}).card = 2 ^ (p - 1 - j))
    (hK_thresh :
      2 * (M : ℝ) * (Real.exp 1 * Real.sqrt (maxBlockLip L / μ + 1) - 1) + 1 ≤
        ((2 ^ i * K₀ : ℕ) : ℝ))
    (y₀ : E) :
    let k := cumSteps K (2 ^ p)
    k = (p + 2) * 2 ^ p * K₀ / 2 ∧
      ∫ ω, (f (restartedApproxIter U L g f K y₀ ω (2 ^ p)) - fStar) ∂uniformIidMeasure M ≤
        Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ i * (K₀ : ℝ))) ^ k * (f y₀ - fStar) := by
  have hk_eq := cumSteps_doubling hK_last hK_count hK₀
  refine ⟨hk_eq, ?_⟩
  let ζ : ℝ := Real.exp (-2)
  have hζ_mem : ζ ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hthresh_eq : 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 =
      2 * (M : ℝ) * (Real.exp 1 * Real.sqrt (maxBlockLip L / μ + 1) - 1) + 1 := by
    have hLmax : 0 ≤ maxBlockLip L / μ + 1 := by
      have h1 : 0 < maxBlockLip L := maxBlockLip_pos hL
      have h2 : 0 < μ := hpl.pos
      positivity
    have hdiv : (maxBlockLip L / μ + 1) / ζ = (Real.exp 1) ^ 2 * (maxBlockLip L / μ + 1) := by
      dsimp only [ζ]
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv, ← Real.exp_natCast_mul]
      norm_num; ring
    rw [hdiv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos 1).le]
  have hsched := restartedApproxIter_schedule_expectation_le hU hf hLip hL hpl hζ_mem
    K y₀ (2 ^ p)
  dsimp only at hsched
  let good := (Finset.range (2 ^ p)).filter
    (fun r ↦ 2 * (M : ℝ) * (Real.sqrt ((maxBlockLip L / μ + 1) / ζ) - 1) + 1 ≤ K r)
  have hgood_ge : 2 ^ (p - i) ≤ good.card := by
    let S : ℕ → Finset ℕ := fun j ↦ (Finset.range (2 ^ p - 1)).filter (fun r ↦ K r = 2 ^ j * K₀)
    have hdisj : (Finset.Ico i p : Set ℕ).PairwiseDisjoint S := by
      intro j₁ _ j₂ _ hj
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      have heq : 2 ^ j₁ * K₀ = 2 ^ j₂ * K₀ :=
        (Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2
      exact hj (Nat.pow_right_injective (by norm_num) (Nat.eq_of_mul_eq_mul_right hK₀ heq))
    let G := insert (2 ^ p - 1) ((Finset.Ico i p).biUnion S)
    have hnotmem : 2 ^ p - 1 ∉ (Finset.Ico i p).biUnion S := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hj⟩
      have hmem_range := (Finset.mem_filter.mp hj).1
      rw [Finset.mem_range] at hmem_range
      exact Nat.lt_irrefl _ hmem_range
    have hG_sub : G ⊆ good := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (Nat.sub_lt (Nat.two_pow_pos (w := p)) zero_lt_one), ?_⟩
        rw [hthresh_eq]
        refine hK_thresh.trans ?_
        have hpow_le : 2 ^ i ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hip
        have hmul_le : 2 ^ i * K₀ ≤ 2 ^ p * K₀ := Nat.mul_le_mul_right K₀ hpow_le
        rw [hK_last]
        exact_mod_cast hmul_le
      · rcases Finset.mem_biUnion.mp hrS with ⟨j, hjIco, hjS⟩
        have hjf := Finset.mem_filter.mp hjS
        have hrmem : r < 2 ^ p := (Finset.mem_range.mp hjf.1).trans_le (Nat.sub_le _ _)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr hrmem, ?_⟩
        rw [hthresh_eq]
        refine hK_thresh.trans ?_
        have hij : i ≤ j := (Finset.mem_Ico.mp hjIco).1
        have hmul_le : 2 ^ i * K₀ ≤ 2 ^ j * K₀ :=
          Nat.mul_le_mul_right K₀ (Nat.pow_le_pow_right (by norm_num) hij)
        rw [hjf.2]
        exact_mod_cast hmul_le
    have hG_card : G.card = 2 ^ (p - i) := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion hdisj]
      have hsum_eq : ∑ j ∈ Finset.Ico i p, (S j).card = ∑ j ∈ Finset.Ico i p, 2 ^ (p - 1 - j) :=
        Finset.sum_congr rfl fun j hj ↦ hK_count j (Finset.mem_Ico.mp hj).2
      rw [hsum_eq, add_comm]
      exact one_add_sum_Ico_pow_two_sub hip
    exact hG_card ▸ Finset.card_le_card hG_sub
  have hpow_le : ζ ^ good.card ≤ ζ ^ (2 ^ (p - i)) :=
    pow_le_pow_of_le_one hζ_mem.1.le hζ_mem.2.le hgood_ge
  have hpow_eq : ζ ^ (2 ^ (p - i)) =
      Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ i * (K₀ : ℝ))) ^ cumSteps K (2 ^ p) := by
    dsimp only [ζ]
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hk_eq]
    congr 1
    have hcast_k : (((p + 2) * 2 ^ p * K₀ / 2 : ℕ) : ℝ) =
        (((p : ℝ) + 2) * (2 : ℝ) ^ p * (K₀ : ℝ)) / 2 := by
      have hdvd : 2 ∣ (p + 2) * 2 ^ p * K₀ := by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 2 hp.ne') _) _
      have hcast : (2 : ℝ) * (((p + 2) * 2 ^ p * K₀ / 2 : ℕ) : ℝ) =
          (((p : ℝ) + 2) * (2 : ℝ) ^ p * (K₀ : ℝ)) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      linarith
    have h2p_eq : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - i) * (2 : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hip]
    have hp2_ne : (p : ℝ) + 2 ≠ 0 := by positivity
    have h2i_ne : (2 : ℝ) ^ i ≠ 0 := by positivity
    have hK₀_ne : (K₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK₀.ne'
    rw [hcast_k, h2p_eq]
    push_cast
    field_simp [hp2_ne, h2i_ne, hK₀_ne]
    ring
  have htotal : ζ ^ good.card * (f y₀ - fStar) ≤
      Real.exp (-4 / (((p : ℝ) + 2) * (2 : ℝ) ^ i * (K₀ : ℝ))) ^ cumSteps K (2 ^ p) *
        (f y₀ - fStar) := by
    rw [← hpow_eq]
    exact mul_le_mul_of_nonneg_right hpow_le (hpl.sub_nonneg y₀)
  exact hsched.trans htotal

end RestartedAPPROX

section Counterexamples

/-- Sharpness counterexample: if an epoch length `k = 1` falls below the threshold
`2 M (√((maxBlockLip L / μ + 1) / ζ) - 1) + 1`, then one restarted epoch need not achieve
contraction factor `ζ`: for `M = 2`, `f y = (1/2) ‖y‖^2`, `y₀ = !₂[1, 1]`, and `ζ = 1 / 4`,
the exact expected value after 1 step is `1 / 2 > (1 / 4) * 1`. -/
theorem exists_approx_restart_short_epoch_failure :
    let blockOf : Fin 2 → Fin 2 := id
    let U := partitionBlockU blockOf
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (1 / 4 : ℝ) * (f y₀ - 0) <
      ∫ ω, (f (restartedApproxIter U L id f (fun _ ↦ 1) y₀ ω 1) - 0) ∂uniformIidMeasure 2 := by
  dsimp only
  let blockOf : Fin 2 → Fin 2 := id
  let U := partitionBlockU blockOf
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hy₀ : f y₀ = 1 := by
    dsimp [f]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [y₀]; norm_num
  have hstep0 : (approxStep U L id (1 / 2 : ℝ) 0 (y₀, y₀)).1 = WithLp.toLp 2 ![0, 1] := by
    rw [approxStep_fst_eq_rbcdStep U L id (by norm_num) 0 (y₀, y₀)]
    have hv : (1 - (1 / 2 : ℝ)) • y₀ + (1 / 2 : ℝ) • y₀ = y₀ := by module
    rw [hv]
    ext r; fin_cases r
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, blockOf]
  have hstep1 : (approxStep U L id (1 / 2 : ℝ) 1 (y₀, y₀)).1 = WithLp.toLp 2 ![1, 0] := by
    rw [approxStep_fst_eq_rbcdStep U L id (by norm_num) 1 (y₀, y₀)]
    have hv : (1 - (1 / 2 : ℝ)) • y₀ + (1 / 2 : ℝ) • y₀ = y₀ := by module
    rw [hv]
    ext r; fin_cases r
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, blockOf]
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
  have hθ0 : tsengTheta ((2 : ℕ) : ℝ)⁻¹ 0 = 1 / 2 := by norm_num
  have hint :
      ∫ ω, (f (restartedApproxIter U L id f (fun _ ↦ 1) y₀ ω 1) - 0) ∂uniformIidMeasure 2 =
        1 / 2 := by
    have heq : (fun ω ↦ f (restartedApproxIter U L id f (fun _ ↦ 1) y₀ ω 1) - 0) =
        fun ω ↦ f (approxY U L id y₀ y₀ ω 1) := by
      ext ω
      rw [restartedApproxIter_succ, restartedApproxIter_zero, cumSteps_zero]
      simp only [zero_add]
      rw [apply_monotoneRestartStep f, sub_zero]
      have hω0 : ω 0 = 0 ∨ ω 0 = 1 := by
        by_cases h0 : ω 0 = 0
        · exact Or.inl h0
        · right
          refine Fin.ext ?_
          have hlt := (ω 0).isLt
          have hne : (ω 0).val ≠ 0 := fun hz ↦ h0 (Fin.ext hz)
          omega
      rcases hω0 with h0 | h1
      · have hval : approxY U L id y₀ y₀ ω 1 = WithLp.toLp 2 ![0, 1] := by
          rw [approxY_def, approxIter_succ, approxIter_zero, hθ0, h0, hstep0]
        have hfval : f (WithLp.toLp 2 ![0, 1]) = 1 / 2 := by
          dsimp [f]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        rw [hval, hfval, hy₀]; norm_num
      · have hval : approxY U L id y₀ y₀ ω 1 = WithLp.toLp 2 ![1, 0] := by
          rw [approxY_def, approxIter_succ, approxIter_zero, hθ0, h1, hstep1]
        have hfval : f (WithLp.toLp 2 ![1, 0]) = 1 / 2 := by
          dsimp [f]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        rw [hval, hfval, hy₀]; norm_num
    let F : (Fin 1 → Fin 2) → ℝ := fun u ↦ f (approxStep U L id (1 / 2 : ℝ) (u 0) (y₀, y₀)).1
    have hcomp : (fun ω ↦ f (approxY U L id y₀ y₀ ω 1)) = fun ω ↦ F (prefixView 1 ω) := by
      ext ω; dsimp only [F]; rw [approxY_def, approxIter_succ, approxIter_zero, hθ0]; rfl
    rw [heq, hcomp, uniformIidMeasure_def, iidSampleMeasure_def, integral_comp_prefixView]
    let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
      { toFun := fun a _ ↦ a
        invFun := fun u ↦ u 0
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by ext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [e, Equiv.coe_fn_mk, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      uniformFinPMF_apply, smul_eq_mul, F, hstep0, hstep1, f]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp; norm_num
  change (1 / 4 : ℝ) * (f y₀ - 0) <
    ∫ ω, (f (restartedApproxIter U L id f (fun _ ↦ 1) y₀ ω 1) - 0) ∂uniformIidMeasure 2
  rw [hint, hy₀]
  norm_num

end Counterexamples

end Optimization
