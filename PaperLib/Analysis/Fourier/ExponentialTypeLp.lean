/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.ExponentialTypeExtension

import PaperLib.Analysis.Fourier.ZeroExponentialType
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Multivariate $L^p$ Paley–Wiener–Schwartz Theorem and Zero-Type $L^p$ Vanishing

On $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and $\mathbb{C}^d$ (`Fin d → ℂ`), this module
completes the two-way multivariate $L^p(\mathbb{R}^d)$ Paley–Wiener–Schwartz characterization
(`1 ≤ p ≤ ∞`) under standard Lean axioms and establishes zero-exponential-type $L^p$ vanishing
for `1 ≤ p < ∞` (`d ≥ 1`) together with its sharpness at `p = ∞`:

1. **Constant functions of exponential type**: `Complex.HasExpTypeOnBand.const` shows that every
   constant function on `Fin d → ℂ` satisfies `Complex.HasExpTypeOnBand t` for `t ≥ 0`.
2. **Converse multivariate $L^p$ Paley–Wiener–Schwartz theorem**:
   `Complex.isVanishingOn_fourier_of_entire_exponentialType_memLp` proves via Gaussian damping,
   coordinatewise Cauchy rectangle contour shifting on $\mathbb{C}^d$, and saddle-point
   optimization that if `G` satisfies `Complex.HasExpTypeOnBand t G` (`t ≥ 0`) and agrees almost
   everywhere on $\mathbb{R}^d$ with `f : Lp ℂ p volume` (`1 ≤ p ≤ ∞`), then `𝓕 (f : 𝓢')`
   vanishes outside `Metric.closedBall 0 (t / (2 * Real.pi))`.
3. **Two-way $L^p$ characterization and distributional support**:
   `Complex.isVanishingOn_fourier_iff_exists_hasExpTypeOnBand` combines forward extension with
   the converse theorem, and `Complex.dsupport_fourier_subset_closedBall_of_hasExpTypeOnBand`
   deduces inclusion of `dsupport (𝓕 (f : 𝓢'))` in the closed ball of radius `t / (2 * Real.pi)`.
4. **Zero-exponential-type $L^p$ vanishing (`0 < d`, `1 ≤ p < ∞`) and `p = ∞` sharpness**:
   `Complex.eq_zero_of_hasExpTypeOnBand_zero_memLp` proves `f = 0 ∧ G = 0` via coordinatewise
   Carlson–Phragmén–Lindelöf constancy and infinite Lebesgue volume of $\mathbb{R}^d$, while
   `Complex.exists_ne_zero_hasExpTypeOnBand_zero_memLp_top` exhibits the nonzero constant witness
   at `p = ∞`.

## Main declarations

* `Complex.HasExpTypeOnBand.const`
* `Complex.isVanishingOn_fourier_of_entire_exponentialType_memLp`
* `Complex.isVanishingOn_fourier_iff_exists_hasExpTypeOnBand`
* `Complex.dsupport_fourier_subset_closedBall_of_hasExpTypeOnBand`
* `Complex.eq_zero_of_hasExpTypeOnBand_zero_memLp`
* `Complex.exists_ne_zero_hasExpTypeOnBand_zero_memLp_top`

## References

* Oleh Lopushansky, *Some exact constants for bilateral approximations in quasi-normed groups*,
  arXiv:2405.09775 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Distribution Filter MeasureTheory Metric SchwartzMap Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform InnerProductSpace

namespace Complex

/-! ### 1. Constant Functions of Nonnegative Exponential Type -/

/-- Every constant function on `Fin d → ℂ` satisfies `Complex.HasExpTypeOnBand t` for `t ≥ 0`. -/
theorem HasExpTypeOnBand.const {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (c : ℂ) :
    HasExpTypeOnBand t (fun _ : Fin d → ℂ ↦ c) := by
  rw [hasExpTypeOnBand_iff]
  refine ⟨differentiable_const c, fun ε hε ↦ ⟨‖c‖ + 1, by positivity, fun _ y ↦ ?_⟩⟩
  have hexp : 1 ≤ Real.exp ((t + ε) * ‖y‖) :=
    Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg y))
  calc ‖c‖ ≤ ‖c‖ + 1 := by linarith
    _ = (‖c‖ + 1) * 1 := (mul_one _).symm
    _ ≤ (‖c‖ + 1) * Real.exp ((t + ε) * ‖y‖) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-! ### 2. Gaussian-Damped Cauchy Contour Shift and Saddle-Point Estimates -/

section ConverseHelpers

private lemma exists_pos_gap_of_subset_compl_closedBall {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S) {R₀ : ℝ}
    (hsub : S ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ S ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ + δ))ᶜ := by
  by_contra! h
  have hex : ∀ n : ℕ, ∃ ξ ∈ S, ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d))
      (R₀ + ((n : ℝ) + 1)⁻¹) := by
    intro n
    obtain ⟨ξ, hξS, hξn⟩ := Set.not_subset.mp (h ((n : ℝ) + 1)⁻¹ (by positivity))
    exact ⟨ξ, hξS, Set.notMem_compl_iff.mp hξn⟩
  choose ξ hξS hξB using hex
  have hξ_cpt : ∀ n : ℕ, ξ n ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ + 1) := fun n ↦ by
    refine closedBall_subset_closedBall ?_ (hξB n)
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  obtain ⟨ξ₀, -, k, hk_mono, hk_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₀ + 1)).tendsto_subseq hξ_cpt
  have hξ₀S : ξ₀ ∈ S := hS.mem_of_tendsto hk_lim (.of_forall fun n ↦ hξS (k n))
  have hdist_lim : Tendsto (fun n : ℕ ↦ dist (ξ (k n)) 0) atTop (𝓝 (dist ξ₀ 0)) :=
    hk_lim.dist tendsto_const_nhds
  have hrad_lim : Tendsto (fun n : ℕ ↦ R₀ + ((k n : ℝ) + 1)⁻¹) atTop (𝓝 (R₀ + 0)) := by
    refine tendsto_const_nhds.add ?_
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m ↦ one_div _).comp
      hk_mono.tendsto_atTop
  have hle : dist ξ₀ 0 ≤ R₀ + 0 :=
    le_of_tendsto_of_tendsto hdist_lim hrad_lim
      (.of_forall fun n ↦ mem_closedBall.mp (hξB (k n)))
  exact hsub hξ₀S (mem_closedBall.mpr (by linarith))

private lemma integral_shift_imag_of_entire_gaussian_decay {η : ℝ} (hη : 0 < η) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h)
    (hbd : ∀ B : ℝ, 0 ≤ B → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u v : ℝ, |v| ≤ B → ‖h ((u : ℂ) + Complex.I * (v : ℂ))‖ ≤ M * Real.exp (-η * u ^ 2))
    (c : ℝ) :
    (∫ u : ℝ, h (u : ℂ)) = ∫ u : ℝ, h ((u : ℂ) + Complex.I * (c : ℂ)) := by
  obtain ⟨M, hM_nn, hM⟩ := hbd |c| (abs_nonneg c)
  have hint_slice : ∀ v : ℝ, |v| ≤ |c| →
      Integrable (fun u : ℝ ↦ h ((u : ℂ) + (v : ℂ) * Complex.I)) volume := fun v hv ↦ by
    refine ((integrable_exp_neg_mul_sq hη).const_mul M).mono'
      (hh.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun u ↦ ?_)
    simpa [mul_comm Complex.I] using hM u v hv
  have h_bot : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, h ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (∫ u : ℝ, h (u : ℂ))) := by
    simpa using intervalIntegral_tendsto_integral
      (by simpa using hint_slice 0 (by simp))
      tendsto_neg_atTop_atBot tendsto_id
  have h_top : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, h ((u : ℂ) + (c : ℂ) * Complex.I))
      atTop (𝓝 (∫ u : ℝ, h ((u : ℂ) + (c : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hint_slice c le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have h_vert : ∀ s : ℝ, s ^ 2 = 1 →
      Tendsto (fun R : ℝ ↦ ∫ v in (0 : ℝ)..c, h (((s * R : ℝ) : ℂ) + (v : ℂ) * Complex.I))
        atTop (𝓝 0) := fun s hs ↦ by
    have hexp_lim : Tendsto (fun R : ℝ ↦ M * Real.exp (-η * R) * |c - 0|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ Real.exp (-η * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) tendsto_id)
      simpa using (h1.const_mul M).mul_const |c - 0|
    refine squeeze_zero_norm' ?_ hexp_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hv_bd : ∀ v ∈ Set.uIoc (0 : ℝ) c,
        ‖h (((s * R : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ M * Real.exp (-η * R) := fun v hv ↦ by
      rcases Set.uIoc_subset_uIcc hv with ⟨hmin, hmax⟩
      have hv_abs : |v| ≤ |c| := abs_le.mpr
        ⟨(le_min (neg_nonpos.mpr (abs_nonneg c)) (neg_abs_le c)).trans hmin,
          hmax.trans (max_le (abs_nonneg c) (le_abs_self c))⟩
      have hsq : (s * R) ^ 2 = R ^ 2 := by rw [mul_pow, hs, one_mul]
      have hR_sq : R ≤ R ^ 2 := by nlinarith
      have hR_le : -η * R ^ 2 ≤ -η * R := by nlinarith [mul_le_mul_of_nonneg_left hR_sq hη.le]
      calc ‖h (((s * R : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖
          = ‖h (((s * R : ℝ) : ℂ) + Complex.I * (v : ℂ))‖ := by rw [mul_comm Complex.I]
        _ ≤ M * Real.exp (-η * (s * R) ^ 2) := hM (s * R) v hv_abs
        _ = M * Real.exp (-η * R ^ 2) := by rw [hsq]
        _ ≤ M * Real.exp (-η * R) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR_le) hM_nn
    exact intervalIntegral.norm_integral_le_of_norm_le_const hv_bd
  have hv_pos : Tendsto (fun R : ℝ ↦ ∫ v in (0 : ℝ)..c, h ((R : ℂ) + (v : ℂ) * Complex.I))
      atTop (𝓝 0) := by simpa using h_vert 1 (by norm_num)
  have hv_neg : Tendsto (fun R : ℝ ↦ ∫ v in (0 : ℝ)..c, h ((-R : ℂ) + (v : ℂ) * Complex.I))
      atTop (𝓝 0) := by simpa using h_vert (-1) (by norm_num)
  have hrect_lim : Tendsto (fun R : ℝ ↦
      (∫ u in (-R)..R, h ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (-R)..R, h ((u : ℂ) + (c : ℂ) * Complex.I)) +
        Complex.I • (∫ v in (0 : ℝ)..c, h ((R : ℂ) + (v : ℂ) * Complex.I)) -
        Complex.I • (∫ v in (0 : ℝ)..c, h ((-R : ℂ) + (v : ℂ) * Complex.I)))
      atTop (𝓝 ((∫ u : ℝ, h (u : ℂ)) - (∫ u : ℝ, h ((u : ℂ) + (c : ℂ) * Complex.I)) +
        Complex.I • (0 : ℂ) - Complex.I • (0 : ℂ))) :=
    ((h_bot.sub h_top).add (hv_pos.const_smul Complex.I)).sub (hv_neg.const_smul Complex.I)
  have hrect_zero : ∀ R : ℝ,
      (∫ u in (-R)..R, h ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (-R)..R, h ((u : ℂ) + (c : ℂ) * Complex.I)) +
        Complex.I • (∫ v in (0 : ℝ)..c, h ((R : ℂ) + (v : ℂ) * Complex.I)) -
        Complex.I • (∫ v in (0 : ℝ)..c, h ((-R : ℂ) + (v : ℂ) * Complex.I)) = 0 := fun R ↦ by
    simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
      (-R : ℂ) ((R : ℂ) + (c : ℂ) * Complex.I) hh.differentiableOn
  have heq0 := tendsto_nhds_unique hrect_lim
    ((tendsto_const_nhds (x := (0 : ℂ))).congr fun R ↦ (hrect_zero R).symm)
  simp only [smul_zero, add_zero, sub_zero, sub_eq_zero] at heq0
  simpa [mul_comm Complex.I] using heq0

private lemma integrable_pi_of_gaussian_decay {d : ℕ} {η : ℝ} (hη : 0 < η)
    {H : (Fin d → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hbd : ∀ B : ℝ, 0 ≤ B → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u v : Fin d → ℝ, (∀ j, |v j| ≤ B) →
        ‖H (fun j ↦ (u j : ℂ) + Complex.I * (v j : ℂ))‖ ≤
          M * ∏ j : Fin d, Real.exp (-η * (u j) ^ 2))
    (w : Fin d → ℝ) :
    Integrable (fun u : Fin d → ℝ ↦ H (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ))) volume := by
  let B : ℝ := ∑ j : Fin d, |w j|
  obtain ⟨M, -, hM⟩ := hbd B (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hw_le : ∀ j : Fin d, |w j| ≤ B := fun j ↦
    Finset.single_le_sum (f := fun j : Fin d ↦ |w j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hcont : Continuous (fun u : Fin d → ℝ ↦
      H (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ))) :=
    hH.continuous.comp (continuous_pi fun j ↦
      (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const)
  have hdom : Integrable (fun u : Fin d → ℝ ↦
      M * ∏ j : Fin d, Real.exp (-η * (u j) ^ 2)) volume :=
    (MeasureTheory.Integrable.fintype_prod fun _ : Fin d ↦
      integrable_exp_neg_mul_sq hη).const_mul M
  exact hdom.mono' hcont.aestronglyMeasurable (.of_forall fun u ↦ hM u w hw_le)

private lemma integral_pi_shift_imag_of_entire_gaussian_decay {d : ℕ} {η : ℝ} (hη : 0 < η)
    {H : (Fin d → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hbd : ∀ B : ℝ, 0 ≤ B → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u v : Fin d → ℝ, (∀ j, |v j| ≤ B) →
        ‖H (fun j ↦ (u j : ℂ) + Complex.I * (v j : ℂ))‖ ≤
          M * ∏ j : Fin d, Real.exp (-η * (u j) ^ 2))
    (c : Fin d → ℝ) :
    (∫ u : Fin d → ℝ, H (fun j ↦ (u j : ℂ))) =
      ∫ u : Fin d → ℝ, H (fun j ↦ (u j : ℂ) + Complex.I * (c j : ℂ)) := by
  induction d with
  | zero =>
    congr 1; ext u; congr 1; ext j; exact j.elim0
  | succ d ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    let F : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℂ := fun w u ↦
      H (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ))
    have hFe_int : ∀ w : Fin (d + 1) → ℝ, Integrable (F w ∘ e) (volume.prod volume) := fun w ↦
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_pi_of_gaussian_decay hη hH hbd w)
    have hdecomp : ∀ w : Fin (d + 1) → ℝ,
        (∫ u : Fin (d + 1) → ℝ, F w u) =
          ∫ u₀ : ℝ, ∫ u' : Fin d → ℝ, F w (Fin.cons u₀ u') := fun w ↦ by
      rw [← hmp.integral_comp e.measurableEmbedding (F w)]
      change (∫ z : ℝ × (Fin d → ℝ), (F w ∘ e) z ∂(volume.prod volume)) = _
      rw [MeasureTheory.integral_prod (F w ∘ e) (hFe_int w)]
      refine integral_congr_ae (.of_forall fun u₀ ↦ integral_congr_ae (.of_forall fun u' ↦ ?_))
      simp [Function.comp_apply, e]
    have hswap : ∀ w : Fin (d + 1) → ℝ,
        (∫ u₀ : ℝ, ∫ u' : Fin d → ℝ, F w (Fin.cons u₀ u')) =
          ∫ u' : Fin d → ℝ, ∫ u₀ : ℝ, F w (Fin.cons u₀ u') := fun w ↦ by
      refine MeasureTheory.integral_integral_swap ?_
      refine (hFe_int w).congr (.of_forall fun p ↦ ?_)
      simp [Function.uncurry, Function.comp_apply, e]
    let w₁ : Fin (d + 1) → ℝ := Fin.cons 0 (Fin.tail c)
    have hstep1 : ∀ u₀ : ℝ,
        (∫ u' : Fin d → ℝ, F 0 (Fin.cons u₀ u')) =
          ∫ u' : Fin d → ℝ, F w₁ (Fin.cons u₀ u') := fun u₀ ↦ by
      let H₀ : (Fin d → ℂ) → ℂ := fun z' ↦ H (Fin.cons (u₀ : ℂ) z')
      have hH₀_diff : Differentiable ℂ H₀ :=
        hH.comp (differentiable_pi.mpr fun j ↦
          Fin.cases (differentiable_const _) (fun k ↦ differentiable_apply k) j)
      have hH₀_bd : ∀ B : ℝ, 0 ≤ B → ∃ M : ℝ, 0 ≤ M ∧
          ∀ u' v' : Fin d → ℝ, (∀ k, |v' k| ≤ B) →
            ‖H₀ (fun k ↦ (u' k : ℂ) + Complex.I * (v' k : ℂ))‖ ≤
              M * ∏ k : Fin d, Real.exp (-η * (u' k) ^ 2) := fun B hB ↦ by
        obtain ⟨M, hM_nn, hM⟩ := hbd B hB
        refine ⟨M * Real.exp (-η * u₀ ^ 2), by positivity, fun u' v' hv' ↦ ?_⟩
        have hv_cons : ∀ j : Fin (d + 1), |Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) v' j| ≤ B := by
          intro j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
          · simp [Fin.cons_zero, hB]
          · simpa [Fin.cons_succ] using hv' k
        have harg : Fin.cons (α := fun _ ↦ ℂ) (u₀ : ℂ)
              (fun k ↦ (u' k : ℂ) + Complex.I * (v' k : ℂ)) =
            fun j ↦ ((Fin.cons (α := fun _ ↦ ℝ) u₀ u' j : ℝ) : ℂ) +
              Complex.I * (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) v' j : ℂ) := by
          ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j; simp
        have h1 := hM (Fin.cons (α := fun _ ↦ ℝ) u₀ u')
          (Fin.cons (α := fun _ ↦ ℝ) 0 v') hv_cons
        rw [← harg, Fin.prod_univ_succ] at h1
        simpa [H₀, mul_assoc] using h1
      have hih := ih hH₀_diff hH₀_bd (Fin.tail c)
      have hl : (fun u' : Fin d → ℝ ↦ F 0 (Fin.cons u₀ u')) =
          fun u' : Fin d → ℝ ↦ H₀ (fun k ↦ (u' k : ℂ)) := by
        ext u'; dsimp only [F, H₀]; congr 1; ext j
        refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
      have hr : (fun u' : Fin d → ℝ ↦ F w₁ (Fin.cons u₀ u')) =
          fun u' : Fin d → ℝ ↦ H₀ (fun k ↦ (u' k : ℂ) + Complex.I * (Fin.tail c k : ℂ)) := by
        ext u'; dsimp only [F, H₀, w₁]; congr 1; ext j
        refine Fin.cases ?_ (fun _ ↦ rfl) j; simp
      rw [hl, hr, hih]
    have hstep2 : ∀ u' : Fin d → ℝ,
        (∫ u₀ : ℝ, F w₁ (Fin.cons u₀ u')) =
          ∫ u₀ : ℝ, F c (Fin.cons u₀ u') := fun u' ↦ by
      let h₁ : ℂ → ℂ := fun z₀ ↦
        H (Fin.cons z₀ (fun k ↦ (u' k : ℂ) + Complex.I * (Fin.tail c k : ℂ)))
      have hh₁_diff : Differentiable ℂ h₁ :=
        hH.comp (differentiable_pi.mpr fun j ↦
          Fin.cases differentiable_id (fun _ ↦ differentiable_const _) j)
      have hh₁_bd : ∀ B₀ : ℝ, 0 ≤ B₀ → ∃ M₁ : ℝ, 0 ≤ M₁ ∧
          ∀ u₀ v₀ : ℝ, |v₀| ≤ B₀ →
            ‖h₁ ((u₀ : ℂ) + Complex.I * (v₀ : ℂ))‖ ≤ M₁ * Real.exp (-η * u₀ ^ 2) :=
        fun B₀ hB₀ ↦ by
          let B : ℝ := max B₀ (∑ k : Fin d, |Fin.tail c k|)
          obtain ⟨M, hM_nn, hM⟩ := hbd B (le_max_of_le_left hB₀)
          refine ⟨M * ∏ k : Fin d, Real.exp (-η * (u' k) ^ 2), by positivity,
            fun u₀ v₀ hv₀ ↦ ?_⟩
          have hv_cons : ∀ j : Fin (d + 1),
              |Fin.cons (α := fun _ ↦ ℝ) v₀ (Fin.tail c) j| ≤ B := by
            intro j
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
            · simp only [Fin.cons_zero]
              exact le_trans hv₀ (le_max_left B₀ _)
            · simp only [Fin.cons_succ]
              exact (Finset.single_le_sum (f := fun m : Fin d ↦ |Fin.tail c m|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans (le_max_right B₀ _)
          have harg : Fin.cons (α := fun _ ↦ ℂ) ((u₀ : ℂ) + Complex.I * (v₀ : ℂ))
                (fun k ↦ (u' k : ℂ) + Complex.I * (Fin.tail c k : ℂ)) =
              fun j ↦ ((Fin.cons (α := fun _ ↦ ℝ) u₀ u' j : ℝ) : ℂ) +
                Complex.I * (Fin.cons (α := fun _ ↦ ℝ) v₀ (Fin.tail c) j : ℂ) := by
            ext j
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩ <;> rfl
          have h1 := hM (Fin.cons (α := fun _ ↦ ℝ) u₀ u')
            (Fin.cons (α := fun _ ↦ ℝ) v₀ (Fin.tail c)) hv_cons
          rw [← harg, Fin.prod_univ_succ] at h1
          simp only [Fin.cons_zero, Fin.cons_succ] at h1
          exact h1.trans_eq (by ring)
      have h1d := integral_shift_imag_of_entire_gaussian_decay hη hh₁_diff hh₁_bd (c 0)
      have hl : (fun u₀ : ℝ ↦ F w₁ (Fin.cons u₀ u')) = fun u₀ : ℝ ↦ h₁ (u₀ : ℂ) := by
        ext u₀; dsimp only [F, h₁, w₁]; congr 1; ext j
        refine Fin.cases ?_ (fun _ ↦ rfl) j; simp
      have hr : (fun u₀ : ℝ ↦ F c (Fin.cons u₀ u')) =
          fun u₀ : ℝ ↦ h₁ ((u₀ : ℂ) + Complex.I * (c 0 : ℂ)) := by
        ext u₀; dsimp only [F, h₁]; congr 1; ext j
        exact Fin.cases rfl (fun _ ↦ rfl) j
      rw [hl, hr, h1d]
    have hF0 : (fun u : Fin (d + 1) → ℝ ↦ H (fun j ↦ (u j : ℂ))) = F 0 := by
      ext u; dsimp only [F]; simp
    calc (∫ u : Fin (d + 1) → ℝ, H (fun j ↦ (u j : ℂ)))
        = ∫ u : Fin (d + 1) → ℝ, F 0 u := by rw [hF0]
      _ = ∫ u₀ : ℝ, ∫ u' : Fin d → ℝ, F 0 (Fin.cons u₀ u') := hdecomp 0
      _ = ∫ u₀ : ℝ, ∫ u' : Fin d → ℝ, F w₁ (Fin.cons u₀ u') :=
          integral_congr_ae (.of_forall hstep1)
      _ = ∫ u' : Fin d → ℝ, ∫ u₀ : ℝ, F w₁ (Fin.cons u₀ u') := hswap w₁
      _ = ∫ u' : Fin d → ℝ, ∫ u₀ : ℝ, F c (Fin.cons u₀ u') :=
          integral_congr_ae (.of_forall hstep2)
      _ = ∫ u₀ : ℝ, ∫ u' : Fin d → ℝ, F c (Fin.cons u₀ u') := (hswap c).symm
      _ = ∫ u : Fin (d + 1) → ℝ, F c u := (hdecomp c).symm

private lemma integrable_exp_neg_mul_norm_sq (d : ℕ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-η * ‖x‖ ^ 2)) volume := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).symm.integrable_comp_emb e.measurableEmbedding]
  have heq : (fun u : Fin d → ℝ ↦ Real.exp (-η * ‖e u‖ ^ 2)) =
      fun u : Fin d → ℝ ↦ ∏ j : Fin d, Real.exp (-η * (u j) ^ 2) := by
    ext u; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [e, Real.norm_eq_abs, sq_abs]
  change Integrable (fun u : Fin d → ℝ ↦ Real.exp (-η * ‖e u‖ ^ 2)) volume
  rw [heq]
  exact MeasureTheory.Integrable.fintype_prod fun _ : Fin d ↦ integrable_exp_neg_mul_sq hη

private lemma integral_exp_neg_mul_norm_sq (d : ℕ) (η : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-η * ‖x‖ ^ 2)) =
      (Real.sqrt (Real.pi / η)) ^ d := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).symm.integral_comp e.measurableEmbedding]
  have heq : (fun u : Fin d → ℝ ↦ Real.exp (-η * ‖e u‖ ^ 2)) =
      fun u : Fin d → ℝ ↦ ∏ j : Fin d, Real.exp (-η * (u j) ^ 2) := by
    ext u; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [e, Real.norm_eq_abs, sq_abs]
  change (∫ u : Fin d → ℝ, Real.exp (-η * ‖e u‖ ^ 2)) = _
  rw [heq]
  have hpi := MeasureTheory.integral_fintype_prod_volume_eq_pow
    (f := fun u : ℝ ↦ Real.exp (-η * u ^ 2)) (ι := Fin d)
  rw [Fintype.card_fin, integral_gaussian] at hpi
  exact hpi

private def gaussianDamped {d : ℕ} (G : (Fin d → ℂ) → ℂ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  G (fun j ↦ (x j : ℂ)) * Complex.exp (-(η : ℂ) * ∑ j : Fin d, (x j : ℂ) ^ 2)

private lemma gaussianDamped_eq_mul_ofReal_exp {d : ℕ} (G : (Fin d → ℂ) → ℂ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDamped G η x = G (fun j ↦ (x j : ℂ)) * (Real.exp (-η * ‖x‖ ^ 2) : ℂ) := by
  dsimp only [gaussianDamped]; congr 1
  rw [Complex.ofReal_exp]; congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  push_cast; rfl

private lemma fourier_gaussianDamped_shift {d : ℕ} {t : ℝ} {G : (Fin d → ℂ) → ℂ}
    (hG : HasExpTypeOnBand t G) {η : ℝ} (hη : 0 < η)
    (ξ y : EuclideanSpace ℝ (Fin d)) :
    𝓕 (gaussianDamped G η) ξ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ)) *
          G (fun j ↦ (x j : ℂ) - Complex.I * (y j : ℂ)) *
          Complex.exp (-(η : ℂ) * ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) ^ 2) := by
  let H : (Fin d → ℂ) → ℂ := fun z ↦
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)) *
      G z * Complex.exp (-(η : ℂ) * ∑ j : Fin d, (z j) ^ 2)
  have hH_diff : Differentiable ℂ H := by
    have hd1 : Differentiable ℂ
        (fun z : Fin d → ℂ ↦ -2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, z j * (ξ j : ℂ)) :=
      (Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).mul_const _).const_mul _
    have hd2 : Differentiable ℂ (fun z : Fin d → ℂ ↦ -(η : ℂ) * ∑ j : Fin d, (z j) ^ 2) :=
      (Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).pow 2).const_mul _
    exact (hd1.cexp.mul hG.differentiable).mul hd2.cexp
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := ((hasExpTypeOnBand_iff t G).mp hG).2 1 one_pos
  have hH_bd : ∀ B : ℝ, 0 ≤ B → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u v : Fin d → ℝ, (∀ j, |v j| ≤ B) →
        ‖H (fun j ↦ (u j : ℂ) + Complex.I * (v j : ℂ))‖ ≤
          M * ∏ j : Fin d, Real.exp (-η * (u j) ^ 2) := fun B hB ↦ by
    let Sξ : ℝ := ∑ j : Fin d, |ξ j|
    let R_v : ℝ := Real.sqrt d * B
    let M : ℝ := Real.exp (2 * Real.pi * B * Sξ) *
      (C₁ * Real.exp (|t + 1| * R_v)) * Real.exp ((d : ℝ) * η * B ^ 2)
    refine ⟨M, by positivity, fun u v hv ↦ ?_⟩
    let uLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
    let vLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hv_norm : ‖vLp‖ ≤ R_v := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin d, ‖vLp j‖ ^ 2 ≤ (d : ℝ) * B ^ 2 := by
        calc ∑ j : Fin d, ‖vLp j‖ ^ 2
            ≤ ∑ _j : Fin d, B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              simpa [vLp, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
          _ = (d : ℝ) * B ^ 2 := by simp
      exact (Real.sqrt_le_sqrt hsum).trans_eq
        ((Real.sqrt_mul (Nat.cast_nonneg d) _).trans (by rw [Real.sqrt_sq hB]))
    have hn1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin d, ((u j : ℂ) + Complex.I * (v j : ℂ)) * (ξ j : ℂ))‖ ≤
        Real.exp (2 * Real.pi * B * Sξ) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (-2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin d, ((u j : ℂ) + Complex.I * (v j : ℂ)) * (ξ j : ℂ)).re =
          2 * Real.pi * ∑ j : Fin d, v j * ξ j := by
        have hterm : -2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin d, ((u j : ℂ) + Complex.I * (v j : ℂ)) * (ξ j : ℂ) =
            ((2 * Real.pi * ∑ j : Fin d, v j * ξ j : ℝ) : ℂ) +
              ((-2 * Real.pi * ∑ j : Fin d, u j * ξ j : ℝ) : ℂ) * Complex.I := by
          push_cast; simp only [Finset.mul_sum, Finset.sum_mul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc -2 * (Real.pi : ℂ) * Complex.I * (((u j : ℂ) + Complex.I * (v j : ℂ)) * (ξ j : ℂ))
              = -2 * (Real.pi : ℂ) * Complex.I ^ 2 * ((v j : ℂ) * (ξ j : ℂ)) +
                  (-2 * (Real.pi : ℂ) * ((u j : ℂ) * (ξ j : ℂ))) * Complex.I := by ring
            _ = 2 * (Real.pi : ℂ) * ((v j : ℂ) * (ξ j : ℂ)) +
                  -2 * (Real.pi : ℂ) * ((u j : ℂ) * (ξ j : ℂ)) * Complex.I := by
                rw [Complex.I_sq]; ring
        rw [hterm]; simp
      rw [hre]
      have hsum_vξ : ∑ j : Fin d, v j * ξ j ≤ B * Sξ := by
        calc ∑ j : Fin d, v j * ξ j
            ≤ ∑ j : Fin d, |v j * ξ j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
          _ ≤ ∑ j : Fin d, B * |ξ j| := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hv j) (abs_nonneg _)
          _ = B * Sξ := by rw [← Finset.mul_sum]
      nlinarith [Real.pi_pos]
    have hn2 : ‖G (fun j ↦ (u j : ℂ) + Complex.I * (v j : ℂ))‖ ≤
        C₁ * Real.exp (|t + 1| * R_v) := by
      refine (hbd₁ uLp vLp).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁_pos.le)
      calc (t + 1) * ‖vLp‖ ≤ |t + 1| * ‖vLp‖ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ |t + 1| * R_v := mul_le_mul_of_nonneg_left hv_norm (abs_nonneg _)
    have hn3 : ‖Complex.exp (-(η : ℂ) *
        ∑ j : Fin d, ((u j : ℂ) + Complex.I * (v j : ℂ)) ^ 2)‖ ≤
        Real.exp ((d : ℝ) * η * B ^ 2) * ∏ j : Fin d, Real.exp (-η * (u j) ^ 2) := by
      rw [Complex.norm_exp, ← Real.exp_sum, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre : (-(η : ℂ) * ∑ j : Fin d, ((u j : ℂ) + Complex.I * (v j : ℂ)) ^ 2).re =
          (∑ j : Fin d, η * (v j) ^ 2) + ∑ j : Fin d, (-η * (u j) ^ 2) := by
        have hterm : -(η : ℂ) * ∑ j : Fin d, ((u j : ℂ) + Complex.I * (v j : ℂ)) ^ 2 =
            (((∑ j : Fin d, η * (v j) ^ 2) + ∑ j : Fin d, (-η * (u j) ^ 2) : ℝ) : ℂ) +
              ((-2 * η * ∑ j : Fin d, u j * v j : ℝ) : ℂ) * Complex.I := by
          push_cast
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc -(η : ℂ) * ((u j : ℂ) + Complex.I * (v j : ℂ)) ^ 2
              = -(η : ℂ) * (u j : ℂ) ^ 2 - (η : ℂ) * Complex.I ^ 2 * (v j : ℂ) ^ 2 +
                  (-2 * (η : ℂ) * ((u j : ℂ) * (v j : ℂ))) * Complex.I := by ring
            _ = (η : ℂ) * (v j : ℂ) ^ 2 + -(η : ℂ) * (u j : ℂ) ^ 2 +
                  -2 * (η : ℂ) * ((u j : ℂ) * (v j : ℂ)) * Complex.I := by
                rw [Complex.I_sq]; ring
        rw [hterm]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [hre]
      refine add_le_add ?_ le_rfl
      calc ∑ j : Fin d, η * (v j) ^ 2
          ≤ ∑ _j : Fin d, η * B ^ 2 := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv j) 2) hη.le
        _ = (d : ℝ) * η * B ^ 2 := by simp [mul_assoc]
    dsimp only [H]; rw [norm_mul, norm_mul]
    calc ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin d, ((u j : ℂ) + Complex.I * (v j : ℂ)) * (ξ j : ℂ))‖ *
          ‖G (fun j ↦ (u j : ℂ) + Complex.I * (v j : ℂ))‖ *
          ‖Complex.exp (-(η : ℂ) * ∑ j : Fin d, ((u j : ℂ) + Complex.I * (v j : ℂ)) ^ 2)‖
        ≤ (Real.exp (2 * Real.pi * B * Sξ) * (C₁ * Real.exp (|t + 1| * R_v))) *
            (Real.exp ((d : ℝ) * η * B ^ 2) * ∏ j : Fin d, Real.exp (-η * (u j) ^ 2)) :=
          mul_le_mul (mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity))
            hn3 (norm_nonneg _) (by positivity)
      _ = M * ∏ j : Fin d, Real.exp (-η * (u j) ^ 2) := by dsimp only [M]; ring
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [Real.fourier_eq', ← hmp.integral_comp e.measurableEmbedding,
    ← hmp.integral_comp e.measurableEmbedding]
  have hlhs : (fun u : Fin d → ℝ ↦
      Complex.exp (((-2 * Real.pi * ⟪e u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        gaussianDamped G η (e u)) =
      fun u : Fin d → ℝ ↦ H (fun j ↦ (u j : ℂ)) := by
    ext u; dsimp only [gaussianDamped, H]; simp only [smul_eq_mul, ← mul_assoc]
    congr 2
    have hinner : ⟪e u, ξ⟫_ℝ = ∑ j : Fin d, u j * ξ j := by
      simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum]
    ring
  have hrhs : (fun u : Fin d → ℝ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin d, (((e u) j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ)) *
        G (fun j ↦ ((e u) j : ℂ) - Complex.I * (y j : ℂ)) *
        Complex.exp (-(η : ℂ) * ∑ j : Fin d, (((e u) j : ℂ) - Complex.I * (y j : ℂ)) ^ 2)) =
      fun u : Fin d → ℝ ↦ H (fun j ↦ (u j : ℂ) + Complex.I * ((-y j : ℝ) : ℂ)) := by
    ext u; dsimp only [H]
    have harg : ∀ j : Fin d, ((e u) j : ℂ) - Complex.I * (y j : ℂ) =
        (u j : ℂ) + Complex.I * ((-y j : ℝ) : ℂ) := fun j ↦ by
      simp [e, sub_eq_add_neg]
    simp_rw [harg]
  change (∫ u : Fin d → ℝ,
      Complex.exp (((-2 * Real.pi * ⟪e u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        gaussianDamped G η (e u)) =
    ∫ u : Fin d → ℝ,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin d, (((e u) j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ)) *
        G (fun j ↦ ((e u) j : ℂ) - Complex.I * (y j : ℂ)) *
        Complex.exp (-(η : ℂ) * ∑ j : Fin d, (((e u) j : ℂ) - Complex.I * (y j : ℂ)) ^ 2)
  rw [hlhs, hrhs]
  exact integral_pi_shift_imag_of_entire_gaussian_decay hη hH_diff hH_bd (fun j ↦ -y j)

private lemma norm_fourier_gaussianDamped_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {G : (Fin d → ℂ) → ℂ} {ε C_ε : ℝ} (hε : 0 < ε) (hC_ε : 0 < C_ε)
    (hG : HasExpTypeOnBand t G)
    (hbd_ε : ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖G (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ))‖ ≤ C_ε * Real.exp ((t + ε) * ‖y‖))
    {η : ℝ} (hη : 0 < η) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) ((t + 2 * ε) / (2 * Real.pi))) :
    ‖𝓕 (gaussianDamped G η) ξ‖ ≤
      C_ε * (Real.sqrt (Real.pi / η)) ^ d * Real.exp (-ε ^ 2 / (4 * η)) := by
  have hξ_gt : (t + 2 * ε) / (2 * Real.pi) < ‖ξ‖ := by
    simpa [mem_closedBall, dist_zero_right] using hξ
  have hξ_pos : 0 < ‖ξ‖ := lt_trans (by positivity) hξ_gt
  have h2pi_gt : t + 2 * ε < 2 * Real.pi * ‖ξ‖ := by
    nlinarith [(div_lt_iff₀ Real.two_pi_pos).mp hξ_gt]
  let Δ : ℝ := 2 * Real.pi * ‖ξ‖ - (t + ε)
  have hΔ_gt : ε < Δ := by dsimp only [Δ]; linarith
  have hΔ_pos : 0 < Δ := hε.trans hΔ_gt
  let s : ℝ := Δ / (2 * η) / ‖ξ‖
  have hs_pos : 0 < s := by positivity
  let y : EuclideanSpace ℝ (Fin d) := s • ξ
  have hy_norm : ‖y‖ = Δ / (2 * η) := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact div_mul_cancel₀ _ hξ_pos.ne'
  have hy_inner : ⟪y, ξ⟫_ℝ = (Δ / (2 * η)) * ‖ξ‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp only [s]; field_simp [hξ_pos.ne']
  rw [fourier_gaussianDamped_shift hG hη ξ y]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ)) *
          G (fun j ↦ (x j : ℂ) - Complex.I * (y j : ℂ)) *
          Complex.exp (-(η : ℂ) * ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) ^ 2)‖ ≤
        (C_ε * Real.exp (-ε ^ 2 / (4 * η))) * Real.exp (-η * ‖x‖ ^ 2) := fun x ↦ by
    rw [norm_mul, norm_mul]
    have hn1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ))‖ =
        Real.exp (-2 * Real.pi * ⟪y, ξ⟫_ℝ) := by
      rw [Complex.norm_exp]; congr 1
      have hinner : ⟪y, ξ⟫_ℝ = ∑ j : Fin d, y j * ξ j := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hterm : -2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ) =
          ((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) +
            ((-2 * Real.pi * ∑ j : Fin d, x j * ξ j : ℝ) : ℂ) * Complex.I := by
        rw [hinner]; push_cast
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc -2 * (Real.pi : ℂ) * Complex.I * (((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I ^ 2 * ((y j : ℂ) * (ξ j : ℂ)) +
                (-2 * (Real.pi : ℂ) * ((x j : ℂ) * (ξ j : ℂ))) * Complex.I := by ring
          _ = -2 * (Real.pi : ℂ) * ((y j : ℂ) * (ξ j : ℂ)) +
                -2 * (Real.pi : ℂ) * ((x j : ℂ) * (ξ j : ℂ)) * Complex.I := by
              rw [Complex.I_sq]; ring
      rw [hterm]; simp
    have hn2 : ‖G (fun j ↦ (x j : ℂ) - Complex.I * (y j : ℂ))‖ ≤
        C_ε * Real.exp ((t + ε) * ‖y‖) := by
      have harg : (fun j : Fin d ↦ (x j : ℂ) - Complex.I * (y j : ℂ)) =
          fun j : Fin d ↦ (x j : ℂ) + Complex.I * (((-y) j : ℝ) : ℂ) := by
        ext j; simp [sub_eq_add_neg]
      rw [harg]; simpa [norm_neg] using hbd_ε x (-y)
    have hn3 : ‖Complex.exp (-(η : ℂ) *
        ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) ^ 2)‖ =
        Real.exp (η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2) := by
      rw [Complex.norm_exp]; congr 1
      have hterm : -(η : ℂ) * ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) ^ 2 =
          ((η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2 : ℝ) : ℂ) +
            ((2 * η * ∑ j : Fin d, x j * y j : ℝ) : ℂ) * Complex.I := by
        rw [EuclideanSpace.norm_sq_eq y, EuclideanSpace.norm_sq_eq x]
        simp only [Real.norm_eq_abs, sq_abs]
        push_cast
        simp only [Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc -(η : ℂ) * ((x j : ℂ) + -(Complex.I * (y j : ℂ))) ^ 2
            = -(η : ℂ) * Complex.I ^ 2 * (y j : ℂ) ^ 2 + -(η : ℂ) * (x j : ℂ) ^ 2 +
                2 * (η : ℂ) * ((x j : ℂ) * (y j : ℂ)) * Complex.I := by ring
          _ = (η : ℂ) * (y j : ℂ) ^ 2 + -((η : ℂ) * (x j : ℂ) ^ 2) +
                2 * (η : ℂ) * ((x j : ℂ) * (y j : ℂ)) * Complex.I := by
              rw [Complex.I_sq]; ring
      rw [hterm]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [hn1, hn3]
    have hexp_eq : Real.exp (-2 * Real.pi * ⟪y, ξ⟫_ℝ) *
        (C_ε * Real.exp ((t + ε) * ‖y‖)) * Real.exp (η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2) =
        C_ε * Real.exp (-Δ ^ 2 / (4 * η)) * Real.exp (-η * ‖x‖ ^ 2) := by
      have hcomb : (-2 * Real.pi * ⟪y, ξ⟫_ℝ) + ((t + ε) * ‖y‖) + (η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2) =
          (-Δ ^ 2 / (4 * η)) + (-η * ‖x‖ ^ 2) := by
        rw [hy_norm, hy_inner]
        have hΔ_def : 2 * Real.pi * ‖ξ‖ = Δ + (t + ε) := by dsimp only [Δ]; ring
        have h1 : -2 * Real.pi * (Δ / (2 * η) * ‖ξ‖) = -(2 * Real.pi * ‖ξ‖) * (Δ / (2 * η)) := by
          ring
        rw [h1, hΔ_def]; field_simp [hη.ne']; ring
      calc Real.exp (-2 * Real.pi * ⟪y, ξ⟫_ℝ) *
            (C_ε * Real.exp ((t + ε) * ‖y‖)) * Real.exp (η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2)
          = C_ε * (Real.exp (-2 * Real.pi * ⟪y, ξ⟫_ℝ) *
              Real.exp ((t + ε) * ‖y‖) * Real.exp (η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2)) := by ring
        _ = C_ε * Real.exp ((-2 * Real.pi * ⟪y, ξ⟫_ℝ) +
              ((t + ε) * ‖y‖) + (η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = C_ε * Real.exp (-Δ ^ 2 / (4 * η)) * Real.exp (-η * ‖x‖ ^ 2) := by
            rw [hcomb, Real.exp_add, mul_assoc]
    have hexp_le : Real.exp (-Δ ^ 2 / (4 * η)) ≤ Real.exp (-ε ^ 2 / (4 * η)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ε ^ 2 ≤ Δ ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    calc Real.exp (-2 * Real.pi * ⟪y, ξ⟫_ℝ) *
          ‖G (fun j ↦ (x j : ℂ) - Complex.I * (y j : ℂ))‖ *
          Real.exp (η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2)
        ≤ Real.exp (-2 * Real.pi * ⟪y, ξ⟫_ℝ) *
            (C_ε * Real.exp ((t + ε) * ‖y‖)) * Real.exp (η * ‖y‖ ^ 2 - η * ‖x‖ ^ 2) := by
          gcongr
      _ = C_ε * Real.exp (-Δ ^ 2 / (4 * η)) * Real.exp (-η * ‖x‖ ^ 2) := hexp_eq
      _ ≤ (C_ε * Real.exp (-ε ^ 2 / (4 * η))) * Real.exp (-η * ‖x‖ ^ 2) := by gcongr
  have hint_dom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (C_ε * Real.exp (-ε ^ 2 / (4 * η))) * Real.exp (-η * ‖x‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq d hη).const_mul _
  have hcont_int : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ)) *
        G (fun j ↦ (x j : ℂ) - Complex.I * (y j : ℂ)) *
        Complex.exp (-(η : ℂ) * ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) ^ 2)) := by
    have hcoord : ∀ j : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        (x j : ℂ) - Complex.I * (y j : ℂ)) :=
      fun j ↦ (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).sub
        continuous_const
    have hg_c : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        G (fun j ↦ (x j : ℂ) - Complex.I * (y j : ℂ))) :=
      hG.differentiable.continuous.comp (continuous_pi hcoord)
    have hsum_cont : ∀ (f : Fin d → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ j, Continuous (f j)) → Continuous (fun x ↦ ∑ j : Fin d, f j x) := by
      classical
      intro f hf
      have hgen : ∀ s : Finset (Fin d), Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
        intro s
        induction s using Finset.induction with
        | empty => simp [continuous_const]
        | insert a s has ih =>
          have hfn : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x := by
            ext x; exact Finset.sum_insert has
          exact hfn ▸ (hf a).add ih
      exact hgen Finset.univ
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (hsum_cont _ fun j ↦ (hcoord j).mul continuous_const))
    have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(η : ℂ) * ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) ^ 2)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (hsum_cont _ fun j ↦ (hcoord j).pow 2))
    exact (hc1.mul hg_c).mul hc2
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ)) *
        G (fun j ↦ (x j : ℂ) - Complex.I * (y j : ℂ)) *
        Complex.exp (-(η : ℂ) * ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) ^ 2)‖) volume :=
    hint_dom.mono' hcont_int.norm.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
  calc ‖∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) * (ξ j : ℂ)) *
            G (fun j ↦ (x j : ℂ) - Complex.I * (y j : ℂ)) *
            Complex.exp (-(η : ℂ) * ∑ j : Fin d, ((x j : ℂ) - Complex.I * (y j : ℂ)) ^ 2)‖
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          (C_ε * Real.exp (-ε ^ 2 / (4 * η))) * Real.exp (-η * ‖x‖ ^ 2) :=
        (norm_integral_le_integral_norm _).trans (integral_mono hint_lhs hint_dom hpt)
    _ = (C_ε * Real.exp (-ε ^ 2 / (4 * η))) * (Real.sqrt (Real.pi / η)) ^ d := by
        rw [integral_const_mul, integral_exp_neg_mul_norm_sq]
    _ = C_ε * (Real.sqrt (Real.pi / η)) ^ d * Real.exp (-ε ^ 2 / (4 * η)) := by ring

end ConverseHelpers

/-! ### 3. Converse and Two-Way Multivariate $L^p$ Paley–Wiener–Schwartz Theorem -/

/-- **Converse multivariate $L^p$ Paley–Wiener–Schwartz theorem**: for `d : ℕ`, `1 ≤ p ≤ ∞`, and
`t ≥ 0`, if `G : (Fin d → ℂ) → ℂ` satisfies `Complex.HasExpTypeOnBand t G` and agrees almost
everywhere on `EuclideanSpace ℝ (Fin d)` with `f : Lp ℂ p volume`, then the tempered distributional
Fourier transform `𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))` vanishes outside
`Metric.closedBall 0 (t / (2 * Real.pi))`. -/
theorem isVanishingOn_fourier_of_entire_exponentialType_memLp {d : ℕ} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t) {G : (Fin d → ℂ) → ℂ}
    (hG : HasExpTypeOnBand t G)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfG : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, f x = G (fun j ↦ (x j : ℂ))) :
    IsVanishingOn (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
      𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (t / (2 * Real.pi)))ᶜ := by
  intro φ hφ
  obtain ⟨δ, hδ_pos, hφ_gap⟩ := exists_pos_gap_of_subset_compl_closedBall
    (isClosed_tsupport _) hφ
  let ε : ℝ := Real.pi * δ
  have hε_pos : 0 < ε := by positivity
  have hrad_eq : (t + 2 * ε) / (2 * Real.pi) = t / (2 * Real.pi) + δ := by
    dsimp only [ε]; field_simp [Real.pi_pos.ne']
  have hφ_tsupp : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((t + 2 * ε) / (2 * Real.pi)))ᶜ := by
    rwa [hrad_eq]
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := ((hasExpTypeOnBand_iff t G).mp hG).2 1 one_pos
  have hG_real_bd : ∀ x : EuclideanSpace ℝ (Fin d), ‖G (fun j ↦ (x j : ℂ))‖ ≤ C₁ := fun x ↦ by
    simpa using hbd₁ x 0
  obtain ⟨C_ε, hC_ε_pos, hbd_ε⟩ := ((hasExpTypeOnBand_iff t G).mp hG).2 ε hε_pos
  let η : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by dsimp only [η]; positivity
  have hg_cont : ∀ n : ℕ, Continuous (gaussianDamped G (η n)) := fun n ↦ by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ G (fun j ↦ (x j : ℂ))) :=
      hG.differentiable.continuous.comp (continuous_pi fun j ↦
        Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Real.exp (-η n * ‖x‖ ^ 2) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))
    have hmul : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        G (fun j ↦ (x j : ℂ)) * (Real.exp (-η n * ‖x‖ ^ 2) : ℂ)) := h1.mul h2
    exact hmul.congr fun x ↦ (gaussianDamped_eq_mul_ofReal_exp G (η n) x).symm
  have hg_int : ∀ n : ℕ, Integrable (gaussianDamped G (η n)) volume := fun n ↦ by
    refine ((integrable_exp_neg_mul_norm_sq d (hη_pos n)).const_mul C₁).mono'
      (hg_cont n).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [gaussianDamped_eq_mul_ofReal_exp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hG_real_bd x) (Real.exp_pos _).le
  have hparseval : ∀ n : ℕ,
      (∫ x : EuclideanSpace ℝ (Fin d), (𝓕 φ) x • gaussianDamped G (η n) x) =
        ∫ ξ : EuclideanSpace ℝ (Fin d), φ ξ • 𝓕 (gaussianDamped G (η n)) ξ := fun n ↦ by
    have hg_mem : MemLp (gaussianDamped G (η n)) 1 volume :=
      (memLp_one_iff_integrable).mpr (hg_int n)
    let gLp : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      hg_mem.toLp (gaussianDamped G (η n))
    have h1 : 𝓕 (gLp : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) φ =
        ∫ x : EuclideanSpace ℝ (Fin d), (𝓕 φ) x • gaussianDamped G (η n) x := by
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hx; rw [hx]
    have h2 : 𝓕 (gLp : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) φ =
        ∫ ξ : EuclideanSpace ℝ (Fin d), φ ξ • 𝓕 (gaussianDamped G (η n)) ξ :=
      MeasureTheory.Lp.fourier_toTemperedDistribution_apply gLp (hg_int n) hg_mem.coeFn_toLp φ
    exact h1.symm.trans h2
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      ∫ x : EuclideanSpace ℝ (Fin d), (𝓕 φ) x • gaussianDamped G (η n) x)
      atTop (𝓝 ((𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) φ)) := by
    have htarget : (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) φ =
        ∫ x : EuclideanSpace ℝ (Fin d), (𝓕 φ) x • G (fun j ↦ (x j : ℂ)) := by
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hfG] with x hx; rw [hx]
    rw [htarget]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖(𝓕 φ) x‖ * C₁)
      (fun n ↦ ((𝓕 φ).continuous.smul (hg_cont n)).aestronglyMeasurable)
      (((𝓕 φ).integrable (μ := volume)).norm.mul_const C₁)
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_smul, gaussianDamped_eq_mul_ofReal_exp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-η n * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hη_pos n, sq_nonneg ‖x‖])
      calc ‖(𝓕 φ) x‖ * (‖G (fun j ↦ (x j : ℂ))‖ * Real.exp (-η n * ‖x‖ ^ 2))
          ≤ ‖(𝓕 φ) x‖ * (C₁ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hG_real_bd x) hexp_le (Real.exp_pos _).le hC₁_pos.le) (norm_nonneg _)
        _ = ‖(𝓕 φ) x‖ * C₁ := by ring
    · simp_rw [gaussianDamped_eq_mul_ofReal_exp]
      have hη0 : Tendsto η atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div _
      have hexp1 : Tendsto (fun n : ℕ ↦ (Real.exp (-η n * ‖x‖ ^ 2) : ℂ)) atTop (𝓝 1) := by
        have hre : Tendsto (fun n : ℕ ↦ Real.exp (-η n * ‖x‖ ^ 2)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦ -η n * ‖x‖ ^ 2) atTop (𝓝 0) := by
            simpa using (hη0.neg).mul_const (‖x‖ ^ 2)
          simpa [Function.comp_def, Real.exp_zero] using
            Real.continuous_exp.continuousAt.tendsto.comp h0
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hre
      have hmul : Tendsto (fun n : ℕ ↦
          G (fun j ↦ (x j : ℂ)) * (Real.exp (-η n * ‖x‖ ^ 2) : ℂ)) atTop
          (𝓝 (G (fun j ↦ (x j : ℂ)))) := by
        simpa using (tendsto_const_nhds (x := G (fun j ↦ (x j : ℂ)))).mul hexp1
      exact (tendsto_const_nhds (x := (𝓕 φ) x)).smul hmul
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ∫ ξ : EuclideanSpace ℝ (Fin d), φ ξ • 𝓕 (gaussianDamped G (η n)) ξ)
      atTop (𝓝 0) := by
    let a : ℝ := ε ^ 2 / 4
    have ha_pos : 0 < a := by positivity
    let Iφ : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), ‖φ ξ‖
    let K : ℝ := Iφ * C_ε * (Real.sqrt Real.pi * a⁻¹) ^ d
    have hupper_lim : Tendsto
        (fun n : ℕ ↦ K * ((a * ((n : ℝ) + 1)) ^ d * Real.exp (-(a * ((n : ℝ) + 1)))))
        atTop (𝓝 0) := by
      have hseq : Tendsto (fun n : ℕ ↦ a * ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop ha_pos
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hseq).const_mul K
    refine squeeze_zero_norm (fun n ↦ ?_) hupper_lim
    let B_n : ℝ := C_ε * (Real.sqrt (Real.pi / η n)) ^ d * Real.exp (-ε ^ 2 / (4 * η n))
    have hpt_ξ : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖φ ξ • 𝓕 (gaussianDamped G (η n)) ξ‖ ≤ ‖φ ξ‖ * B_n := fun ξ ↦ by
      by_cases hξ : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ((t + 2 * ε) / (2 * Real.pi))
      · have hφ0 : φ ξ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hφ_tsupp hm hξ
        simp [hφ0]
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          (norm_fourier_gaussianDamped_le ht hε_pos hC_ε_pos hG hbd_ε (hη_pos n) hξ)
          (norm_nonneg _)
    have hint_φ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖φ ξ‖ * B_n) volume :=
      (φ.integrable (μ := volume)).norm.mul_const B_n
    have hint_prod : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖φ ξ • 𝓕 (gaussianDamped G (η n)) ξ‖) volume := by
      have hf_cont : Continuous (𝓕 (gaussianDamped G (η n))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (hg_int n)
      exact hint_φ.mono' (φ.continuous.smul hf_cont).norm.aestronglyMeasurable
        (.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_ξ ξ)
    have hBn_le : B_n ≤ C_ε * (Real.sqrt Real.pi * a⁻¹) ^ d *
        ((a * ((n : ℝ) + 1)) ^ d * Real.exp (-(a * ((n : ℝ) + 1)))) := by
      have hdiv : Real.pi / η n = Real.pi * ((n : ℝ) + 1) := by
        dsimp only [η]; rw [div_inv_eq_mul]
      have hsqrt : Real.sqrt (Real.pi / η n) ≤
          (Real.sqrt Real.pi * a⁻¹) * (a * ((n : ℝ) + 1)) := by
        rw [hdiv, Real.sqrt_mul Real.pi_pos.le]
        have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hsq_le : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        calc Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1)
            ≤ Real.sqrt Real.pi * ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _)
          _ = (Real.sqrt Real.pi * a⁻¹) * (a * ((n : ℝ) + 1)) := by
              field_simp [ha_pos.ne']
      have hexp_eq : -ε ^ 2 / (4 * η n) = -(a * ((n : ℝ) + 1)) := by
        dsimp only [η, a]; field_simp
      calc B_n
          ≤ C_ε * ((Real.sqrt Real.pi * a⁻¹) * (a * ((n : ℝ) + 1))) ^ d *
              Real.exp (-(a * ((n : ℝ) + 1))) := by
            dsimp only [B_n]; rw [hexp_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt d) hC_ε_pos.le)
              (Real.exp_pos _).le
        _ = C_ε * (Real.sqrt Real.pi * a⁻¹) ^ d *
              ((a * ((n : ℝ) + 1)) ^ d * Real.exp (-(a * ((n : ℝ) + 1)))) := by
            rw [mul_pow]; ring
    have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ ↦ norm_nonneg _
    calc ‖∫ ξ : EuclideanSpace ℝ (Fin d), φ ξ • 𝓕 (gaussianDamped G (η n)) ξ‖
        ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), ‖φ ξ‖ * B_n :=
          (norm_integral_le_integral_norm _).trans (integral_mono hint_prod hint_φ hpt_ξ)
      _ = Iφ * B_n := integral_mul_const B_n _
      _ ≤ Iφ * (C_ε * (Real.sqrt Real.pi * a⁻¹) ^ d *
            ((a * ((n : ℝ) + 1)) ^ d * Real.exp (-(a * ((n : ℝ) + 1))))) :=
          mul_le_mul_of_nonneg_left hBn_le hIφ_nn
      _ = K * ((a * ((n : ℝ) + 1)) ^ d * Real.exp (-(a * ((n : ℝ) + 1)))) := by
          dsimp only [K]; ring
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (hparseval n).symm)

/-- **Two-way $L^p(\mathbb{R}^d)$ Paley–Wiener–Schwartz characterization**: for `d : ℕ`,
`1 ≤ p ≤ ∞`, `t ≥ 0`, and `f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))`, the tempered
Fourier transform `𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))` vanishes outside
`Metric.closedBall 0 (t / (2 * Real.pi))` if and only if `f` agrees almost everywhere on
`EuclideanSpace ℝ (Fin d)` with an entire function `G : (Fin d → ℂ) → ℂ` of Euclidean exponential
type at most `t` (`Complex.HasExpTypeOnBand t G`). -/
theorem isVanishingOn_fourier_iff_exists_hasExpTypeOnBand {d : ℕ} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsVanishingOn (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
      𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (t / (2 * Real.pi)))ᶜ ↔
      ∃ G : (Fin d → ℂ) → ℂ, HasExpTypeOnBand t G ∧
        (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, f x = G (fun j ↦ (x j : ℂ))) :=
  ⟨exists_entire_hasExpTypeOnBand_of_isVanishingOn_fourier ht f,
    fun ⟨_, hG, hfG⟩ ↦ isVanishingOn_fourier_of_entire_exponentialType_memLp ht hG f hfG⟩

/-- **Distributional Fourier support inclusion under Euclidean exponential type**: if `t ≥ 0`,
`G : (Fin d → ℂ) → ℂ` satisfies `Complex.HasExpTypeOnBand t G`, and `G` agrees almost everywhere on
`EuclideanSpace ℝ (Fin d)` with `f : Lp ℂ p volume` (`1 ≤ p ≤ ∞`), then the distributional support
`dsupport (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)))` is contained in
`Metric.closedBall 0 (t / (2 * Real.pi))`. -/
theorem dsupport_fourier_subset_closedBall_of_hasExpTypeOnBand {d : ℕ} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t) {G : (Fin d → ℂ) → ℂ}
    (hG : HasExpTypeOnBand t G)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfG : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, f x = G (fun j ↦ (x j : ℂ))) :
    dsupport (𝓕 (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (t / (2 * Real.pi)) := fun ξ hξ ↦
  (Distribution.mem_dsupport_iff ξ).mp hξ _
    (isVanishingOn_fourier_of_entire_exponentialType_memLp ht hG f hfG) isClosed_closedBall

/-! ### 4. Zero-Exponential-Type $L^p$ Vanishing (`1 ≤ p < ∞`) and `p = ∞` Sharpness -/

section ZeroTypeHelpers

private lemma const_on_pi_of_coord_const {n : ℕ} {F : (Fin n → ℝ) → ℂ}
    (hcoord : ∀ (x : Fin n → ℝ) (j : Fin n) (u : ℝ), F (Function.update x j u) = F x)
    (x : Fin n → ℝ) : F x = F 0 := by
  induction n with
  | zero => exact congrArg F (Subsingleton.elim x 0)
  | succ n ih =>
    have h0 : F x = F (Fin.cons 0 (Fin.tail x)) := by
      rw [← hcoord x 0 0]; congr 1; ext j
      exact Fin.cases (by simp) (fun k ↦ by simp [Fin.tail]) j
    let F' : (Fin n → ℝ) → ℂ := fun y ↦ F (Fin.cons 0 y)
    have hF' : ∀ (y : Fin n → ℝ) (k : Fin n) (u : ℝ), F' (Function.update y k u) = F' y :=
      fun y k u ↦ by
        have hup : Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) (Function.update y k u) =
            Function.update (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) y) k.succ u := by
          ext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
          · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero k).symm, Fin.cons_zero]
          · simp only [Fin.cons_succ]
            by_cases hmk : m = k
            · subst hmk; rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hmk,
                Function.update_of_ne (mt Fin.succ_inj.mp hmk), Fin.cons_succ]
        dsimp only [F']; rw [hup, hcoord]
    have htail : F' (Fin.tail x) = F' 0 := ih hF' (Fin.tail x)
    have hcons0 : Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) (fun _ : Fin n ↦ (0 : ℝ)) =
        (0 : Fin (n + 1) → ℝ) := by
      ext j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
      · rfl
      · rfl
    rw [h0]; exact htail.trans (congrArg F hcons0)

private lemma eq_of_eq_on_real_entire {d : ℕ} {G₁ G₂ : (Fin d → ℂ) → ℂ}
    (hG₁ : Differentiable ℂ G₁) (hG₂ : Differentiable ℂ G₂)
    (hreal : ∀ x : Fin d → ℝ, G₁ (fun j ↦ (x j : ℂ)) = G₂ (fun j ↦ (x j : ℂ)))
    (z : Fin d → ℂ) : G₁ z = G₂ z := by
  let x : Fin d → ℝ := fun j ↦ (z j).re
  let y : Fin d → ℝ := fun j ↦ (z j).im
  let φ₁ : ℂ → ℂ := fun ζ ↦ G₁ (fun j ↦ (x j : ℂ) + ζ * (y j : ℂ))
  let φ₂ : ℂ → ℂ := fun ζ ↦ G₂ (fun j ↦ (x j : ℂ) + ζ * (y j : ℂ))
  have harg : Differentiable ℂ (fun ζ : ℂ ↦ fun j : Fin d ↦ (x j : ℂ) + ζ * (y j : ℂ)) :=
    differentiable_pi.mpr fun _ ↦
      (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  have hφ_real : ∀ s : ℝ, φ₁ (s : ℂ) = φ₂ (s : ℂ) := fun s ↦ by
    have hu : (fun j : Fin d ↦ (x j : ℂ) + (s : ℂ) * (y j : ℂ)) =
        fun j : Fin d ↦ ((x j + s * y j : ℝ) : ℂ) := by ext j; simp
    dsimp only [φ₁, φ₂]; rw [hu]; exact hreal (fun j ↦ x j + s * y j)
  have ht : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_ofReal.tendsto 0).comp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ ↦ one_div _),
      Eventually.of_forall fun _ ↦ by simp [Nat.cast_add_one_ne_zero]⟩
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), φ₁ ζ = φ₂ ζ :=
    ht.frequently (Frequently.of_forall fun n ↦ hφ_real ((n + 1 : ℝ)⁻¹))
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun ζ _ ↦ (hG₁.comp harg).analyticAt ζ) (fun ζ _ ↦ (hG₂.comp harg).analyticAt ζ)
    isPreconnected_univ (mem_univ (0 : ℂ)) hfreq (mem_univ Complex.I)
  have hz_eq : (fun j : Fin d ↦ (x j : ℂ) + Complex.I * (y j : ℂ)) = z := by
    ext j; have h := Complex.re_add_im (z j); dsimp only [x, y]; linear_combination h
  simpa [φ₁, φ₂, hz_eq] using heq

private lemma volume_univ_euclideanSpace_eq_top {d : ℕ} (hd : 0 < d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = ∞ := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hfin : (volume : Measure (Fin d → ℝ)) Set.univ = ∞ := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) Set.univ = ∞
    rw [Measure.pi_univ]
    simp [ENNReal.top_pow hd.ne']
  rw [← hfin, ← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ]

end ZeroTypeHelpers

/-- **Zero-exponential-type $L^p$ vanishing (`0 < d`, `1 ≤ p < ∞`)**: if `G : (Fin d → ℂ) → ℂ`
satisfies `Complex.HasExpTypeOnBand 0 G` and agrees almost everywhere on
`EuclideanSpace ℝ (Fin d)` with `f : Lp ℂ p volume` for `0 < d` and `1 ≤ p < ∞`, then `f = 0` and
`G = 0`. -/
theorem eq_zero_of_hasExpTypeOnBand_zero_memLp {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {G : (Fin d → ℂ) → ℂ}
    (hG : HasExpTypeOnBand 0 G)
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfG : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, f x = G (fun j ↦ (x j : ℂ))) :
    f = 0 ∧ G = 0 := by
  obtain ⟨C₁, -, hbd₁⟩ := ((hasExpTypeOnBand_iff 0 G).mp hG).2 1 one_pos
  have hG_real_bd : ∀ x : Fin d → ℝ, ‖G (fun j ↦ (x j : ℂ))‖ ≤ C₁ := fun x ↦ by
    simpa using hbd₁ (WithLp.toLp 2 x) 0
  have hcoord : ∀ (x : Fin d → ℝ) (j : Fin d) (u : ℝ),
      G (fun k ↦ (Function.update x j u k : ℂ)) = G (fun k ↦ (x k : ℂ)) := fun x j u ↦ by
    classical
    let g : ℂ → ℂ := fun w ↦ G (Function.update (fun k : Fin d ↦ (x k : ℂ)) j w)
    have hg_diff : Differentiable ℂ g :=
      hG.differentiable.comp (differentiable_pi.mpr fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Function.update_of_ne hkj, differentiable_const])
    have hg_real : ∀ s : ℝ, ‖g (s : ℂ)‖ ≤ C₁ * (1 + ‖(s : ℂ)‖) ^ 0 := fun s ↦ by
      have hup : Function.update (fun k : Fin d ↦ (x k : ℂ)) j (s : ℂ) =
          fun k : Fin d ↦ (Function.update x j s k : ℂ) := by
        ext k; by_cases hkj : k = j <;> simp [hkj]
      simpa [g, hup] using hG_real_bd (Function.update x j s)
    have hg_slow : HasSlowZeroExponentialTypeOne g := by
      rw [hasSlowZeroExponentialTypeOne_def]
      intro ε hε
      obtain ⟨C_ε, -, hbd_ε⟩ := ((hasExpTypeOnBand_iff 0 G).mp hG).2 ε hε
      refine ⟨0, C_ε, fun w ↦ ?_⟩
      let uLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x j w.re)
      let vLp : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j w.im
      have harg : Function.update (fun k : Fin d ↦ (x k : ℂ)) j w =
          fun k : Fin d ↦ (uLp k : ℂ) + Complex.I * (vLp k : ℂ) := by
        ext k; by_cases hkj : k = j
        · subst hkj
          simp [uLp, vLp]
          linear_combination (Complex.re_add_im w).symm
        · simp [uLp, vLp, hkj]
      have hv_norm : ‖vLp‖ = ‖w.im‖ := by
        simp [vLp]
      have h1 := hbd_ε uLp vLp
      rw [← harg, hv_norm, zero_add] at h1
      simpa [g] using h1
    obtain ⟨P, hP_deg, hP_eval⟩ :=
      exists_polynomial_of_differentiable_real_poly_growth hg_diff hg_real hg_slow
    have hP_const : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP_deg)
    have hg_eq : g (u : ℂ) = g (x j : ℂ) := by
      rw [hP_eval (u : ℂ), hP_eval (x j : ℂ), hP_const, Polynomial.eval_C, Polynomial.eval_C]
    have hl : g (u : ℂ) = G (fun k ↦ (Function.update x j u k : ℂ)) := by
      dsimp only [g]; congr 1; ext k
      by_cases hkj : k = j <;> simp [hkj]
    have hr : g (x j : ℂ) = G (fun k ↦ (x k : ℂ)) := by
      dsimp only [g]; congr 1; ext k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rwa [hl, hr] at hg_eq
  have hG_real_const : ∀ x : Fin d → ℝ, G (fun j ↦ (x j : ℂ)) = G 0 := fun x ↦ by
    have h1 := const_on_pi_of_coord_const (F := fun y : Fin d → ℝ ↦ G (fun j ↦ (y j : ℂ)))
      hcoord x
    have h0 : (fun j : Fin d ↦ (((0 : Fin d → ℝ) j : ℝ) : ℂ)) = 0 := by ext j; simp
    rwa [h0] at h1
  have hG_const : ∀ z : Fin d → ℂ, G z = G 0 :=
    eq_of_eq_on_real_entire hG.differentiable (differentiable_const (G 0)) hG_real_const
  have hf_const : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun _ : EuclideanSpace ℝ (Fin d) ↦ G 0 := by
    filter_upwards [hfG] with x hx; exact hx.trans (hG_const _)
  have hmem_const : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ G 0) p volume :=
    (Lp.memLp f).ae_eq hf_const
  have hG0 : G 0 = 0 := by
    rcases (MeasureTheory.memLp_const_iff hp_top).mp hmem_const with h0 | hfin
    · exact h0
    · exfalso; rw [volume_univ_euclideanSpace_eq_top hd] at hfin; exact lt_irrefl ∞ hfin
  have hG_zero : G = 0 := funext fun z ↦ (hG_const z).trans hG0
  have hf_zero : f = 0 := by
    rw [Lp.ext_iff]
    refine hf_const.trans ?_
    filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx
    rw [hG0, hx]; rfl
  exact ⟨hf_zero, hG_zero⟩

/-- **Sharpness of `p ≠ ∞` in zero-exponential-type $L^p$ vanishing**: on
`EuclideanSpace ℝ (Fin d)` at `p = ∞`, the constant function `1` satisfies
`Complex.HasExpTypeOnBand 0` and defines a nonzero element of `Lp ℂ ∞ volume`. -/
theorem exists_ne_zero_hasExpTypeOnBand_zero_memLp_top (d : ℕ) :
    ∃ (G : (Fin d → ℂ) → ℂ) (f : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      HasExpTypeOnBand 0 G ∧ f ≠ 0 ∧ G ≠ 0 ∧
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, f x = G (fun j ↦ (x j : ℂ)) := by
  let G : (Fin d → ℂ) → ℂ := fun _ ↦ 1
  have hmem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ∞ volume :=
    MeasureTheory.memLp_top_const (1 : ℂ)
  let f : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hmem.toLp (fun _ ↦ (1 : ℂ))
  have hG_ne : G ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hae : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) =ᵐ[volume]
        (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
      hmem.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero ℂ ∞ volume))
    have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = 0 := by
      have hset : {x : EuclideanSpace ℝ (Fin d) | (1 : ℂ) ≠ 0} = Set.univ := by simp
      rw [← hset]; exact ae_iff.mp hae
    have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact (hpos.trans_le (measure_mono (Set.subset_univ _))).ne' hvol0
  exact ⟨G, f, HasExpTypeOnBand.const le_rfl 1, hf_ne, hG_ne, hmem.coeFn_toLp⟩

end Complex
