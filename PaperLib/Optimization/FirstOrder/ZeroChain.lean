module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Chain Hard Functions and Progress-Index Complexity Bounds

Smooth nonconvex zero-chain hard functions on `EuclideanSpace ℝ (Fin d)` after Arjevani, Carmon,
Duchi, Foster, Srebro, and Woodworth, developing coordinate progress indices, the smooth cutoff
`arjevaniPsi` and Gaussian sigmoid `arjevaniPhi`, the `152`-smooth hard chain `arjevaniHardChain`
with global gap `12 * d`, coordinate gradient bound `23`, one-step progress propagation, unit
gradient lower bound prior to coordinate `d`, scaled objectives `arjevaniScaledChain`, and explicit
non-vacuity and sharpness witnesses.

## Main declarations

- `Optimization.progressIndex`, `Optimization.progressIndex_le_dim`,
  `Optimization.progressIndex_antitone`, `Optimization.progressIndex_smul`,
  `Optimization.progressIndex_le_of_support_subset`.
- `Optimization.arjevaniPsi`, `Optimization.arjevaniPhi`, `Optimization.arjevaniHardChain`,
  `Optimization.arjevaniHardChainGrad`, `Optimization.hasLipschitzGrad_arjevaniHardChain`,
  `Optimization.progressIndex_arjevaniHardChainGrad_le`,
  `Optimization.one_le_norm_arjevaniHardChainGrad`.
- `Optimization.scaledFun`, `Optimization.arjevaniScaledChain`,
  `Optimization.arjevaniScaledChainGrad`, `Optimization.hasLipschitzGrad_arjevaniScaledChain`,
  `Optimization.exists_arjevaniHardChain_sharpness_dimTwo`.

## References

* Yidong Wu, Luo Luo, *Optimal Asynchronous Stochastic Nonconvex Optimization under Heavy-Tailed
  Noise*, arXiv:2601.19379 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Optimization

/-! ### 1. Coordinate Progress Index -/

section ProgressIndex

/-- The 1-based maximum coordinate index `i.val + 1` of `x : EuclideanSpace ℝ (Fin d)` where
`|x i| > α`, returning `0` if `|x i| ≤ α` for all `i : Fin d`. -/
@[expose] def progressIndex (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  (Finset.univ.filter (fun i : Fin d ↦ α < |x i|)).sup (fun i ↦ i.val + 1)

/-- Definitional formula for `Optimization.progressIndex`. -/
theorem progressIndex_def (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    progressIndex α x =
      (Finset.univ.filter (fun i : Fin d ↦ α < |x i|)).sup (fun i ↦ i.val + 1) :=
  rfl

/-- On the zero-dimensional Euclidean space `Fin 0`, `progressIndex` is always `0`. -/
@[simp, grind =]
theorem progressIndex_zero_dim (α : ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    progressIndex α x = 0 := by
  simp [progressIndex_def]

/-- For `0 ≤ α`, the progress index of the zero vector is `0`. -/
@[simp, grind =]
theorem progressIndex_zero_vec {d : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    progressIndex α (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [progressIndex_def]
  have hemp : Finset.univ.filter (fun i : Fin d ↦ α < |(0 : EuclideanSpace ℝ (Fin d)) i|) = ∅ := by
    ext i; simp [not_lt.mpr hα]
  rw [hemp, Finset.sup_empty]; rfl

/-- The progress index never exceeds the ambient dimension `d`. -/
theorem progressIndex_le_dim (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    progressIndex α x ≤ d := by rw [progressIndex_def]; exact Finset.sup_le fun i _ ↦ i.isLt

/-- Any coordinate exceeding threshold `α` gives a lower bound on `progressIndex α x`. -/
theorem le_progressIndex_of_abs_lt {α : ℝ} {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hi : α < |x i|) : i.val + 1 ≤ progressIndex α x := by
  rw [progressIndex_def]; refine Finset.le_sup (f := fun j : Fin d ↦ j.val + 1) ?_
  rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, hi⟩

/-- `progressIndex α x = 0` if and only if all coordinates satisfy `|x i| ≤ α`. -/
theorem progressIndex_eq_zero_iff {α : ℝ} {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    progressIndex α x = 0 ↔ ∀ i : Fin d, |x i| ≤ α := by
  constructor
  · intro h i; by_contra! hlt; have := le_progressIndex_of_abs_lt hlt; omega
  · intro h; rw [progressIndex_def]
    have hemp : Finset.univ.filter (fun i : Fin d ↦ α < |x i|) = ∅ := by
      ext i; simp [not_lt.mpr (h i)]
    rw [hemp, Finset.sup_empty]; rfl

/-- Every coordinate at or past `progressIndex α x` has magnitude at most `α`. -/
theorem abs_le_of_progressIndex_le {α : ℝ} {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hi : progressIndex α x ≤ i.val) : |x i| ≤ α := by
  by_contra! hlt; have := le_progressIndex_of_abs_lt hlt; omega

/-- `progressIndex α x ≤ s` if and only if every coordinate at 0-based index `i.val ≥ s` has
magnitude at most `α`. -/
theorem progressIndex_le_iff {α : ℝ} {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {s : ℕ} :
    progressIndex α x ≤ s ↔ ∀ i : Fin d, s ≤ i.val → |x i| ≤ α := by
  refine ⟨fun h i hi ↦ abs_le_of_progressIndex_le i (h.trans hi), fun h ↦ ?_⟩
  rw [progressIndex_def]; refine Finset.sup_le fun i hi ↦ ?_
  by_contra hlt; linarith [(Finset.mem_filter.mp hi).2, h i (by omega)]

/-- If `progressIndex α x > 0`, there is a witness coordinate `i` attaining
`i.val + 1 = progressIndex α x` with `α < |x i|`. -/
theorem exists_abs_gt_of_pos_progressIndex {α : ℝ} {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hpos : 0 < progressIndex α x) :
    ∃ i : Fin d, i.val + 1 = progressIndex α x ∧ α < |x i| := by
  classical
  let s : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ α < |x i|)
  have hs : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro hemp
    have hzero : progressIndex α x = 0 := by
      rw [progressIndex_def]; change s.sup (fun i : Fin d ↦ i.val + 1) = 0
      rw [hemp, Finset.sup_empty]; rfl
    omega
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_mem_eq_sup s hs (fun j : Fin d ↦ j.val + 1)
  exact ⟨i, by rw [progressIndex_def]; exact hi_max.symm, (Finset.mem_filter.mp hi_mem).2⟩

/-- `progressIndex α x` is antitone in the threshold `α`. -/
theorem progressIndex_antitone {α β : ℝ} {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hαβ : α ≤ β) :
    progressIndex β x ≤ progressIndex α x := by
  rw [progressIndex_def, progressIndex_def]; refine Finset.sup_mono fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hαβ.trans_lt hi.2⟩

/-- Positive scalar rescaling shifts the progress-index threshold inversely. -/
theorem progressIndex_smul {c α : ℝ} (hc : 0 < c) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    progressIndex α (c • x) = progressIndex (α / c) x := by
  rw [progressIndex_def, progressIndex_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos hc, div_lt_iff₀' hc]

/-- For `0 ≤ α`, scaling any vector by `0` yields progress index `0`. -/
theorem progressIndex_zero_smul {α : ℝ} (hα : 0 ≤ α) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    progressIndex α ((0 : ℝ) • x) = 0 := by rw [zero_smul, progressIndex_zero_vec hα]

/-- Pointwise implication between active-coordinate predicates implies progress-index ordering. -/
theorem progressIndex_le_of_abs_lt_imp {α β : ℝ} {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (himp : ∀ i : Fin d, α < |x i| → β < |y i|) : progressIndex α x ≤ progressIndex β y := by
  rw [progressIndex_def]; refine Finset.sup_le fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi; exact le_progressIndex_of_abs_lt (himp i hi.2)

/-- For `0 ≤ α`, support inclusion `Function.support ⇑x ⊆ Function.support ⇑y` yields
`progressIndex α x ≤ progressIndex 0 y`. -/
theorem progressIndex_le_of_support_subset {α : ℝ} (hα : 0 ≤ α) {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hsub : Function.support ⇑x ⊆ Function.support ⇑y) :
    progressIndex α x ≤ progressIndex 0 y :=
  progressIndex_le_of_abs_lt_imp fun _ hi ↦ abs_pos.mpr (hsub (abs_pos.mp (hα.trans_lt hi)))

/-- For `0 ≤ α`, if every nonzero coordinate of `x` has index `< k`, then
`progressIndex α x ≤ k`. -/
theorem progressIndex_le_of_support_lt {α : ℝ} (hα : 0 ≤ α) {d k : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hk : ∀ i : Fin d, x i ≠ 0 → i.val < k) :
    progressIndex α x ≤ k := by
  rw [progressIndex_def]; refine Finset.sup_le fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi; exact hk i (abs_pos.mp (hα.trans_lt hi.2))
end ProgressIndex

/-! ### 2. Smooth Cutoff Bump `arjevaniPsi` -/

section ArjevaniPsi

/-- Smooth cutoff bump `Ψ(t) = exp(1 - 1 / (2t - 1)^2)` for `t > 1 / 2`, `0` for `t ≤ 1 / 2`. -/
@[expose] def arjevaniPsi (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0 else Real.exp (1 - 1 / (2 * t - 1) ^ 2)

/-- Definitional formula for `Optimization.arjevaniPsi`. -/
theorem arjevaniPsi_def (t : ℝ) :
    arjevaniPsi t = if t ≤ 1 / 2 then 0 else Real.exp (1 - 1 / (2 * t - 1) ^ 2) := rfl

/-- `arjevaniPsi` vanishes for `t ≤ 1 / 2`. -/
theorem arjevaniPsi_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : arjevaniPsi t = 0 := by
  rw [arjevaniPsi_def]; split_ifs; rfl

/-- `arjevaniPsi` vanishes at `0`. -/
@[simp, grind =]
theorem arjevaniPsi_zero : arjevaniPsi 0 = 0 := arjevaniPsi_of_le_half (by norm_num)

/-- `arjevaniPsi 1 = 1`. -/
@[simp, grind =]
theorem arjevaniPsi_one : arjevaniPsi 1 = 1 := by
  rw [arjevaniPsi_def]; split_ifs with ht <;> [linarith; norm_num]

/-- `arjevaniPsi` is everywhere nonnegative. -/
theorem arjevaniPsi_nonneg (t : ℝ) : 0 ≤ arjevaniPsi t := by
  rw [arjevaniPsi_def]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

/-- `arjevaniPsi t` is strictly positive for `1 / 2 < t`. -/
theorem arjevaniPsi_pos_of_half_lt {t : ℝ} (ht : 1 / 2 < t) : 0 < arjevaniPsi t := by
  rw [arjevaniPsi_def]; split_ifs with h <;> [linarith; exact Real.exp_pos _]

/-- `arjevaniPsi t < exp 1` for every `t : ℝ`. -/
theorem arjevaniPsi_lt_exp_one (t : ℝ) : arjevaniPsi t < Real.exp 1 := by
  rw [arjevaniPsi_def]; split_ifs with ht
  · exact Real.exp_pos 1
  · have hs : 0 < 2 * t - 1 := by linarith
    have hinv : 0 < 1 / (2 * t - 1) ^ 2 := by positivity
    exact Real.exp_lt_exp.mpr (by linarith)

/-- `1 < arjevaniPsi t` whenever `1 < t`. -/
theorem one_lt_arjevaniPsi_of_one_lt {t : ℝ} (ht : 1 < t) : 1 < arjevaniPsi t := by
  rw [arjevaniPsi_def]; split_ifs with h
  · linarith
  · have hsq : 1 < (2 * t - 1) ^ 2 := by nlinarith
    have hinv : 1 / (2 * t - 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
    exact Real.one_lt_exp_iff.mpr (by linarith)

/-- First derivative of `arjevaniPsi`. -/
@[expose] def arjevaniPsiDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0 else 4 / (2 * t - 1) ^ 3 * Real.exp (1 - 1 / (2 * t - 1) ^ 2)

/-- Definitional formula for `Optimization.arjevaniPsiDeriv`. -/
theorem arjevaniPsiDeriv_def (t : ℝ) :
    arjevaniPsiDeriv t =
      if t ≤ 1 / 2 then 0 else 4 / (2 * t - 1) ^ 3 * Real.exp (1 - 1 / (2 * t - 1) ^ 2) := rfl

/-- `arjevaniPsiDeriv` vanishes for `t ≤ 1 / 2`. -/
theorem arjevaniPsiDeriv_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : arjevaniPsiDeriv t = 0 := by
  rw [arjevaniPsiDeriv_def]; split_ifs; rfl

/-- `arjevaniPsiDeriv` vanishes at `0`. -/
@[simp, grind =]
theorem arjevaniPsiDeriv_zero : arjevaniPsiDeriv 0 = 0 := arjevaniPsiDeriv_of_le_half (by norm_num)

/-- `arjevaniPsiDeriv` is everywhere nonnegative. -/
theorem arjevaniPsiDeriv_nonneg (t : ℝ) : 0 ≤ arjevaniPsiDeriv t := by
  rw [arjevaniPsiDeriv_def]; split_ifs with ht
  · exact le_rfl
  · have : 0 < 2 * t - 1 := by linarith
    positivity

/-- `arjevaniPsi` is differentiable everywhere with derivative `arjevaniPsiDeriv`. -/
theorem hasDerivAt_arjevaniPsi (t : ℝ) : HasDerivAt arjevaniPsi (arjevaniPsiDeriv t) t := by
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · have hev : arjevaniPsi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (Iio_mem_nhds ht) fun _ hu ↦ arjevaniPsi_of_le_half hu.le
    rw [arjevaniPsiDeriv_of_le_half ht.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [arjevaniPsiDeriv_of_le_half le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ h : ℝ, h ≠ 0 →
        ‖h⁻¹ • (arjevaniPsi (1 / 2 + h) - arjevaniPsi (1 / 2))‖ ≤ 4 * Real.exp 1 * |h| := by
      intro h _
      rw [arjevaniPsi_of_le_half le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hpos : 0 < h
      · rw [arjevaniPsi_def, ite_eq_right (fun hle ↦ by linarith),
          show 2 * (1 / 2 + h) - 1 = 2 * h by ring]
        have hy : 1 / (2 * h) ^ 2 ≤ Real.exp (1 / (2 * h) ^ 2) := by
          linarith [Real.add_one_le_exp (1 / (2 * h) ^ 2)]
        have hinv : Real.exp (-(1 / (2 * h) ^ 2)) ≤ (2 * h) ^ 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
          simpa [one_div] using hy
        have hexp : Real.exp (1 - 1 / (2 * h) ^ 2) ≤ 4 * Real.exp 1 * h ^ 2 := by
          rw [sub_eq_add_neg, Real.exp_add]
          exact (mul_le_mul_of_nonneg_left hinv (Real.exp_pos 1).le).trans_eq (by ring)
        rw [abs_of_pos hpos, abs_of_nonneg (Real.exp_pos _).le, inv_mul_le_iff₀ hpos]
        linarith
      · rw [arjevaniPsi_of_le_half (by linarith), abs_zero, mul_zero]; positivity
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (by fun_prop : Continuous fun h : ℝ ↦ 4 * Real.exp 1 * |h|).tendsto 0)
  · have hev : arjevaniPsi =ᶠ[𝓝 t] fun u ↦ Real.exp (1 - 1 / (2 * u - 1) ^ 2) :=
      Eventually.mono (Ioi_mem_nhds ht) fun _ hu ↦ by
        rw [arjevaniPsi_def]; split_ifs <;> [linarith; rfl]
    have hs : 2 * t - 1 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ ↦ (2 * u - 1) ^ 2) (2 * (2 * t - 1) * 2) t := by
      have hp := h1.pow 2; convert hp using 1; norm_num
    have h3 : HasDerivAt (fun u : ℝ ↦ 1 - 1 / (2 * u - 1) ^ 2) (4 / (2 * t - 1) ^ 3) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (h2.inv (pow_ne_zero 2 hs)) using 1
      · ext u; simp only [Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv]; ring
      · field_simp [hs]; ring
    rw [arjevaniPsiDeriv_def]; split_ifs with hle
    · linarith
    · exact ((h3.exp).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Uniform upper bound `arjevaniPsiDeriv t ≤ √54 / √e`. -/
theorem arjevaniPsiDeriv_le (t : ℝ) :
    arjevaniPsiDeriv t ≤ Real.sqrt 54 / Real.sqrt (Real.exp 1) := by
  rw [arjevaniPsiDeriv_def]; split_ifs with ht
  · positivity
  · have hs : 0 < 2 * t - 1 := by linarith
    set s : ℝ := 2 * t - 1; set u : ℝ := 2 / (3 * s ^ 2)
    have hux : u * Real.exp (1 - u) ≤ 1 := by
      have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf; simp)
    have hpow : (u * Real.exp (1 - u)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hux (n := 3)
    have hexp3 : (Real.exp (1 - u)) ^ 3 = Real.exp 1 * (Real.exp (1 - 1 / s ^ 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; dsimp [u]; field_simp [hs.ne']; ring
    have hident : (4 / s ^ 3 * Real.exp (1 - 1 / s ^ 2)) ^ 2 =
        (54 / Real.exp 1) * (u * Real.exp (1 - u)) ^ 3 := by
      rw [mul_pow, mul_pow, hexp3]; dsimp [u]; field_simp [hs.ne', (Real.exp_pos 1).ne']; ring
    have hsq : (4 / s ^ 3 * Real.exp (1 - 1 / s ^ 2)) ^ 2 ≤ 54 / Real.exp 1 := by
      rw [hident]; exact mul_le_of_le_one_right (by positivity) hpow
    rw [← Real.sqrt_div (by positivity) (Real.exp 1)]; exact Real.le_sqrt_of_sq_le hsq

/-- Second derivative of `arjevaniPsi`. -/
@[expose] def arjevaniPsiDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0
  else 8 * (2 / (2 * t - 1) ^ 6 - 3 / (2 * t - 1) ^ 4) * Real.exp (1 - 1 / (2 * t - 1) ^ 2)

/-- Definitional formula for `Optimization.arjevaniPsiDeriv2`. -/
theorem arjevaniPsiDeriv2_def (t : ℝ) :
    arjevaniPsiDeriv2 t = if t ≤ 1 / 2 then 0 else
      8 * (2 / (2 * t - 1) ^ 6 - 3 / (2 * t - 1) ^ 4) * Real.exp (1 - 1 / (2 * t - 1) ^ 2) := rfl

/-- `arjevaniPsiDeriv2` vanishes for `t ≤ 1 / 2`. -/
theorem arjevaniPsiDeriv2_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : arjevaniPsiDeriv2 t = 0 := by
  rw [arjevaniPsiDeriv2_def]; split_ifs; rfl

/-- `arjevaniPsiDeriv` is differentiable everywhere with derivative `arjevaniPsiDeriv2`. -/
theorem hasDerivAt_arjevaniPsiDeriv (t : ℝ) :
    HasDerivAt arjevaniPsiDeriv (arjevaniPsiDeriv2 t) t := by
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · have hev : arjevaniPsiDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (Iio_mem_nhds ht) fun _ hu ↦ arjevaniPsiDeriv_of_le_half hu.le
    rw [arjevaniPsiDeriv2_of_le_half ht.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [arjevaniPsiDeriv2_of_le_half le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ h : ℝ, h ≠ 0 →
        ‖h⁻¹ • (arjevaniPsiDeriv (1 / 2 + h) - arjevaniPsiDeriv (1 / 2))‖ ≤
          192 * Real.exp 1 * h ^ 2 := by
      intro h _
      rw [arjevaniPsiDeriv_of_le_half le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_inv]
      by_cases hpos : 0 < h
      · rw [arjevaniPsiDeriv_def, ite_eq_right (fun hle ↦ by linarith),
          show 2 * (1 / 2 + h) - 1 = 2 * h by ring]
        set y : ℝ := 1 / (2 * h) ^ 2
        have hexp_ge : y ^ 3 / 6 ≤ Real.exp y := by
          have hterm : y ^ 3 / 6 ≤ ∑ i ∈ Finset.range 4, y ^ i / (Nat.factorial i : ℝ) := by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              Nat.factorial]; norm_num; positivity
          exact hterm.trans (Real.sum_le_exp_of_nonneg (by positivity) 4)
        have hinv : Real.exp (-y) ≤ 6 * (2 * h) ^ 6 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
          exact (show (6 * (2 * h) ^ 6)⁻¹ = y ^ 3 / 6 by dsimp [y]; ring).trans_le hexp_ge
        have hexp : Real.exp (1 - y) ≤ 6 * Real.exp 1 * (2 * h) ^ 6 := by
          rw [sub_eq_add_neg, Real.exp_add]
          exact (mul_le_mul_of_nonneg_left hinv (Real.exp_pos 1).le).trans_eq (by ring)
        have hval : 4 / (2 * h) ^ 3 * Real.exp (1 - y) ≤ 192 * Real.exp 1 * h ^ 3 :=
          (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by field_simp [hpos.ne']; ring)
        rw [abs_of_pos hpos, abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le),
          inv_mul_le_iff₀ hpos]; nlinarith
      · rw [arjevaniPsiDeriv_of_le_half (by linarith), abs_zero, mul_zero]; positivity
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (by fun_prop : Continuous fun h : ℝ ↦ 192 * Real.exp 1 * h ^ 2).tendsto 0)
  · have hev : arjevaniPsiDeriv =ᶠ[𝓝 t] fun u ↦
        4 / (2 * u - 1) ^ 3 * Real.exp (1 - 1 / (2 * u - 1) ^ 2) :=
      Eventually.mono (Ioi_mem_nhds ht) fun _ hu ↦ by
        rw [arjevaniPsiDeriv_def]; split_ifs <;> [linarith; rfl]
    have hs : 2 * t - 1 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have hfront : HasDerivAt (fun u : ℝ ↦ 4 / (2 * u - 1) ^ 3) (-24 / (2 * t - 1) ^ 4) t := by
      have hpow3 : HasDerivAt (fun u : ℝ ↦ (2 * u - 1) ^ 3) (3 * (2 * t - 1) ^ 2 * 2) t := by
        have hp := h1.pow 3; convert hp using 1
      convert (hpow3.inv (pow_ne_zero 3 hs)).const_mul (4 : ℝ) using 1
      · ext u; simp only [Pi.inv_apply, div_eq_mul_inv]
      · field_simp [hs]; norm_num
    have harg : HasDerivAt (fun u : ℝ ↦ 1 - 1 / (2 * u - 1) ^ 2) (4 / (2 * t - 1) ^ 3) t := by
      have hpow2 : HasDerivAt (fun u : ℝ ↦ (2 * u - 1) ^ 2) (2 * (2 * t - 1) * 2) t := by
        have hp := h1.pow 2; convert hp using 1; norm_num
      convert (hasDerivAt_const t (1 : ℝ)).sub (hpow2.inv (pow_ne_zero 2 hs)) using 1
      · ext u; simp only [Pi.sub_apply, Pi.inv_apply, div_eq_mul_inv]; ring
      · field_simp [hs]; ring
    rw [arjevaniPsiDeriv2_def]; split_ifs with hle
    · linarith
    · exact ((hfront.mul harg.exp).congr_of_eventuallyEq hev).congr_deriv
        (by field_simp [hs]; ring)

private lemma psi_poly_exp_bound {u : ℝ} (hu : 0 < u) :
    |(2 * u ^ 3 - 3 * u ^ 2) * Real.exp (-u)| ≤ 1493 / 1000 := by
  let g : ℝ → ℝ := fun v ↦ (2 * v ^ 3 - 3 * v ^ 2) * Real.exp (-v)
  have hg_deriv : ∀ v : ℝ, HasDerivAt g (v * (-2 * v ^ 2 + 9 * v - 6) * Real.exp (-v)) v := by
    intro v
    have hpoly : HasDerivAt (fun w : ℝ ↦ 2 * w ^ 3 - 3 * w ^ 2) (6 * v ^ 2 - 6 * v) v := by
      have hp3 : HasDerivAt (fun w : ℝ ↦ 2 * w ^ 3) (6 * v ^ 2) v := by
        convert (hasDerivAt_pow 3 v).const_mul 2 using 1; ring
      have hp2 : HasDerivAt (fun w : ℝ ↦ 3 * w ^ 2) (6 * v) v := by
        convert (hasDerivAt_pow 2 v).const_mul 3 using 1; ring
      exact hp3.sub hp2
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-v)) v := by
      simpa using (hasDerivAt_id v).neg.exp
    convert hpoly.mul hexp using 1; ring
  rcases le_or_gt u (3 / 2) with hu1 | hu1
  · have hpos : 0 ≤ (3 * u ^ 2 - 2 * u ^ 3) * Real.exp (-u) :=
      mul_nonneg (by nlinarith [sq_nonneg u]) (Real.exp_pos _).le
    rw [show (2 * u ^ 3 - 3 * u ^ 2) * Real.exp (-u) =
        -((3 * u ^ 2 - 2 * u ^ 3) * Real.exp (-u)) by ring, abs_neg, abs_of_nonneg hpos]
    have hpoly_le : 3 * u ^ 2 - 2 * u ^ 3 ≤ 1 := by
      have : 0 ≤ (u - 1) ^ 2 * (2 * u + 1) := by positivity
      linarith [show 3 * u ^ 2 - 2 * u ^ 3 = 1 - (u - 1) ^ 2 * (2 * u + 1) by ring]
    exact (mul_le_mul hpoly_le (Real.exp_le_one_iff.mpr (by linarith))
      (Real.exp_pos _).le zero_le_one).trans (by norm_num)
  · have hg_nn : 0 ≤ g u := mul_nonneg (by nlinarith [sq_nonneg u]) (Real.exp_pos _).le
    change |g u| ≤ 1493 / 1000; rw [abs_of_nonneg hg_nn]
    have hexp_bound : (2 * (3687 / 1000 : ℝ) ^ 3 - 3 * (3687 / 1000 : ℝ) ^ 2) *
        Real.exp (-(737 / 200)) ≤ 1493 / 1000 := by
      have htaylor := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 737 / 200) 12
      have hnum : 2 * (3687 / 1000 : ℝ) ^ 3 - 3 * (3687 / 1000 : ℝ) ^ 2 ≤ (1493 / 1000 : ℝ) *
          ∑ i ∈ Finset.range 12, ((737 / 200 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial]; norm_num
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hnum.trans (mul_le_mul_of_nonneg_left htaylor (by norm_num))
    have hcont : Continuous g := by fun_prop
    rcases le_or_gt u (737 / 200) with hu2 | hu2
    · have hmono : MonotoneOn g (Icc (3 / 2) (737 / 200)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont.continuousOn
          (fun v _ ↦ (hg_deriv v).hasDerivWithinAt) fun v hv ↦ ?_
        rw [interior_Icc] at hv
        have hquad : 0 ≤ -2 * v ^ 2 + 9 * v - 6 := by
          have := hv.1; have := hv.2
          nlinarith [show -2 * v ^ 2 + 9 * v - 6 =
            2 * (v - 3 / 2) * (737 / 200 - v) + (-137 / 100 * v + 1011 / 200) by ring]
        exact mul_nonneg (mul_nonneg (by linarith [hv.1]) hquad) (Real.exp_pos _).le
      exact (hmono ⟨by linarith, hu2⟩ ⟨by norm_num, le_rfl⟩ hu2).trans
        ((mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le).trans hexp_bound)
    · rcases le_or_gt u (3687 / 1000) with hu3 | hu3
      · have hpoly_le : 2 * u ^ 3 - 3 * u ^ 2 ≤
            2 * (3687 / 1000 : ℝ) ^ 3 - 3 * (3687 / 1000 : ℝ) ^ 2 := by
          have : 0 ≤ (3687 / 1000 - u) *
              (2 * ((3687 / 1000) ^ 2 + 3687 / 1000 * u + u ^ 2) - 3 * (3687 / 1000 + u)) :=
            mul_nonneg (by linarith) (by nlinarith)
          linarith
        exact (mul_le_mul hpoly_le (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (by norm_num)).trans hexp_bound
      · have hanti : AntitoneOn g (Ici (3687 / 1000)) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hcont.continuousOn
            (fun v _ ↦ (hg_deriv v).hasDerivWithinAt) fun v hv ↦ ?_
          rw [interior_Ici, mem_Ioi] at hv
          have hquad : -2 * v ^ 2 + 9 * v - 6 ≤ 0 := by
            nlinarith [sq_nonneg (v - 3687 / 1000), show -2 * v ^ 2 + 9 * v - 6 =
              -2 * (v - 3687 / 1000) ^ 2 - (5748 / 1000) * (v - 3687 / 1000) -
                (2 * (3687 / 1000) ^ 2 - 9 * (3687 / 1000) + 6) by ring]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith [hv]) hquad) (Real.exp_pos _).le
        exact (hanti (by norm_num) hu3.le hu3.le).trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)).trans
            hexp_bound)

/-- Uniform upper bound `|arjevaniPsiDeriv2 t| ≤ 8 * e * (1493 / 1000)`. -/
theorem abs_arjevaniPsiDeriv2_le (t : ℝ) :
    |arjevaniPsiDeriv2 t| ≤ 8 * Real.exp 1 * (1493 / 1000) := by
  rw [arjevaniPsiDeriv2_def]; split_ifs with ht
  · rw [abs_zero]; positivity
  · have hs : 0 < 2 * t - 1 := by linarith
    set u : ℝ := 1 / (2 * t - 1) ^ 2
    rw [show 1 - 1 / (2 * t - 1) ^ 2 = 1 + -u by dsimp [u]; ring, Real.exp_add]
    have hid : 8 * (2 / (2 * t - 1) ^ 6 - 3 / (2 * t - 1) ^ 4) * (Real.exp 1 * Real.exp (-u)) =
        8 * Real.exp 1 * ((2 * u ^ 3 - 3 * u ^ 2) * Real.exp (-u)) := by
      dsimp [u]; field_simp [hs.ne']
    rw [hid, abs_mul, abs_of_pos (mul_pos (by norm_num) (Real.exp_pos 1))]
    exact mul_le_mul_of_nonneg_left (psi_poly_exp_bound (by positivity))
      (mul_nonneg (by norm_num) (Real.exp_pos 1).le)

private lemma mvt_abs_le (f f' : ℝ → ℝ) {C : ℝ} (hd : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hbd : ∀ u : ℝ, |f' u| ≤ C) (s t : ℝ) : |f s - f t| ≤ C * |s - t| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f)
    (fun u _ ↦ (hd u).differentiableAt)
    (fun u _ ↦ by rw [(hd u).deriv, Real.norm_eq_abs]; exact hbd u) (mem_univ t) (mem_univ s)

private lemma hasDerivAt_neg_comp {f f' : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (u : ℝ) : HasDerivAt (fun w : ℝ ↦ f (-w)) (-f' (-u)) u := by
  simpa [Function.comp_def, mul_neg_one] using (hf (-u)).comp u (hasDerivAt_id u).neg

/-- Global Lipschitz bound on `arjevaniPsiDeriv`. -/
theorem abs_arjevaniPsiDeriv_sub_le (s t : ℝ) :
    |arjevaniPsiDeriv s - arjevaniPsiDeriv t| ≤ 8 * Real.exp 1 * (1493 / 1000) * |s - t| :=
  mvt_abs_le arjevaniPsiDeriv arjevaniPsiDeriv2 hasDerivAt_arjevaniPsiDeriv
    abs_arjevaniPsiDeriv2_le s t

end ArjevaniPsi

/-! ### 3. Gaussian Sigmoid Primitive `arjevaniPhi` -/

section ArjevaniPhi

/-- Normalized Gaussian cumulative integral `Φ(t) = √e * (√(π / 2) + ∫_0^t exp(-τ^2 / 2) dτ)`. -/
@[expose] def arjevaniPhi (t : ℝ) : ℝ :=
  Real.sqrt (Real.exp 1) * (Real.sqrt (Real.pi / 2) + ∫ τ in (0 : ℝ)..t, Real.exp (-τ ^ 2 / 2))

/-- Definitional formula for `Optimization.arjevaniPhi`. -/
theorem arjevaniPhi_def (t : ℝ) :
    arjevaniPhi t =
      Real.sqrt (Real.exp 1) *
        (Real.sqrt (Real.pi / 2) + ∫ τ in (0 : ℝ)..t, Real.exp (-τ ^ 2 / 2)) := rfl

/-- Explicit value of `arjevaniPhi` at `0`. -/
@[simp, grind =]
theorem arjevaniPhi_zero : arjevaniPhi 0 = Real.sqrt (Real.exp 1) * Real.sqrt (Real.pi / 2) := by
  simp [arjevaniPhi_def]

private lemma integrable_gauss_half : Integrable (fun τ : ℝ ↦ Real.exp (-τ ^ 2 / 2)) := by
  simpa [neg_div, neg_mul, div_eq_inv_mul] using
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))

private lemma integral_Iic_zero_gauss_half :
    ∫ τ in Iic (0 : ℝ), Real.exp (-τ ^ 2 / 2) = Real.sqrt (Real.pi / 2) := by
  have hsymm : ∫ τ in Iic (0 : ℝ), Real.exp (-τ ^ 2 / 2) =
      ∫ τ in Ioi (0 : ℝ), Real.exp (-τ ^ 2 / 2) := by
    have hcomp := (integral_comp_neg_Ioi (0 : ℝ) (fun τ : ℝ ↦ Real.exp (-τ ^ 2 / 2))).symm
    simp only [neg_zero] at hcomp; rw [hcomp]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by simp
  have hfun : (fun τ : ℝ ↦ Real.exp (-τ ^ 2 / 2)) = fun τ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * τ ^ 2) :=
    funext fun τ ↦ by ring_nf
  have hioi : ∫ τ in Ioi (0 : ℝ), Real.exp (-τ ^ 2 / 2) = Real.sqrt (Real.pi / 2) := by
    rw [hfun, integral_gaussian_Ioi (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    calc Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (2 * Real.pi) / Real.sqrt (2 ^ 2) := by
          rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 * Real.pi / 2 ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (Real.pi / 2) := by congr 1; ring
  exact hsymm.trans hioi

/-- Half-line Gaussian representation `arjevaniPhi t = √e * ∫_{-∞}^t exp(-τ^2 / 2) dτ`. -/
theorem arjevaniPhi_eq_sqrt_exp_mul_integral_Iic (t : ℝ) :
    arjevaniPhi t = Real.sqrt (Real.exp 1) * ∫ τ in Iic t, Real.exp (-τ ^ 2 / 2) := by
  rw [arjevaniPhi_def]; congr 1
  have hsub := intervalIntegral.integral_Iio_sub_Iio' (a := 0) (b := t)
    integrable_gauss_half.integrableOn integrable_gauss_half.integrableOn
  rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio,
    integral_Iic_zero_gauss_half] at hsub; linarith

private lemma setIntegral_gauss_half_pos {s : Set ℝ} (hs : 0 < volume s) :
    0 < ∫ τ in s, Real.exp (-τ ^ 2 / 2) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun τ ↦ (Real.exp_pos _).le) integrable_gauss_half.integrableOn]
  have hsupp : Function.support (fun τ : ℝ ↦ Real.exp (-τ ^ 2 / 2)) = Set.univ := by
    ext τ; simp [(Real.exp_pos _).ne']
  rwa [hsupp, univ_inter]

/-- `arjevaniPhi t` is strictly positive for every `t : ℝ`. -/
theorem arjevaniPhi_pos (t : ℝ) : 0 < arjevaniPhi t := by
  rw [arjevaniPhi_eq_sqrt_exp_mul_integral_Iic]
  exact mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1))
    (setIntegral_gauss_half_pos (by rw [Real.volume_Iic]; simp))

/-- `arjevaniPhi t < √(2 * π * e)` for every `t : ℝ`. -/
theorem arjevaniPhi_lt (t : ℝ) : arjevaniPhi t < Real.sqrt (2 * Real.pi * Real.exp 1) := by
  rw [arjevaniPhi_eq_sqrt_exp_mul_integral_Iic]
  have hsplit : (∫ τ in Iic t, Real.exp (-τ ^ 2 / 2)) +
      (∫ τ in Ioi t, Real.exp (-τ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    rw [intervalIntegral.integral_Iic_add_Ioi integrable_gauss_half.integrableOn
      integrable_gauss_half.integrableOn,
      show (fun τ : ℝ ↦ Real.exp (-τ ^ 2 / 2)) = fun τ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * τ ^ 2) by
        ext τ; ring_nf, integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
  have hint_lt : ∫ τ in Iic t, Real.exp (-τ ^ 2 / 2) < Real.sqrt (2 * Real.pi) := by
    linarith [setIntegral_gauss_half_pos (s := Ioi t) (by rw [Real.volume_Ioi]; simp)]
  have hsqrt : Real.sqrt (Real.exp 1) * Real.sqrt (2 * Real.pi) =
      Real.sqrt (2 * Real.pi * Real.exp 1) := by rw [← Real.sqrt_mul (Real.exp_pos 1).le, mul_comm]
  rw [← hsqrt]; exact mul_lt_mul_of_pos_left hint_lt (Real.sqrt_pos.mpr (Real.exp_pos 1))

/-- First derivative of `arjevaniPhi`: `√e * exp(-t^2 / 2)`. -/
@[expose] def arjevaniPhiDeriv (t : ℝ) : ℝ := Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2)

/-- Definitional formula for `Optimization.arjevaniPhiDeriv`. -/
theorem arjevaniPhiDeriv_def (t : ℝ) :
    arjevaniPhiDeriv t = Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2) := rfl

/-- `arjevaniPhiDeriv` is even: `arjevaniPhiDeriv (-t) = arjevaniPhiDeriv t`. -/
@[simp, grind =]
theorem arjevaniPhiDeriv_neg (t : ℝ) : arjevaniPhiDeriv (-t) = arjevaniPhiDeriv t := by
  simp [arjevaniPhiDeriv_def]

/-- `arjevaniPhiDeriv t` is everywhere strictly positive. -/
theorem arjevaniPhiDeriv_pos (t : ℝ) : 0 < arjevaniPhiDeriv t :=
  mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) (Real.exp_pos _)

/-- `arjevaniPhiDeriv t ≤ √e` for every `t : ℝ`. -/
theorem arjevaniPhiDeriv_le (t : ℝ) : arjevaniPhiDeriv t ≤ Real.sqrt (Real.exp 1) :=
  mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))

/-- On `[-1, 1]`, `arjevaniPhiDeriv t ≥ 1`. -/
theorem one_le_arjevaniPhiDeriv_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    1 ≤ arjevaniPhiDeriv t := by
  rw [arjevaniPhiDeriv_def]
  have hsq : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-t ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
  have hid : Real.sqrt (Real.exp 1) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul, ← Real.exp_add]; norm_num
  calc 1 = Real.sqrt (Real.exp 1) * Real.exp (-(1 / 2 : ℝ)) := hid.symm
    _ ≤ Real.sqrt (Real.exp 1) * Real.exp (-t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)

/-- `arjevaniPhi` is differentiable everywhere with derivative `arjevaniPhiDeriv`. -/
theorem hasDerivAt_arjevaniPhi (t : ℝ) : HasDerivAt arjevaniPhi (arjevaniPhiDeriv t) t := by
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (-τ ^ 2 / 2)) := by fun_prop
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  rw [show arjevaniPhi = fun u ↦ Real.sqrt (Real.exp 1) *
      (Real.sqrt (Real.pi / 2) + ∫ τ in (0 : ℝ)..u, Real.exp (-τ ^ 2 / 2)) from
    funext arjevaniPhi_def, arjevaniPhiDeriv_def]
  exact (hint.const_add (Real.sqrt (Real.pi / 2))).const_mul (Real.sqrt (Real.exp 1))

/-- Second derivative of `arjevaniPhi`: `-√e * t * exp(-t^2 / 2)`. -/
@[expose] def arjevaniPhiDeriv2 (t : ℝ) : ℝ := -Real.sqrt (Real.exp 1) * t * Real.exp (-t ^ 2 / 2)

/-- Definitional formula for `Optimization.arjevaniPhiDeriv2`. -/
theorem arjevaniPhiDeriv2_def (t : ℝ) :
    arjevaniPhiDeriv2 t = -Real.sqrt (Real.exp 1) * t * Real.exp (-t ^ 2 / 2) := rfl

/-- `arjevaniPhiDeriv` is differentiable everywhere with derivative `arjevaniPhiDeriv2`. -/
theorem hasDerivAt_arjevaniPhiDeriv (t : ℝ) :
    HasDerivAt arjevaniPhiDeriv (arjevaniPhiDeriv2 t) t := by
  have hpow : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-t) t := by
    convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
  have hexp := (hpow.exp).const_mul (Real.sqrt (Real.exp 1))
  rw [show (fun u : ℝ ↦ Real.sqrt (Real.exp 1) * Real.exp (-u ^ 2 / 2)) = arjevaniPhiDeriv from
    funext fun u ↦ (arjevaniPhiDeriv_def u).symm] at hexp
  exact hexp.congr_deriv (by rw [arjevaniPhiDeriv2_def]; ring)

/-- Uniform bound `|arjevaniPhiDeriv2 t| ≤ 1` for all `t : ℝ`. -/
theorem abs_arjevaniPhiDeriv2_le (t : ℝ) : |arjevaniPhiDeriv2 t| ≤ 1 := by
  rw [arjevaniPhiDeriv2_def]
  have h1 : t ^ 2 ≤ Real.exp (t ^ 2 - 1) := by linarith [Real.add_one_le_exp (t ^ 2 - 1)]
  have h2 : t ^ 2 * Real.exp (1 - t ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf; simp)
  have hsq : (-Real.sqrt (Real.exp 1) * t * Real.exp (-t ^ 2 / 2)) ^ 2 ≤ 1 := by
    rw [mul_pow, mul_pow, neg_sq, Real.sq_sqrt (Real.exp_pos 1).le, ← Real.exp_natCast_mul,
      mul_comm (Real.exp 1) (t ^ 2), mul_assoc (t ^ 2), ← Real.exp_add,
      show (1 : ℝ) + (2 : ℕ) * (-t ^ 2 / 2) = 1 - t ^ 2 by norm_num; ring]
    exact h2
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hsq⟩

/-- `arjevaniPhiDeriv` is globally `1`-Lipschitz. -/
theorem abs_arjevaniPhiDeriv_sub_le (s t : ℝ) :
    |arjevaniPhiDeriv s - arjevaniPhiDeriv t| ≤ |s - t| := by
  simpa using mvt_abs_le arjevaniPhiDeriv arjevaniPhiDeriv2 hasDerivAt_arjevaniPhiDeriv
    abs_arjevaniPhiDeriv2_le s t

end ArjevaniPhi

/-! ### 4. Zero-Chain Hard Function and Gradient -/

section HardChain

private lemma sqrt_two_pi_exp_le :
    Real.sqrt (2 * Real.pi * Real.exp 1) ≤ 4133 / 1000 := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hmul : 2 * Real.pi * Real.exp 1 ≤ (4133 / 1000 : ℝ) ^ 2 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : 2 * Real.pi * Real.exp 1 < 2 * (31416 / 10000) * (27182818286 / 10000000000) :=
      (mul_lt_mul_of_pos_left he h2pi).trans (by gcongr)
    linarith [show (2 * (31416 / 10000 : ℝ) * (27182818286 / 10000000000)) ≤
        (4133 / 1000 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hmul⟩

private lemma sqrt_fifty_four_le : Real.sqrt 54 ≤ 735 / 100 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma sqrt_exp_one_le : Real.sqrt (Real.exp 1) ≤ 165 / 100 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩

/-- Arjevani–Carmon–Duchi–Foster–Srebro–Woodworth zero-chain objective on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def arjevaniHardChain (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hd : 0 < d then
    -arjevaniPsi 1 * arjevaniPhi (x ⟨0, hd⟩) +
      ∑ i : Fin (d - 1),
        (arjevaniPsi (-x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩) *
            arjevaniPhi (-x ⟨i.val + 1, by omega⟩) -
          arjevaniPsi (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩) *
            arjevaniPhi (x ⟨i.val + 1, by omega⟩))
  else 0

/-- Definitional formula for `Optimization.arjevaniHardChain`. -/
theorem arjevaniHardChain_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    arjevaniHardChain d x =
      if hd : 0 < d then
        -arjevaniPsi 1 * arjevaniPhi (x ⟨0, hd⟩) +
          ∑ i : Fin (d - 1),
            (arjevaniPsi (-x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩) *
                arjevaniPhi (-x ⟨i.val + 1, by omega⟩) -
              arjevaniPsi (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩) *
                arjevaniPhi (x ⟨i.val + 1, by omega⟩))
      else 0 := rfl

/-- In dimension `0`, `arjevaniHardChain` is identically `0`. -/
@[simp, grind =]
theorem arjevaniHardChain_zero_dim (x : EuclideanSpace ℝ (Fin 0)) :
    arjevaniHardChain 0 x = 0 := by
  rw [arjevaniHardChain_def, dite_eq_right (lt_irrefl 0)]

/-- Value of `arjevaniHardChain d` at the origin `0`. -/
theorem arjevaniHardChain_zero_vec (d : ℕ) :
    arjevaniHardChain d 0 = if 0 < d then -arjevaniPhi 0 else 0 := by
  rw [arjevaniHardChain_def]; split_ifs with hd <;> [simp [arjevaniPsi_one, arjevaniPsi_zero]; rfl]

/-- Explicit gradient vector field of `arjevaniHardChain d`. -/
@[expose]
def arjevaniHardChainGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    (if j.val = 0 then -arjevaniPsi 1 * arjevaniPhiDeriv (x j)
      else -arjevaniPsi (-x ⟨j.val - 1, by omega⟩) * arjevaniPhiDeriv (-x j) -
        arjevaniPsi (x ⟨j.val - 1, by omega⟩) * arjevaniPhiDeriv (x j)) +
    (if hj1 : j.val + 1 < d then
      -arjevaniPsiDeriv (-x j) * arjevaniPhi (-x ⟨j.val + 1, hj1⟩) -
        arjevaniPsiDeriv (x j) * arjevaniPhi (x ⟨j.val + 1, hj1⟩)
      else 0)

/-- Definitional formula for `Optimization.arjevaniHardChainGrad`. -/
theorem arjevaniHardChainGrad_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    arjevaniHardChainGrad d x =
      WithLp.toLp 2 fun j : Fin d ↦
        (if j.val = 0 then -arjevaniPsi 1 * arjevaniPhiDeriv (x j)
          else -arjevaniPsi (-x ⟨j.val - 1, by omega⟩) * arjevaniPhiDeriv (-x j) -
            arjevaniPsi (x ⟨j.val - 1, by omega⟩) * arjevaniPhiDeriv (x j)) +
        (if hj1 : j.val + 1 < d then
          -arjevaniPsiDeriv (-x j) * arjevaniPhi (-x ⟨j.val + 1, hj1⟩) -
            arjevaniPsiDeriv (x j) * arjevaniPhi (x ⟨j.val + 1, hj1⟩)
          else 0) := rfl

/-- Coordinatewise formula for `arjevaniHardChainGrad d x j`. -/
@[simp, grind =]
theorem arjevaniHardChainGrad_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    arjevaniHardChainGrad d x j =
      (if j.val = 0 then -arjevaniPhiDeriv (x j)
        else -arjevaniPsi (-x ⟨j.val - 1, by omega⟩) * arjevaniPhiDeriv (-x j) -
          arjevaniPsi (x ⟨j.val - 1, by omega⟩) * arjevaniPhiDeriv (x j)) +
      (if hj1 : j.val + 1 < d then
        -arjevaniPsiDeriv (-x j) * arjevaniPhi (-x ⟨j.val + 1, hj1⟩) -
          arjevaniPsiDeriv (x j) * arjevaniPhi (x ⟨j.val + 1, hj1⟩)
        else 0) := by
  rw [arjevaniHardChainGrad_def]
  simp only [arjevaniPsi_one, neg_mul, one_mul]

private def gradLeft (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  if j.val = 0 then -arjevaniPhiDeriv (x j)
  else -arjevaniPsi (-x ⟨j.val - 1, by omega⟩) * arjevaniPhiDeriv (-x j) -
    arjevaniPsi (x ⟨j.val - 1, by omega⟩) * arjevaniPhiDeriv (x j)

private def gradRight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  if hj1 : j.val + 1 < d then
    -arjevaniPsiDeriv (-x j) * arjevaniPhi (-x ⟨j.val + 1, hj1⟩) -
      arjevaniPsiDeriv (x j) * arjevaniPhi (x ⟨j.val + 1, hj1⟩)
  else 0

private lemma arjevaniHardChainGrad_eq_add (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    arjevaniHardChainGrad d x j = gradLeft d x j + gradRight d x j :=
  arjevaniHardChainGrad_apply d x j

/-- `arjevaniHardChain d` is everywhere Fréchet differentiable with gradient
`arjevaniHardChainGrad d`. -/
theorem hasFDerivAt_arjevaniHardChain (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (arjevaniHardChain d) (innerSL ℝ (arjevaniHardChainGrad d x)) x := by
  cases d with
  | zero =>
    have hfun : arjevaniHardChain 0 = fun _ ↦ (0 : ℝ) := funext arjevaniHardChain_zero_dim
    have hgrad : arjevaniHardChainGrad 0 x = 0 := by ext i; exact Fin.elim0 i
    rw [hfun, hgrad, map_zero]; exact hasFDerivAt_const (0 : ℝ) x
  | succ n =>
    have hcoord : ∀ k : Fin (n + 1),
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z k)
          (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have h0 :
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ -arjevaniPsi 1 * arjevaniPhi (z 0))
          ((-arjevaniPsi 1 * arjevaniPhiDeriv (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
      simpa [Function.comp_def, smul_smul] using
        ((hasDerivAt_arjevaniPhi (x 0)).comp_hasFDerivAt x (hcoord 0)).const_mul (-arjevaniPsi 1)
    have hpair : ∀ i : Fin n, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
          arjevaniPsi (-z i.castSucc) * arjevaniPhi (-z i.succ) -
            arjevaniPsi (z i.castSucc) * arjevaniPhi (z i.succ))
        (gradRight (n + 1) x i.castSucc • EuclideanSpace.proj (𝕜 := ℝ) i.castSucc +
          gradLeft (n + 1) x i.succ • EuclideanSpace.proj (𝕜 := ℝ) i.succ) x := fun i ↦ by
      have hpn := (hasDerivAt_neg_comp hasDerivAt_arjevaniPsi (x i.castSucc)).comp_hasFDerivAt x
        (hcoord i.castSucc)
      have hfn := (hasDerivAt_neg_comp hasDerivAt_arjevaniPhi (x i.succ)).comp_hasFDerivAt x
        (hcoord i.succ)
      have hpp := (hasDerivAt_arjevaniPsi (x i.castSucc)).comp_hasFDerivAt x (hcoord i.castSucc)
      have hfp := (hasDerivAt_arjevaniPhi (x i.succ)).comp_hasFDerivAt x (hcoord i.succ)
      refine ((hpn.mul hfn).sub (hpp.mul hfp)).congr_fderiv ?_
      ext v
      have hi_cast : i.castSucc.val + 1 < n + 1 := by simp [Fin.val_castSucc]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, gradRight,
        gradLeft, dite_eq_left hi_cast, Fin.val_succ, Nat.add_one_sub_one, Function.comp_apply]
      rw [ite_eq_right (Nat.succ_ne_zero ↑i)]
      change _ = (-arjevaniPsiDeriv (-x i.castSucc) * arjevaniPhi (-x i.succ) -
          arjevaniPsiDeriv (x i.castSucc) * arjevaniPhi (x i.succ)) * v i.castSucc +
        (-arjevaniPsi (-x i.castSucc) * arjevaniPhiDeriv (-x i.succ) -
          arjevaniPsi (x i.castSucc) * arjevaniPhiDeriv (x i.succ)) * v i.succ; ring
    have htot := h0.add (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hpair i)
    have hfun_eq : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ -arjevaniPsi 1 * arjevaniPhi (z 0)) +
        ∑ i : Fin n, (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ arjevaniPsi (-z i.castSucc) *
          arjevaniPhi (-z i.succ) - arjevaniPsi (z i.castSucc) * arjevaniPhi (z i.succ)) =
        arjevaniHardChain (n + 1) := by
      ext z; simp only [Pi.add_apply, Finset.sum_apply]
      rw [arjevaniHardChain_def, dite_eq_left (Nat.succ_pos n)]; rfl
    rw [hfun_eq] at htot; refine htot.congr_fderiv ?_; ext v
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      arjevaniHardChainGrad_eq_add, mul_add, Finset.sum_add_distrib, arjevaniPsi_one, neg_mul,
      one_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc,
      show gradLeft (n + 1) x 0 = -arjevaniPhiDeriv (x 0) by simp [gradLeft],
      show gradRight (n + 1) x (Fin.last n) = 0 by simp [gradRight], mul_zero, add_zero,
      show -(arjevaniPhiDeriv (x 0) * v 0) = v 0 * -arjevaniPhiDeriv (x 0) by ring,
      add_comm (∑ x_1 : Fin n, gradRight (n + 1) x x_1.castSucc * v x_1.castSucc),
      add_assoc (v 0 * -arjevaniPhiDeriv (x 0))]
    congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Suboptimality bound**: `arjevaniHardChain d 0 - arjevaniHardChain d x ≤ 12 * d`. -/
theorem arjevaniHardChain_zero_sub_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    arjevaniHardChain d 0 - arjevaniHardChain d x ≤ 12 * (d : ℝ) := by
  cases d with
  | zero => simp
  | succ n =>
    rw [arjevaniHardChain_zero_vec, ite_eq_left (Nat.succ_pos n), arjevaniHardChain_def,
      dite_eq_left (Nat.succ_pos n), arjevaniPsi_one, neg_one_mul]
    dsimp only [Nat.add_sub_cancel]
    have hphi_le : ∀ t : ℝ, arjevaniPhi t ≤ 4133 / 1000 := fun t ↦
      (arjevaniPhi_lt t).le.trans sqrt_two_pi_exp_le
    have he1 : Real.exp 1 ≤ 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
    have hterm0 : -arjevaniPhi 0 - -arjevaniPhi (x ⟨0, Nat.succ_pos n⟩) ≤ 12 := by
      linarith [arjevaniPhi_pos 0, hphi_le (x ⟨0, Nat.succ_pos n⟩)]
    have hsum : -(∑ i : Fin n, (arjevaniPsi (-x ⟨i.val, Nat.lt_of_lt_of_le i.isLt
        (Nat.sub_le (n + 1) 1)⟩) * arjevaniPhi (-x ⟨i.val + 1, by omega⟩) - arjevaniPsi
        (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (n + 1) 1)⟩) *
        arjevaniPhi (x ⟨i.val + 1, by omega⟩))) ≤ 12 * (n : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (12 : ℝ)) fun i _ ↦ ?_)
        (by simp [mul_comm])
      let x0 := x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (n + 1) 1)⟩
      let x1 := x ⟨i.val + 1, by omega⟩
      have hnn := mul_nonneg (arjevaniPsi_nonneg (-x0)) (arjevaniPhi_pos (-x1)).le
      have hprod := mul_le_mul ((arjevaniPsi_lt_exp_one x0).le.trans he1)
        (hphi_le x1) (arjevaniPhi_pos x1).le (by norm_num)
      linarith [show (27182818286 / 10000000000 : ℝ) * (4133 / 1000) ≤ 12 by norm_num]
    calc -arjevaniPhi 0 - (-arjevaniPhi (x ⟨0, Nat.succ_pos n⟩) + ∑ i : Fin n, _)
          = (-arjevaniPhi 0 - -arjevaniPhi (x ⟨0, Nat.succ_pos n⟩)) + -(∑ i : Fin n, _) := by ring
      _ ≤ 12 + 12 * (n : ℝ) := add_le_add hterm0 hsum
      _ = 12 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring

/-- `arjevaniHardChain d` is globally bounded below on `EuclideanSpace ℝ (Fin d)`. -/
theorem bddBelow_range_arjevaniHardChain (d : ℕ) :
    BddBelow (Set.range (arjevaniHardChain d)) :=
  ⟨arjevaniHardChain d 0 - 12 * (d : ℝ), fun _ ⟨x, hx⟩ ↦
    hx ▸ by linarith [arjevaniHardChain_zero_sub_le d x]⟩

/-- **Infimum suboptimality bound**:
`arjevaniHardChain d 0 - sInf (Set.range (arjevaniHardChain d)) ≤ 12 * d`. -/
theorem arjevaniHardChain_zero_sub_sInf_le (d : ℕ) :
    arjevaniHardChain d 0 - sInf (Set.range (arjevaniHardChain d)) ≤ 12 * (d : ℝ) := by
  have hle : arjevaniHardChain d 0 - 12 * (d : ℝ) ≤ sInf (Set.range (arjevaniHardChain d)) :=
    le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
      hx ▸ by linarith [arjevaniHardChain_zero_sub_le d x]
  linarith

private lemma abs_sub_le_max_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |b - a| ≤ max a b := abs_le.mpr ⟨by linarith [le_max_left a b], by linarith [le_max_right a b]⟩

private lemma eval_neg_or_pos_zero {f : ℝ → ℝ} (hf : ∀ t : ℝ, t ≤ 1 / 2 → f t = 0) (u : ℝ) :
    f (-u) = 0 ∨ f u = 0 :=
  (le_or_gt u (1 / 2)).elim (fun hu ↦ Or.inr (hf u hu)) (fun hu ↦ Or.inl (hf (-u) (by linarith)))

private lemma psiDeriv_mul_phiDeriv_le (a b : ℝ) :
    arjevaniPsiDeriv a * arjevaniPhiDeriv b ≤ 735 / 100 := by
  have hmul : arjevaniPsiDeriv a * arjevaniPhiDeriv b ≤ Real.sqrt 54 :=
    (mul_le_mul (arjevaniPsiDeriv_le a) (arjevaniPhiDeriv_le b)
      (arjevaniPhiDeriv_pos b).le (by positivity)).trans_eq
      (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne')
  exact hmul.trans sqrt_fifty_four_le

private def pairA (u v : ℝ) : ℝ :=
  arjevaniPsi (-u) * arjevaniPhiDeriv (-v) + arjevaniPsi u * arjevaniPhiDeriv v

private def pairB (u v : ℝ) : ℝ :=
  arjevaniPsiDeriv (-u) * arjevaniPhi (-v) + arjevaniPsiDeriv u * arjevaniPhi v

private lemma abs_pairA_sub_le (u₁ u₂ v₁ v₂ : ℝ) :
    |pairA u₁ v₁ - pairA u₂ v₂| ≤ (735 / 100) * |u₁ - u₂| + Real.exp 1 * |v₁ - v₂| := by
  have hu : |pairA u₁ v₁ - pairA u₂ v₁| ≤ (735 / 100) * |u₁ - u₂| := by
    refine mvt_abs_le (fun w ↦ pairA w v₁) (fun u ↦ arjevaniPsiDeriv u * arjevaniPhiDeriv v₁ -
        arjevaniPsiDeriv (-u) * arjevaniPhiDeriv (-v₁)) (fun u ↦ ?_) (fun u ↦ ?_) u₁ u₂
    · convert ((hasDerivAt_neg_comp hasDerivAt_arjevaniPsi u).mul_const
          (arjevaniPhiDeriv (-v₁))).add
        ((hasDerivAt_arjevaniPsi u).mul_const (arjevaniPhiDeriv v₁)) using 1
      · ext w; rfl
      · ring
    · exact (abs_sub_le_max_of_nonneg (mul_nonneg (arjevaniPsiDeriv_nonneg _)
        (arjevaniPhiDeriv_pos _).le) (mul_nonneg (arjevaniPsiDeriv_nonneg _)
        (arjevaniPhiDeriv_pos _).le)).trans
        (max_le (psiDeriv_mul_phiDeriv_le _ _) (psiDeriv_mul_phiDeriv_le _ _))
  have hv : |pairA u₂ v₁ - pairA u₂ v₂| ≤ Real.exp 1 * |v₁ - v₂| := by
    rcases eval_neg_or_pos_zero (fun _ ↦ arjevaniPsi_of_le_half) u₂ with hz | hz
    · simp only [pairA, hz, zero_mul, zero_add, ← mul_sub, abs_mul,
        abs_of_nonneg (arjevaniPsi_nonneg u₂)]
      exact mul_le_mul (arjevaniPsi_lt_exp_one u₂).le (abs_arjevaniPhiDeriv_sub_le v₁ v₂)
        (abs_nonneg _) (Real.exp_pos 1).le
    · simp only [pairA, hz, zero_mul, add_zero, ← mul_sub, abs_mul,
        abs_of_nonneg (arjevaniPsi_nonneg (-u₂))]
      have hlip : |arjevaniPhiDeriv (-v₁) - arjevaniPhiDeriv (-v₂)| ≤ |v₁ - v₂| :=
        (abs_arjevaniPhiDeriv_sub_le (-v₁) (-v₂)).trans_eq
          (by rw [show -v₁ - -v₂ = -(v₁ - v₂) by ring, abs_neg])
      exact mul_le_mul (arjevaniPsi_lt_exp_one (-u₂)).le hlip (abs_nonneg _) (Real.exp_pos 1).le
  exact (abs_sub_le _ _ _).trans (add_le_add hu hv)

private lemma abs_pairB_sub_le (u₁ u₂ v₁ v₂ : ℝ) :
    |pairB u₁ v₁ - pairB u₂ v₂| ≤
      (8 * Real.exp 1 * (1493 / 1000)) * (4133 / 1000) * |u₁ - u₂| + (735 / 100) * |v₁ - v₂| := by
  have hu : |pairB u₁ v₁ - pairB u₂ v₁| ≤
      (8 * Real.exp 1 * (1493 / 1000)) * (4133 / 1000) * |u₁ - u₂| := by
    refine mvt_abs_le (fun w ↦ pairB w v₁) (fun u ↦ -arjevaniPsiDeriv2 (-u) * arjevaniPhi (-v₁) +
        arjevaniPsiDeriv2 u * arjevaniPhi v₁) (fun u ↦ ?_) (fun u ↦ ?_) u₁ u₂
    · exact ((hasDerivAt_neg_comp hasDerivAt_arjevaniPsiDeriv u).mul_const
        (arjevaniPhi (-v₁))).add ((hasDerivAt_arjevaniPsiDeriv u).mul_const (arjevaniPhi v₁))
    · have hphi : ∀ s : ℝ, |arjevaniPhi s| ≤ 4133 / 1000 := fun s ↦ by
        rw [abs_of_pos (arjevaniPhi_pos s)]; exact (arjevaniPhi_lt s).le.trans sqrt_two_pi_exp_le
      rcases eval_neg_or_pos_zero (fun _ ↦ arjevaniPsiDeriv2_of_le_half) u with hz | hz
      · simp only [hz, zero_mul, neg_zero, zero_add, abs_mul]
        exact mul_le_mul (abs_arjevaniPsiDeriv2_le u) (hphi v₁) (abs_nonneg _) (by positivity)
      · simp only [hz, zero_mul, add_zero, neg_mul, abs_neg, abs_mul]
        exact mul_le_mul (abs_arjevaniPsiDeriv2_le (-u)) (hphi (-v₁)) (abs_nonneg _) (by positivity)
  have hv : |pairB u₂ v₁ - pairB u₂ v₂| ≤ (735 / 100) * |v₁ - v₂| := by
    refine mvt_abs_le (fun w ↦ pairB u₂ w) (fun v ↦ arjevaniPsiDeriv u₂ * arjevaniPhiDeriv v -
        arjevaniPsiDeriv (-u₂) * arjevaniPhiDeriv (-v)) (fun v ↦ ?_) (fun v ↦ ?_) v₁ v₂
    · convert ((hasDerivAt_neg_comp hasDerivAt_arjevaniPhi v).const_mul
        (arjevaniPsiDeriv (-u₂))).add ((hasDerivAt_arjevaniPhi v).const_mul
        (arjevaniPsiDeriv u₂)) using 1
      · ext w; rfl
      · ring
    · exact (abs_sub_le_max_of_nonneg (mul_nonneg (arjevaniPsiDeriv_nonneg _)
        (arjevaniPhiDeriv_pos _).le) (mul_nonneg (arjevaniPsiDeriv_nonneg _)
        (arjevaniPhiDeriv_pos _).le)).trans
        (max_le (psiDeriv_mul_phiDeriv_le _ _) (psiDeriv_mul_phiDeriv_le _ _))
  exact (abs_sub_le _ _ _).trans (add_le_add hu hv)

private lemma sum_ite_val_eq {d : ℕ} (m : ℕ) (f : Fin d → ℝ) :
    ∑ k : Fin d, (if k.val = m then f k else 0) = if hm : m < d then f ⟨m, hm⟩ else 0 := by
  classical
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hk; exact ite_eq_right (fun h : k.val = m ↦ hk (Fin.ext h))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun h : k.val = m ↦ hm (h ▸ k.isLt))

private lemma sum_ite_pred_val {d : ℕ} (j : Fin d) (f : Fin d → ℝ) :
    ∑ k : Fin d, (if k.val + 1 = j.val then f k else 0) =
      if hj : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0 := by
  by_cases hj : 0 < j.val
  · have heq : ∑ k : Fin d, (if k.val + 1 = j.val then f k else 0) =
        ∑ k : Fin d, (if k.val = j.val - 1 then f k else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [show k.val + 1 = j.val ↔ k.val = j.val - 1 by omega]
    rw [heq, sum_ite_val_eq, dite_eq_left (by omega), dite_eq_left hj]
  · rw [dite_eq_right hj, Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)]

private lemma sum_ite_succ_val {d : ℕ} (j : Fin d) (f : Fin d → ℝ) :
    ∑ k : Fin d, (if j.val + 1 = k.val then f k else 0) =
      if hj : j.val + 1 < d then f ⟨j.val + 1, hj⟩ else 0 := by
  have heq : ∑ k : Fin d, (if j.val + 1 = k.val then f k else 0) =
      ∑ k : Fin d, (if k.val = j.val + 1 then f k else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [eq_comm]
  rw [heq, sum_ite_val_eq]

private lemma schur_tridiag_l2_bound {d : ℕ} {D O M : ℝ} (hD : 0 ≤ D) (hO : 0 ≤ O)
    (hM : D + 2 * O ≤ M) (u v : Fin d → ℝ)
    (hrow : ∀ j : Fin d, |v j| ≤ D * |u j| +
      (if h0 : 0 < j.val then O * |u ⟨j.val - 1, by omega⟩| else 0) +
      (if h1 : j.val + 1 < d then O * |u ⟨j.val + 1, h1⟩| else 0)) :
    ∑ j : Fin d, (v j) ^ 2 ≤ M ^ 2 * ∑ k : Fin d, (u k) ^ 2 := by
  classical
  let w : Fin d → Fin d → ℝ := fun j k ↦
    (if j = k then D else 0) + (if k.val + 1 = j.val then O else 0) +
      (if j.val + 1 = k.val then O else 0)
  have hw_nn : ∀ j k, 0 ≤ w j k := fun j k ↦ by dsimp [w]; positivity
  have hw_symm : ∀ j k, w j k = w k j := fun j k ↦ by
    dsimp [w]; simp only [eq_comm (a := j) (b := k)]; ring
  have hw_row_sum : ∀ j : Fin d, ∑ k : Fin d, w j k ≤ M := fun j ↦ by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sum_ite_pred_val, sum_ite_succ_val]
    split_ifs <;> linarith
  have hpoint : ∀ j : Fin d, |v j| ≤ ∑ k : Fin d, w j k * |u k| := fun j ↦ by
    have hsplit : ∑ k : Fin d, w j k * |u k| = (∑ k : Fin d, if j = k then D * |u k| else 0) +
        (∑ k : Fin d, if k.val + 1 = j.val then O * |u k| else 0) +
        (∑ k : Fin d, if j.val + 1 = k.val then O * |u k| else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j), sum_ite_pred_val,
      sum_ite_succ_val]; exact hrow j
  have hM_nn : 0 ≤ M := by linarith
  have hj_sq : ∀ j : Fin d, (v j) ^ 2 ≤ M * ∑ k : Fin d, w j k * (u k) ^ 2 := fun j ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun k ↦ Real.sqrt (w j k)) (fun k ↦ Real.sqrt (w j k) * |u k|)
    simp only [← mul_assoc, Real.mul_self_sqrt (hw_nn j _), mul_pow, Real.sq_sqrt (hw_nn j _),
      sq_abs] at hcs
    have hv_sq : (v j) ^ 2 ≤ (∑ k : Fin d, w j k * |u k|) ^ 2 := by
      rw [← sq_abs (v j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpoint j) 2
    exact (hv_sq.trans hcs).trans (mul_le_mul_of_nonneg_right (hw_row_sum j)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn j k) (sq_nonneg _)))
  calc ∑ j : Fin d, (v j) ^ 2
        ≤ ∑ j : Fin d, M * ∑ k : Fin d, w j k * (u k) ^ 2 := Finset.sum_le_sum fun j _ ↦ hj_sq j
    _ = M * ∑ k : Fin d, (∑ j : Fin d, w j k) * (u k) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ M * ∑ k : Fin d, M * (u k) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hM_nn
      have hcol : ∑ j : Fin d, w j k ≤ M := by
        rw [Finset.sum_congr rfl fun j _ ↦ hw_symm j k]; exact hw_row_sum k
      exact mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
    _ = M ^ 2 * ∑ k : Fin d, (u k) ^ 2 := by rw [← Finset.mul_sum]; ring

/-- **Gradient Lipschitz regularity**: `arjevaniHardChain d` has `152`-Lipschitz gradient
`arjevaniHardChainGrad d`. -/
theorem hasLipschitzGrad_arjevaniHardChain (d : ℕ) :
    TauCeti.HasLipschitzGrad 152 (arjevaniHardChain d) (arjevaniHardChainGrad d) := by
  refine ⟨by norm_num, hasFDerivAt_arjevaniHardChain d, fun x y ↦ ?_⟩
  have hdiag : Real.exp 1 + 8 * Real.exp 1 * (1493 / 1000) * (4133 / 1000) ≤ 1373 / 10 := by
    linarith [Real.exp_one_lt_d9]
  have hone : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hrow : ∀ j : Fin d, |arjevaniHardChainGrad d x j - arjevaniHardChainGrad d y j| ≤
      (1373 / 10 : ℝ) * |x j - y j| +
        (if h0 : 0 < j.val then (735 / 100 : ℝ) * |x ⟨j.val - 1, by omega⟩ -
            y ⟨j.val - 1, by omega⟩| else 0) +
        (if h1 : j.val + 1 < d then (735 / 100 : ℝ) * |x ⟨j.val + 1, h1⟩ -
            y ⟨j.val + 1, h1⟩| else 0) := fun j ↦ by
    rw [arjevaniHardChainGrad_eq_add, arjevaniHardChainGrad_eq_add]
    have hleft : |gradLeft d x j - gradLeft d y j| ≤ Real.exp 1 * |x j - y j| +
        (if h0 : 0 < j.val then (735 / 100 : ℝ) * |x ⟨j.val - 1, by omega⟩ -
            y ⟨j.val - 1, by omega⟩| else 0) := by
      by_cases hj0 : j.val = 0
      · rw [gradLeft, gradLeft, ite_eq_left hj0, ite_eq_left hj0,
          dite_eq_right (by omega), add_zero, neg_sub_neg]
        calc |arjevaniPhiDeriv (y j) - arjevaniPhiDeriv (x j)| ≤ |y j - x j| :=
              abs_arjevaniPhiDeriv_sub_le (y j) (x j)
          _ = |x j - y j| := abs_sub_comm (y j) (x j)
          _ ≤ Real.exp 1 * |x j - y j| := le_mul_of_one_le_left (abs_nonneg _) hone
      · rw [gradLeft, gradLeft, ite_eq_right hj0, ite_eq_right hj0,
          dite_eq_left (Nat.pos_of_ne_zero hj0)]; let jp : Fin d := ⟨j.val - 1, by omega⟩
        rw [show (-arjevaniPsi (-x jp) * arjevaniPhiDeriv (-x j) - arjevaniPsi (x jp) *
            arjevaniPhiDeriv (x j)) - (-arjevaniPsi (-y jp) * arjevaniPhiDeriv (-y j) -
            arjevaniPsi (y jp) * arjevaniPhiDeriv (y j)) =
            -(pairA (x jp) (x j) - pairA (y jp) (y j)) by simp only [pairA]; ring, abs_neg]
        linarith [abs_pairA_sub_le (x jp) (y jp) (x j) (y j)]
    have hright : |gradRight d x j - gradRight d y j| ≤
        (8 * Real.exp 1 * (1493 / 1000)) * (4133 / 1000) * |x j - y j| +
          (if h1 : j.val + 1 < d then (735 / 100 : ℝ) * |x ⟨j.val + 1, h1⟩ -
              y ⟨j.val + 1, h1⟩| else 0) := by
      by_cases hj1 : j.val + 1 < d
      · rw [gradRight, gradRight, dite_eq_left hj1, dite_eq_left hj1, dite_eq_left hj1]
        let jn : Fin d := ⟨j.val + 1, hj1⟩
        rw [show (-arjevaniPsiDeriv (-x j) * arjevaniPhi (-x jn) - arjevaniPsiDeriv (x j) *
            arjevaniPhi (x jn)) - (-arjevaniPsiDeriv (-y j) * arjevaniPhi (-y jn) -
            arjevaniPsiDeriv (y j) * arjevaniPhi (y jn)) =
            -(pairB (x j) (x jn) - pairB (y j) (y jn)) by simp only [pairB]; ring, abs_neg]
        exact abs_pairB_sub_le (x j) (y j) (x jn) (y jn)
      · rw [gradRight, gradRight, dite_eq_right hj1, dite_eq_right hj1,
          dite_eq_right hj1, sub_zero, abs_zero, add_zero]; positivity
    have hadd := abs_add_le (gradLeft d x j - gradLeft d y j) (gradRight d x j - gradRight d y j)
    rw [show (gradLeft d x j + gradRight d x j) - (gradLeft d y j + gradRight d y j) =
        (gradLeft d x j - gradLeft d y j) + (gradRight d x j - gradRight d y j) by ring]
    nlinarith [abs_nonneg (x j - y j)]
  have hschur := schur_tridiag_l2_bound (by norm_num) (by norm_num)
    (by norm_num : (1373 / 10 : ℝ) + 2 * (735 / 100) ≤ 152)
    (fun k ↦ x k - y k) (fun j ↦ arjevaniHardChainGrad d x j - arjevaniHardChainGrad d y j) hrow
  have hsq : ‖arjevaniHardChainGrad d x - arjevaniHardChainGrad d y‖ ^ 2 ≤ (152 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at hschur ⊢; exact hschur
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

private lemma psiDeriv_mul_phi_le (a b : ℝ) : arjevaniPsiDeriv a * arjevaniPhi b ≤ 1843 / 100 := by
  have hsqrt_e : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hprod_sqrt : (Real.sqrt 54 / Real.sqrt (Real.exp 1)) * Real.sqrt (2 * Real.pi * Real.exp 1) =
      Real.sqrt (108 * Real.pi) := by
    rw [show 2 * Real.pi * Real.exp 1 = (2 * Real.pi) * Real.exp 1 by ring,
      Real.sqrt_mul (by positivity), div_mul_eq_mul_div, ← mul_assoc,
      mul_div_cancel_right₀ _ hsqrt_e.ne', ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hmul : arjevaniPsiDeriv a * arjevaniPhi b ≤ Real.sqrt (108 * Real.pi) :=
    (mul_le_mul (arjevaniPsiDeriv_le a) (arjevaniPhi_lt b).le (arjevaniPhi_pos b).le
      (by positivity)).trans_eq hprod_sqrt
  exact hmul.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d4]⟩)

/-- **Uniform coordinate gradient bound**: `|arjevaniHardChainGrad d x j| ≤ 23`. -/
theorem norm_arjevaniHardChainGrad_apply_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |arjevaniHardChainGrad d x j| ≤ 23 := by
  rw [arjevaniHardChainGrad_eq_add]
  have hleft : |gradLeft d x j| ≤ Real.exp 1 * Real.sqrt (Real.exp 1) := by
    by_cases hj0 : j.val = 0
    · rw [gradLeft, ite_eq_left hj0, abs_neg, abs_of_pos (arjevaniPhiDeriv_pos _)]
      have hone : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [arjevaniPhiDeriv_le (x j), Real.sqrt_nonneg (Real.exp 1)]
    · rw [gradLeft, ite_eq_right hj0]; let jp : Fin d := ⟨j.val - 1, by omega⟩
      have hnn : 0 ≤ arjevaniPsi (-x jp) * arjevaniPhiDeriv (-x j) +
          arjevaniPsi (x jp) * arjevaniPhiDeriv (x j) :=
        add_nonneg (mul_nonneg (arjevaniPsi_nonneg _) (arjevaniPhiDeriv_pos _).le)
          (mul_nonneg (arjevaniPsi_nonneg _) (arjevaniPhiDeriv_pos _).le)
      rw [show -arjevaniPsi (-x jp) * arjevaniPhiDeriv (-x j) -
            arjevaniPsi (x jp) * arjevaniPhiDeriv (x j) =
          -(arjevaniPsi (-x jp) * arjevaniPhiDeriv (-x j) +
            arjevaniPsi (x jp) * arjevaniPhiDeriv (x j)) by ring, abs_neg, abs_of_nonneg hnn]
      have hp : ∀ a b : ℝ,
          arjevaniPsi a * arjevaniPhiDeriv b ≤ Real.exp 1 * Real.sqrt (Real.exp 1) :=
        fun a b ↦ mul_le_mul (arjevaniPsi_lt_exp_one a).le (arjevaniPhiDeriv_le b)
          (arjevaniPhiDeriv_pos b).le (Real.exp_pos 1).le
      rcases eval_neg_or_pos_zero (fun _ ↦ arjevaniPsi_of_le_half) (x jp) with hz | hz <;>
        simp [hz, hp]
  have hright : |gradRight d x j| ≤ 1843 / 100 := by
    by_cases hj1 : j.val + 1 < d
    · rw [gradRight, dite_eq_left hj1]; let jn : Fin d := ⟨j.val + 1, hj1⟩
      have hnn : 0 ≤ arjevaniPsiDeriv (-x j) * arjevaniPhi (-x jn) +
          arjevaniPsiDeriv (x j) * arjevaniPhi (x jn) :=
        add_nonneg (mul_nonneg (arjevaniPsiDeriv_nonneg _) (arjevaniPhi_pos _).le)
          (mul_nonneg (arjevaniPsiDeriv_nonneg _) (arjevaniPhi_pos _).le)
      rw [show -arjevaniPsiDeriv (-x j) * arjevaniPhi (-x jn) -
            arjevaniPsiDeriv (x j) * arjevaniPhi (x jn) =
          -(arjevaniPsiDeriv (-x j) * arjevaniPhi (-x jn) +
            arjevaniPsiDeriv (x j) * arjevaniPhi (x jn)) by ring, abs_neg, abs_of_nonneg hnn]
      rcases eval_neg_or_pos_zero (fun _ ↦ arjevaniPsiDeriv_of_le_half) (x j) with hz | hz <;>
        simp [hz, psiDeriv_mul_phi_le]
    · rw [gradRight, dite_eq_right hj1, abs_zero]; norm_num
  have h1 := mul_le_mul Real.exp_one_lt_d9.le sqrt_exp_one_le (Real.sqrt_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add hleft hright).trans (by linarith))

/-- Uniform $\ell_\infty$ supremum bound `(⨆ j : Fin d, |arjevaniHardChainGrad d x j|) ≤ 23`. -/
theorem iSup_abs_arjevaniHardChainGrad_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (⨆ j : Fin d, |arjevaniHardChainGrad d x j|) ≤ 23 := by
  cases d with
  | zero => simp
  | succ n => exact ciSup_le fun j ↦ norm_arjevaniHardChainGrad_apply_le (n + 1) x j

/-- Uniform `Finset.sup` $\ell_\infty$ bound on `arjevaniHardChainGrad d x`. -/
theorem finset_sup_nnnorm_arjevaniHardChainGrad_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (Finset.univ.sup fun j : Fin d ↦ ‖arjevaniHardChainGrad d x j‖₊) ≤ 23 :=
  Finset.sup_le fun j _ ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact norm_arjevaniHardChainGrad_apply_le d x j

/-- **One-step zero-chain propagation**:
`progressIndex 0 (arjevaniHardChainGrad d x) ≤ progressIndex (1 / 2) x + 1`. -/
theorem progressIndex_arjevaniHardChainGrad_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    progressIndex 0 (arjevaniHardChainGrad d x) ≤ progressIndex (1 / 2) x + 1 := by
  refine progressIndex_le_of_support_lt le_rfl fun j hj ↦ ?_; by_contra! hge
  have hj_pos : 0 < j.val := by omega
  have hprev := abs_le.mp (abs_le_of_progressIndex_le (x := x) (α := 1 / 2) ⟨j.val - 1, by omega⟩
    (by dsimp; omega))
  have hcurr := abs_le.mp (abs_le_of_progressIndex_le (x := x) (α := 1 / 2) j (by omega))
  apply hj; rw [arjevaniHardChainGrad_eq_add, gradLeft, gradRight, ite_eq_right hj_pos.ne',
    arjevaniPsi_of_le_half (by linarith [hprev.1]), arjevaniPsi_of_le_half hprev.2]
  split_ifs
  · rw [arjevaniPsiDeriv_of_le_half (by linarith [hcurr.1]), arjevaniPsiDeriv_of_le_half hcurr.2]
    ring
  · ring

/-- **Large gradient norm prior to final coordinate**:
if `progressIndex 1 x < d`, then `1 ≤ ‖arjevaniHardChainGrad d x‖`. -/
theorem one_le_norm_arjevaniHardChainGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (hprog : progressIndex 1 x < d) : 1 ≤ ‖arjevaniHardChainGrad d x‖ := by
  let j : Fin d := ⟨progressIndex 1 x, hprog⟩
  have hxj : |x j| ≤ 1 := abs_le_of_progressIndex_le j (by simp [j])
  have hphi_pos := one_le_arjevaniPhiDeriv_of_abs_le_one hxj
  have hphi_neg := one_le_arjevaniPhiDeriv_of_abs_le_one (t := -x j) (by simpa using hxj)
  have hterm1 : 1 ≤ -gradLeft d x j := by
    by_cases hk0 : progressIndex 1 x = 0
    · rw [gradLeft, ite_eq_left hk0]; linarith
    · rw [gradLeft, ite_eq_right hk0]
      obtain ⟨i, hi_eq, hi_gt⟩ := exists_abs_gt_of_pos_progressIndex (Nat.pos_of_ne_zero hk0)
      have hi_val : i = ⟨j.val - 1, by omega⟩ := by ext; simp [j]; omega
      rw [← hi_val]
      have h1 := mul_nonneg (arjevaniPsi_nonneg (-x i)) (arjevaniPhiDeriv_pos (-x j)).le
      have h2 := mul_nonneg (arjevaniPsi_nonneg (x i)) (arjevaniPhiDeriv_pos (x j)).le
      rcases lt_or_ge 1 (x i) with hpos | hle
      · nlinarith [one_lt_arjevaniPsi_of_one_lt hpos]
      · have hneg : 1 < -x i := (lt_abs.mp hi_gt).resolve_left (not_lt.mpr hle)
        nlinarith [one_lt_arjevaniPsi_of_one_lt hneg]
  have hterm2 : 0 ≤ -gradRight d x j := by
    rw [gradRight]; split_ifs with hj1
    · linarith [mul_nonneg (arjevaniPsiDeriv_nonneg (-x j))
        (arjevaniPhi_pos (-x ⟨j.val + 1, hj1⟩)).le,
        mul_nonneg (arjevaniPsiDeriv_nonneg (x j)) (arjevaniPhi_pos (x ⟨j.val + 1, hj1⟩)).le]
    · norm_num
  have habs_j : 1 ≤ |arjevaniHardChainGrad d x j| := by
    rw [arjevaniHardChainGrad_eq_add]
    exact (by linarith : 1 ≤ -(gradLeft d x j + gradRight d x j)).trans (neg_le_abs _)
  have hsq : |arjevaniHardChainGrad d x j| ^ 2 ≤ ‖arjevaniHardChainGrad d x‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (arjevaniHardChainGrad d x i))
      (Finset.mem_univ j)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt; exact habs_j.trans hsqrt

end HardChain

/-! ### 5. Scaled Objectives and Zero-Chain Instantiation -/

section Scaled

/-- Scalar-dilated objective `x ↦ a * f (lam⁻¹ • x)`. -/
@[expose] def scaledFun (a lam : ℝ) {E : Type*} [SMul ℝ E] (f : E → ℝ) (x : E) : ℝ :=
  a * f (lam⁻¹ • x)

/-- Definitional formula for `Optimization.scaledFun`. -/
theorem scaledFun_def (a lam : ℝ) {E : Type*} [SMul ℝ E] (f : E → ℝ) (x : E) :
    scaledFun a lam f x = a * f (lam⁻¹ • x) := rfl

/-- Scalar-dilated gradient field `x ↦ (a / lam) • g (lam⁻¹ • x)`. -/
@[expose] def scaledGrad (a lam : ℝ) {E : Type*} [SMul ℝ E] (g : E → E) (x : E) : E :=
  (a / lam) • g (lam⁻¹ • x)

/-- Definitional formula for `Optimization.scaledGrad`. -/
theorem scaledGrad_def (a lam : ℝ) {E : Type*} [SMul ℝ E] (g : E → E) (x : E) :
    scaledGrad a lam g x = (a / lam) • g (lam⁻¹ • x) := rfl

/-- Fréchet derivative rule for `scaledFun a lam f` on any real inner product space. -/
theorem hasFDerivAt_scaledFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a lam : ℝ) {f : E → ℝ} {g : E → E} {x : E}
    (hf : HasFDerivAt f (innerSL ℝ (g (lam⁻¹ • x))) (lam⁻¹ • x)) :
    HasFDerivAt (scaledFun a lam f) (innerSL ℝ (scaledGrad a lam g x)) x := by
  refine ((hf.comp x ((hasFDerivAt_id x).const_smul lam⁻¹)).const_mul a).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    innerSL_apply_apply, smul_eq_mul, scaledGrad_def, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `TauCeti.HasLipschitzGrad` transfer under `scaledFun` / `scaledGrad`. -/
theorem hasLipschitzGrad_scaledFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a lam L₀ : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L₀ f g) :
    TauCeti.HasLipschitzGrad (a * L₀ / lam ^ 2) (scaledFun a lam f) (scaledGrad a lam g) := by
  refine ⟨div_nonneg (mul_nonneg ha hf.nonneg) (sq_nonneg lam),
    fun x ↦ hasFDerivAt_scaledFun a lam (hf.hasFDerivAt (lam⁻¹ • x)), fun x y ↦ ?_⟩
  rw [scaledGrad_def, scaledGrad_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (div_nonneg ha hlam.le)]
  have hlip := hf.lipschitz (lam⁻¹ • x) (lam⁻¹ • y)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)] at hlip
  calc a / lam * ‖g (lam⁻¹ • x) - g (lam⁻¹ • y)‖ ≤ a / lam * (L₀ * (lam⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hlip (div_nonneg ha hlam.le)
    _ = a * L₀ / lam ^ 2 * ‖x - y‖ := by field_simp [hlam.ne']

/-- Smoothly scaled zero-chain objective `(L * lam^2 / 152) * arjevaniHardChain d (lam⁻¹ • x)`. -/
@[expose] def arjevaniScaledChain (d : ℕ) (L lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scaledFun (L * lam ^ 2 / 152) lam (arjevaniHardChain d) x

/-- Definitional formula for `Optimization.arjevaniScaledChain`. -/
theorem arjevaniScaledChain_def (d : ℕ) (L lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    arjevaniScaledChain d L lam x = (L * lam ^ 2 / 152) * arjevaniHardChain d (lam⁻¹ • x) := rfl

/-- Explicit gradient field `(L * lam / 152) • arjevaniHardChainGrad d (lam⁻¹ • x)`. -/
@[expose] def arjevaniScaledChainGrad (d : ℕ) (L lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (L * lam / 152) • arjevaniHardChainGrad d (lam⁻¹ • x)

/-- Definitional formula for `Optimization.arjevaniScaledChainGrad`. -/
theorem arjevaniScaledChainGrad_def (d : ℕ) (L lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    arjevaniScaledChainGrad d L lam x = (L * lam / 152) • arjevaniHardChainGrad d (lam⁻¹ • x) := rfl

/-- Coordinate evaluation formula for `arjevaniScaledChainGrad`. -/
@[simp, grind =]
theorem arjevaniScaledChainGrad_apply (d : ℕ) (L lam : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : arjevaniScaledChainGrad d L lam x j =
      (L * lam / 152) * arjevaniHardChainGrad d (lam⁻¹ • x) j := rfl

/-- Fréchet differentiability of `arjevaniScaledChain d L lam` for `lam ≠ 0`. -/
theorem hasFDerivAt_arjevaniScaledChain (d : ℕ) (L : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (arjevaniScaledChain d L lam)
      (innerSL ℝ (arjevaniScaledChainGrad d L lam x)) x := by
  have h := hasFDerivAt_scaledFun (L * lam ^ 2 / 152) lam
    (hasFDerivAt_arjevaniHardChain d (lam⁻¹ • x))
  have hgrad : scaledGrad (L * lam ^ 2 / 152) lam (arjevaniHardChainGrad d) x =
      arjevaniScaledChainGrad d L lam x := by
    rw [scaledGrad_def, arjevaniScaledChainGrad_def]; congr 1; field_simp [hlam]
  rwa [hgrad] at h

/-- **Scaled `L`-smoothness**: for `0 ≤ L` and `0 < lam`, `arjevaniScaledChain d L lam` has
`TauCeti.HasLipschitzGrad L`. -/
theorem hasLipschitzGrad_arjevaniScaledChain (d : ℕ) {L lam : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) :
    TauCeti.HasLipschitzGrad L (arjevaniScaledChain d L lam) (arjevaniScaledChainGrad d L lam) := by
  have h := hasLipschitzGrad_scaledFun (a := L * lam ^ 2 / 152) (lam := lam) (L₀ := 152)
    (by positivity) hlam (hasLipschitzGrad_arjevaniHardChain d)
  have hL_eq : L * lam ^ 2 / 152 * 152 / lam ^ 2 = L := by field_simp [hlam.ne']
  have hgrad_eq : scaledGrad (L * lam ^ 2 / 152) lam (arjevaniHardChainGrad d) =
      arjevaniScaledChainGrad d L lam := by
    ext x j; simp only [scaledGrad_def, arjevaniScaledChainGrad_def, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, show L * lam ^ 2 / 152 / lam = L * lam / 152 by
        field_simp [hlam.ne']]
  rwa [hL_eq, hgrad_eq] at h

/-- Scaled suboptimality bound `arjevaniScaledChain d L lam 0 - arjevaniScaledChain d L lam x`. -/
theorem arjevaniScaledChain_zero_sub_le (d : ℕ) {L : ℝ} (hL : 0 ≤ L) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : arjevaniScaledChain d L lam 0 - arjevaniScaledChain d L lam x ≤
      (L * lam ^ 2 / 152) * (12 * (d : ℝ)) := by
  rw [arjevaniScaledChain_def, arjevaniScaledChain_def, smul_zero, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (arjevaniHardChain_zero_sub_le d (lam⁻¹ • x)) (by positivity)

/-- `arjevaniScaledChain d L lam` is bounded below whenever `0 ≤ L`. -/
theorem bddBelow_range_arjevaniScaledChain (d : ℕ) {L : ℝ} (hL : 0 ≤ L) (lam : ℝ) :
    BddBelow (Set.range (arjevaniScaledChain d L lam)) :=
  ⟨arjevaniScaledChain d L lam 0 - (L * lam ^ 2 / 152) * (12 * (d : ℝ)), fun _ ⟨x, hx⟩ ↦
    hx ▸ by linarith [arjevaniScaledChain_zero_sub_le d hL lam x]⟩

/-- Scaled infimum suboptimality bound for `arjevaniScaledChain d L lam`. -/
theorem arjevaniScaledChain_zero_sub_sInf_le (d : ℕ) {L : ℝ} (hL : 0 ≤ L) (lam : ℝ) :
    arjevaniScaledChain d L lam 0 - sInf (Set.range (arjevaniScaledChain d L lam)) ≤
      (L * lam ^ 2 / 152) * (12 * (d : ℝ)) := by
  have hle : arjevaniScaledChain d L lam 0 - (L * lam ^ 2 / 152) * (12 * (d : ℝ)) ≤
      sInf (Set.range (arjevaniScaledChain d L lam)) :=
    le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ by
      linarith [arjevaniScaledChain_zero_sub_le d hL lam x]
  linarith

/-- Scaled uniform coordinate gradient bound `|arjevaniScaledChainGrad d L lam x j|`. -/
theorem norm_arjevaniScaledChainGrad_apply_le (d : ℕ) {L lam : ℝ} (hL : 0 ≤ L) (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |arjevaniScaledChainGrad d L lam x j| ≤ 23 * (L * lam / 152) := by
  rw [arjevaniScaledChainGrad_apply, abs_mul, abs_of_nonneg (by positivity), mul_comm 23]
  exact mul_le_mul_of_nonneg_left (norm_arjevaniHardChainGrad_apply_le d (lam⁻¹ • x) j)
    (by positivity)

/-- Scaled one-step zero-chain propagation for `arjevaniScaledChainGrad`. -/
theorem progressIndex_arjevaniScaledChainGrad_le (d : ℕ) {L lam : ℝ} (hL : 0 < L)
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    progressIndex 0 (arjevaniScaledChainGrad d L lam x) ≤ progressIndex (lam / 2) x + 1 := by
  rw [arjevaniScaledChainGrad_def, progressIndex_smul (by positivity : 0 < L * lam / 152), zero_div]
  have h := progressIndex_arjevaniHardChainGrad_le d (lam⁻¹ • x)
  rwa [progressIndex_smul (inv_pos.mpr hlam), show (1 / 2 : ℝ) / lam⁻¹ = lam / 2 by field_simp] at h

/-- Scaled gradient norm lower bound prior to reaching coordinate `d`. -/
theorem div_le_norm_arjevaniScaledChainGrad (d : ℕ) {L lam : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) (hprog : progressIndex lam x < d) :
    L * lam / 152 ≤ ‖arjevaniScaledChainGrad d L lam x‖ := by
  rw [arjevaniScaledChainGrad_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hprog' : progressIndex 1 (lam⁻¹ • x) < d := by
    rwa [progressIndex_smul (inv_pos.mpr hlam), show (1 : ℝ) / lam⁻¹ = lam by field_simp]
  calc L * lam / 152 = (L * lam / 152) * 1 := (mul_one _).symm
    _ ≤ (L * lam / 152) * ‖arjevaniHardChainGrad d (lam⁻¹ • x)‖ :=
      mul_le_mul_of_nonneg_left (one_le_norm_arjevaniHardChainGrad d (lam⁻¹ • x) hprog')
        (by positivity)
end Scaled

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity and chain-advancement witness**: on `EuclideanSpace ℝ (Fin 3)`, `x₀ = 0`,
`x₁ = !₂[2, 0, 0]`, `x₂ = !₂[2, 2, 0]` attain `progressIndex 0 (∇H x) = progressIndex (1 / 2) x + 1`
with values `1, 2, 3`, while on `EuclideanSpace ℝ (Fin 2)`, `y = !₂[1, 0]` witnesses
`progressIndex 1 y = 0 < 2`, `progressIndex (1 / 2) y = 1`, `progressIndex 0 (∇H y) = 2`, and
`1 ≤ ‖∇H y‖`. -/
private theorem exists_arjevaniHardChain_advancement_witness :
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    let x₁ : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 3) := !₂[2, 2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    progressIndex (1 / 2) x₀ = 0 ∧ progressIndex 0 (arjevaniHardChainGrad 3 x₀) = 1 ∧
      progressIndex (1 / 2) x₁ = 1 ∧ progressIndex 0 (arjevaniHardChainGrad 3 x₁) = 2 ∧
      progressIndex (1 / 2) x₂ = 2 ∧ progressIndex 0 (arjevaniHardChainGrad 3 x₂) = 3 ∧
      progressIndex 1 y = 0 ∧ progressIndex (1 / 2) y = 1 ∧
      progressIndex 0 (arjevaniHardChainGrad 2 y) = 2 ∧ 1 ≤ ‖arjevaniHardChainGrad 2 y‖ := by
  intro x₀ x₁ x₂ y
  have hx0_p : progressIndex (1 / 2) x₀ = 0 := progressIndex_zero_vec (by norm_num)
  have hx1_p : progressIndex (1 / 2) x₁ = 1 :=
    le_antisymm (progressIndex_le_of_support_lt (by norm_num) fun i _ ↦ by
      fin_cases i <;> simp_all [x₁])
      (le_progressIndex_of_abs_lt (x := x₁) (i := 0) (by simp [x₁]; norm_num))
  have hx2_p : progressIndex (1 / 2) x₂ = 2 :=
    le_antisymm (progressIndex_le_of_support_lt (by norm_num) fun i _ ↦ by
      fin_cases i <;> simp_all [x₂])
      (le_progressIndex_of_abs_lt (x := x₂) (i := 1) (by simp [x₂]; norm_num))
  have hx0_g : progressIndex 0 (arjevaniHardChainGrad 3 x₀) = 1 := by
    refine le_antisymm
      (by have h := progressIndex_arjevaniHardChainGrad_le 3 x₀; rwa [hx0_p, zero_add] at h)
      (le_progressIndex_of_abs_lt (x := arjevaniHardChainGrad 3 x₀) (i := 0) ?_)
    rw [arjevaniHardChainGrad_apply]
    simp only [Fin.val_zero, ↓reduceIte, Nat.zero_add, show (1 : ℕ) < 3 by decide, ↓reduceDIte,
      show x₀ 0 = 0 from rfl, show x₀ ⟨1, by decide⟩ = 0 from rfl, neg_zero,
      arjevaniPsiDeriv_zero, zero_mul, sub_zero, add_zero, abs_neg,
      abs_of_pos (arjevaniPhiDeriv_pos 0)]
    exact arjevaniPhiDeriv_pos 0
  have hx1_g : progressIndex 0 (arjevaniHardChainGrad 3 x₁) = 2 := by
    refine le_antisymm (by have h := progressIndex_arjevaniHardChainGrad_le 3 x₁; rwa [hx1_p] at h)
      (le_progressIndex_of_abs_lt (x := arjevaniHardChainGrad 3 x₁) (i := 1) ?_)
    rw [arjevaniHardChainGrad_apply]
    have h0 : x₁ ⟨0, by norm_num⟩ = 2 := by simp [x₁]
    have h1 : x₁ 1 = 0 := by simp [x₁]
    have h2 : x₁ ⟨2, by decide⟩ = 0 := by simp [x₁]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, h0, h1, h2,
      show (1 : ℕ) + 1 < 3 by decide, ↓reduceDIte, neg_zero, arjevaniPsiDeriv_zero, zero_mul,
      arjevaniPsi_of_le_half (by norm_num : (-2 : ℝ) ≤ 1 / 2), zero_sub, sub_zero, add_zero,
      abs_neg]
    have hp := mul_pos (arjevaniPsi_pos_of_half_lt (t := 2) (by norm_num)) (arjevaniPhiDeriv_pos 0)
    rwa [abs_of_pos hp]
  have hx2_g : progressIndex 0 (arjevaniHardChainGrad 3 x₂) = 3 := by
    refine le_antisymm (progressIndex_le_dim 0 _)
      (le_progressIndex_of_abs_lt (x := arjevaniHardChainGrad 3 x₂) (i := 2) ?_)
    rw [arjevaniHardChainGrad_apply]
    have h1 : x₂ ⟨(2 : Fin 3).val - 1, by omega⟩ = 2 := by simp [x₂]
    have h2 : x₂ 2 = 0 := by simp [x₂]
    simp only [show ¬((2 : Fin 3).val = 0) by decide, ↓reduceIte, add_zero, h1, h2,
      show ¬((2 : Fin 3).val + 1 < 3) by decide, ↓reduceDIte,
      arjevaniPsi_of_le_half (by norm_num : (-2 : ℝ) ≤ 1 / 2), zero_mul, neg_zero, zero_sub,
      abs_neg]
    have hp := mul_pos (arjevaniPsi_pos_of_half_lt (t := 2) (by norm_num)) (arjevaniPhiDeriv_pos 0)
    rwa [abs_of_pos hp]
  have hy_1 : progressIndex 1 y = 0 :=
    progressIndex_eq_zero_iff.mpr fun i ↦ by fin_cases i <;> simp [y]
  have hy_h : progressIndex (1 / 2) y = 1 :=
    le_antisymm (progressIndex_le_of_support_lt (by norm_num) fun i _ ↦ by
      fin_cases i <;> simp_all [y])
      (le_progressIndex_of_abs_lt (x := y) (i := 0) (by simp [y]; norm_num))
  have hy_g : progressIndex 0 (arjevaniHardChainGrad 2 y) = 2 := by
    refine le_antisymm (progressIndex_le_dim 0 _)
      (le_progressIndex_of_abs_lt (x := arjevaniHardChainGrad 2 y) (i := 1) ?_)
    rw [arjevaniHardChainGrad_apply]
    have h0 : y ⟨(1 : Fin 2).val - 1, by omega⟩ = 1 := by simp [y]
    have h1 : y 1 = 0 := by simp [y]
    simp only [show ¬((1 : Fin 2).val = 0) by decide, ↓reduceIte, add_zero, h0, h1,
      show ¬((1 : Fin 2).val + 1 < 2) by decide, ↓reduceDIte, zero_mul, neg_zero, zero_sub,
      arjevaniPsi_of_le_half (by norm_num : (-1 : ℝ) ≤ 1 / 2), arjevaniPsi_one, one_mul, abs_neg,
      abs_of_pos (arjevaniPhiDeriv_pos 0)]
    exact arjevaniPhiDeriv_pos 0
  exact ⟨hx0_p, hx0_g, hx1_p, hx1_g, hx2_p, hx2_g, hy_1, hy_h, hy_g,
    one_le_norm_arjevaniHardChainGrad 2 y (by rw [hy_1]; decide)⟩

/-- **Sharpness witness for `progressIndex 1 x < d`**: on `EuclideanSpace ℝ (Fin 2)`, the vector
`x = !₂[10, 10]` satisfies `progressIndex 1 x = 2` (so `¬ progressIndex 1 x < 2`) and
`‖arjevaniHardChainGrad 2 x‖ < 1`. -/
theorem exists_arjevaniHardChain_sharpness_dimTwo :
    ∃ x : EuclideanSpace ℝ (Fin 2), progressIndex 1 x = 2 ∧ ‖arjevaniHardChainGrad 2 x‖ < 1 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[10, 10]
  refine ⟨x, le_antisymm (progressIndex_le_dim 1 x)
      (le_progressIndex_of_abs_lt (x := x) (i := 1) (by simp [x])), ?_⟩
  have hexp50 : (50 : ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50 : ℝ)]
  have hphi10' : arjevaniPhiDeriv 10 ≤ 1 / 25 := by
    rw [arjevaniPhiDeriv_def, show -(10 : ℝ) ^ 2 / 2 = -50 by norm_num, Real.exp_neg]
    have hinv := (inv_le_inv₀ (Real.exp_pos 50) (by norm_num : (0 : ℝ) < 50)).mpr hexp50
    calc Real.sqrt (Real.exp 1) * (Real.exp 50)⁻¹ ≤ 2 * (50 : ℝ)⁻¹ :=
          mul_le_mul (sqrt_exp_one_le.trans (by norm_num)) hinv (by positivity) (by norm_num)
      _ = 1 / 25 := by norm_num
  have hpsi10 : arjevaniPsi 10 ≤ 3 := (arjevaniPsi_lt_exp_one 10).le.trans Real.exp_one_lt_three.le
  have hpsi10' : arjevaniPsiDeriv 10 ≤ 12 / 6859 := by
    rw [arjevaniPsiDeriv_def, ite_eq_right (fun h ↦ by linarith)]
    have hexp : Real.exp (1 - 1 / (2 * (10 : ℝ) - 1) ^ 2) ≤ 3 :=
      (Real.exp_lt_exp.mpr (by norm_num)).le.trans Real.exp_one_lt_three.le
    exact (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans_eq (by norm_num)
  have hphi10 : arjevaniPhi 10 ≤ 5 :=
    (arjevaniPhi_lt 10).le.trans (sqrt_two_pi_exp_le.trans (by norm_num))
  have hg0 : |arjevaniHardChainGrad 2 x 0| ≤ 1 / 20 := by
    rw [arjevaniHardChainGrad_apply]
    have h0 : x 0 = 10 := by simp [x]
    have h1 : x ⟨0 + 1, Nat.one_lt_ofNat⟩ = 10 := by simp [x]
    simp only [Fin.val_zero, ↓reduceIte, Nat.zero_add, Nat.one_lt_ofNat, ↓reduceDIte, h0, h1,
      arjevaniPsiDeriv_of_le_half (by norm_num : (-10 : ℝ) ≤ 1 / 2), zero_mul, neg_zero, zero_sub]
    rw [show -arjevaniPhiDeriv 10 + -(arjevaniPsiDeriv 10 * arjevaniPhi 10) =
        -(arjevaniPhiDeriv 10 + arjevaniPsiDeriv 10 * arjevaniPhi 10) by ring, abs_neg,
      abs_of_nonneg (add_nonneg (arjevaniPhiDeriv_pos _).le
        (mul_nonneg (arjevaniPsiDeriv_nonneg _) (arjevaniPhi_pos _).le))]
    linarith [mul_le_mul hpsi10' hphi10 (arjevaniPhi_pos _).le (by norm_num)]
  have hg1 : |arjevaniHardChainGrad 2 x 1| ≤ 3 / 25 := by
    rw [arjevaniHardChainGrad_apply]
    have h0 : x ⟨(1 : Fin 2).val - 1, by omega⟩ = 10 := by simp [x]
    have h1 : x 1 = 10 := by simp [x]
    simp only [show ¬((1 : Fin 2).val = 0) by decide, ↓reduceIte, add_zero, h0, h1,
      show ¬((1 : Fin 2).val + 1 < 2) by decide, ↓reduceDIte, zero_mul, neg_zero, zero_sub,
      arjevaniPsi_of_le_half (by norm_num : (-10 : ℝ) ≤ 1 / 2), abs_neg,
      abs_of_nonneg (mul_nonneg (arjevaniPsi_nonneg _) (arjevaniPhiDeriv_pos _).le)]
    exact (mul_le_mul hpsi10 hphi10' (arjevaniPhiDeriv_pos _).le (by norm_num)).trans_eq
      (by norm_num)
  have hsq : ‖arjevaniHardChainGrad 2 x‖ ^ 2 < 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hs0 : (arjevaniHardChainGrad 2 x 0) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hg0 2)
    have hs1 : (arjevaniHardChainGrad 2 x 1) ^ 2 ≤ (3 / 25 : ℝ) ^ 2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hg1 2)
    linarith [show (1 / 20 : ℝ) ^ 2 + (3 / 25 : ℝ) ^ 2 < 1 by norm_num]
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hsq)

end Witnesses

end Optimization

end
