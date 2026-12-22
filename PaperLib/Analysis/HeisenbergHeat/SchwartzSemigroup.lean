/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelBounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Schwartz Heat Kernel and $C_0$ Contraction Semigroup on $\mathbf{H}_n$

This module establishes the Heisenberg group convolution representation of the heat semigroup,
Schwartz-class rapid decay of all spatial derivatives of the unit-time Gaveau–Hulanicki heat
kernel $h_1 \in \mathcal{S}(\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}, \mathbb{R})$,
and the strongly continuous contraction semigroup
`HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty` on $C_0(\mathbf{H}_n, \mathbb{R})$,
together with pointwise Bochner-integral evaluation lemmas.

## Main declarations

- `HeisenbergGroupN.heisenbergConv`, `HeisenbergGroupN.heisenbergConv_def`,
  `HeisenbergGroupN.heisenbergConv_eq_right`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_eq_heisenbergConv`,
  `HeisenbergGroupN.heisenbergHeatKernel_heisenbergConv`
- `HeisenbergGroupN.heisenbergHeatSchwartz`, `HeisenbergGroupN.heisenbergHeatSchwartz_apply`
- `HeisenbergGroupN.zeroAtInftyEvalCLM`, `HeisenbergGroupN.zeroAtInftyEvalCLM_apply`,
  `HeisenbergGroupN.zeroAtInfty_intervalIntegral_apply`,
  `HeisenbergGroupN.zeroAtInfty_setIntegral_Ioo_apply`
- `HeisenbergGroupN.continuous_heisenbergHeatSemigroup_zeroAtInfty`,
  `HeisenbergGroupN.vanish_heisenbergHeatSemigroup_zeroAtInfty`,
  `HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty`,
  `HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty_apply`,
  `HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty_of_nonpos`,
  `HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty_zero`,
  `HeisenbergGroupN.norm_heisenbergHeatSemigroupZeroAtInfty_le`,
  `HeisenbergGroupN.opNorm_heisenbergHeatSemigroupZeroAtInfty_le`,
  `HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty_mono`,
  `HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty_nonneg`,
  `HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty_pos`,
  `HeisenbergGroupN.heisenbergHeatSemigroupZeroAtInfty_add`,
  `HeisenbergGroupN.continuous_heisenbergHeatSemigroupZeroAtInfty`,
  `HeisenbergGroupN.continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty`

## References

* Zineb Sabbagh, Ahmad Z. Fino, Mokhtar Kirane, *The Fujita exponent for a heat equation with
  mixed local and nonlocal nonlinearities on the Heisenberg group*, arXiv:2507.16411 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real RealInnerProductSpace SchwartzMap ZeroAtInfty

namespace HeisenbergGroupN

/-! ### 1. Heisenberg Group Convolution -/

section Convolution

/-- **Heisenberg group convolution** $(f *_{\mathbf{H}_n} g)(\eta) =
\int_{\mathbf{H}_n} f(\eta \xi^{-1})\, g(\xi)\,d\xi$ with respect to Haar measure on
`HeisenbergGroupN n`. -/
noncomputable def heisenbergConv {n : ℕ} (f g : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) : ℝ :=
  ∫ ξ : HeisenbergGroupN n, f (η * ξ⁻¹) * g ξ

/-- Definitional unfolding of `HeisenbergGroupN.heisenbergConv`. -/
theorem heisenbergConv_def {n : ℕ} (f g : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    heisenbergConv f g η = ∫ ξ : HeisenbergGroupN n, f (η * ξ⁻¹) * g ξ := rfl

/-- Right-variable representation of Heisenberg group convolution via Haar bi-invariance and
inversion invariance:
$(f *_{\mathbf{H}_n} g)(\eta) = \int_{\mathbf{H}_n} f(\xi)\, g(\xi^{-1} \eta)\,d\xi$. -/
theorem heisenbergConv_eq_right {n : ℕ} (f g : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    heisenbergConv f g η = ∫ ξ : HeisenbergGroupN n, f ξ * g (ξ⁻¹ * η) := by
  rw [heisenbergConv_def]
  have h1 := integral_inv_eq_self (fun ξ : HeisenbergGroupN n ↦ f (η * ξ) * g ξ⁻¹)
    (volume : Measure (HeisenbergGroupN n))
  have h2 := integral_mul_left_eq_self (μ := (volume : Measure (HeisenbergGroupN n)))
    (fun ξ : HeisenbergGroupN n ↦ f ξ * g (ξ⁻¹ * η)) η
  simp only [mul_inv_rev, inv_mul_cancel_right] at h2
  rw [← h2, ← h1]; simp only [inv_inv]

/-- For $t > 0$, the Heisenberg heat semigroup coincides with right group convolution against the
Gaveau–Hulanicki heat kernel:
$(e^{t \Delta_{\mathrm{H}}} f)(\eta) = (f *_{\mathbf{H}_n} h_t)(\eta)$. -/
theorem heisenbergHeatSemigroup_eq_heisenbergConv {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : HeisenbergGroupN n → ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t f η = heisenbergConv f (heisenbergHeatKernel n t) η := by
  rw [heisenbergHeatSemigroup_eq_right ht, heisenbergConv_def]

/-- Convolution semigroup identity in `heisenbergConv` notation: for $n \ge 1$ and $s, t > 0$,
$(h_t *_{\mathbf{H}_n} h_s)(\eta) = h_{t + s}(\eta)$. -/
theorem heisenbergHeatKernel_heisenbergConv {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (η : HeisenbergGroupN n) :
    heisenbergConv (heisenbergHeatKernel n t) (heisenbergHeatKernel n s) η =
      heisenbergHeatKernel n (t + s) η := by
  rw [heisenbergConv_eq_right, heisenbergHeatKernel_conv hn ht hs]

end Convolution

/-! ### 2. Schwartz-Class Decay of the Unit-Time Heat Kernel -/

section SchwartzKernel

private abbrev ProdSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private noncomputable def radSq (n : ℕ) (p : ProdSpace n) : ℝ := ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2

private theorem contDiff_radSq (n : ℕ) : ContDiff ℝ ∞ (radSq n) := by
  have hsq : ∀ f : ProdSpace n → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun p ↦ ‖f p‖ ^ 2) := fun f hf ↦ by
    rw [show (fun p ↦ ‖f p‖ ^ 2) = fun p ↦ ∑ j : Fin n, (f p j) ^ 2 by
      ext p; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]]
    exact ContDiff.sum fun j _ ↦ ((EuclideanSpace.proj j).contDiff.comp hf).pow 2
  exact (hsq _ contDiff_fst).add (hsq _ (contDiff_fst.comp contDiff_snd))

private theorem norm_iteratedFDeriv_clm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {j : ℕ} (hj : 1 ≤ j) (x : E) : ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]; exact norm_nonneg L

private theorem norm_iteratedFDeriv_radSq_le (n m : ℕ) :
    ∃ C ≥ 1, ∀ j, 1 ≤ j → j ≤ m → ∀ p : ProdSpace n,
      ‖iteratedFDeriv ℝ j (radSq n) p‖ ≤ C * (1 + ‖p‖) := by
  let C₀ : ℝ := ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i (radSq n) 0‖
  refine ⟨4 + C₀ + 1, by
    have : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; linarith, fun j hj1 hjm p₀ ↦ ?_⟩
  let L : ProdSpace n →L[ℝ] ℝ := (2 : ℝ) • ((innerSL ℝ p₀.1).comp (ContinuousLinearMap.fst ℝ _ _) +
    (innerSL ℝ p₀.2.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hL_norm : ‖L‖ ≤ 4 * ‖p₀‖ := L.opNorm_le_bound (by positivity) fun u ↦ by
    simp only [L, smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
    have hi1 : |inner ℝ p₀.1 u.1| ≤ ‖p₀‖ * ‖u‖ := (abs_real_inner_le_norm p₀.1 u.1).trans
      (mul_le_mul (norm_fst_le p₀) (norm_fst_le u) (norm_nonneg _) (norm_nonneg _))
    have hi2 : |inner ℝ p₀.2.1 u.2.1| ≤ ‖p₀‖ * ‖u‖ :=
      (abs_real_inner_le_norm p₀.2.1 u.2.1).trans (mul_le_mul
        ((norm_fst_le p₀.2).trans (norm_snd_le p₀)) ((norm_fst_le u.2).trans (norm_snd_le u))
        (norm_nonneg _) (norm_nonneg _))
    rw [abs_mul, abs_of_pos zero_lt_two]
    linarith [abs_add_le (inner ℝ p₀.1 u.1) (inner ℝ p₀.2.1 u.2.1)]
  have hdecomp : radSq n = ((fun _ ↦ radSq n p₀ - L p₀) + ⇑L) + (fun p ↦ radSq n (p - p₀)) := by
    ext p; simp only [Pi.add_apply, radSq, L, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    have hx := @norm_add_sq_real _ _ _ p₀.1 (p.1 - p₀.1)
    have hy := @norm_add_sq_real _ _ _ p₀.2.1 (p.2.1 - p₀.2.1)
    simp only [add_sub_cancel] at hx hy; rw [hx, hy, inner_sub_right, inner_sub_right]; ring
  have hc1 : ContDiffAt ℝ j ((fun _ : ProdSpace n ↦ radSq n p₀ - L p₀) + ⇑L) p₀ :=
    (contDiff_const.add L.contDiff).contDiffAt.of_le le_rfl
  have hc2 : ContDiffAt ℝ j (fun p ↦ radSq n (p - p₀)) p₀ :=
    (((contDiff_radSq n).comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (by simp)
  rw [hdecomp, iteratedFDeriv_add_apply hc1 hc2]
  have h1_le : ‖iteratedFDeriv ℝ j ((fun _ : ProdSpace n ↦ radSq n p₀ - L p₀) + ⇑L) p₀‖ ≤
      4 * ‖p₀‖ := by
    rw [iteratedFDeriv_add_apply (contDiff_const.contDiffAt.of_le le_rfl)
      (L.contDiff.contDiffAt.of_le le_rfl),
      iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, zero_add]
    exact (norm_iteratedFDeriv_clm_le L hj1 p₀).trans hL_norm
  have h2_eq : ‖iteratedFDeriv ℝ j (fun p ↦ radSq n (p - p₀)) p₀‖ ≤ C₀ := by
    rw [iteratedFDeriv_comp_sub, sub_self]
    exact Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i (radSq n) 0‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact (norm_add_le _ _).trans <| (add_le_add h1_le h2_eq).trans (by nlinarith [norm_nonneg p₀])

private theorem norm_iteratedFDeriv_real_comp_const_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → ℝ} {f : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (q : E) {c M D : ℝ} {i : ℕ}
    (hD1 : 1 ≤ D) (hcD : |c| * M ≤ D) (hg_bd : ∀ j ≤ i, ‖iteratedFDeriv ℝ j g (c * f q)‖ ≤ 1)
    (hf_bd : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j f q‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (fun x ↦ g (c * f x)) q‖ ≤ (Nat.factorial i : ℝ) * D ^ i := by
  have hcomp := norm_iteratedFDeriv_comp_le (n := i) (N := ∞) hg (contDiff_const.mul hf)
    (by simp) q (C := 1) (D := D) hg_bd fun j hj1 hji ↦ by
      have hsm : iteratedFDeriv ℝ j (fun x ↦ c * f x) q = c • iteratedFDeriv ℝ j f q :=
        iteratedFDeriv_const_smul_apply (i := j) (a := c) (hf.contDiffAt.of_le (by simp))
      rw [hsm, norm_smul, Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_left (hf_bd j hj1 hji) (abs_nonneg c)).trans hcD).trans
        (by simpa using pow_le_pow_right₀ hD1 hj1)
  simpa [Function.comp_def, mul_one] using hcomp

private theorem contDiffOn_iteratedFDeriv_param {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} (hU : IsOpen U) {H : E × F → G}
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ univ)) :
    ∀ k : ℕ, ContDiffOn ℝ ∞
      (fun z : E × F ↦ iteratedFDeriv ℝ k (fun x ↦ H (x, z.2)) z.1) (U ×ˢ univ)
  | 0 => by
    rw [show (fun z : E × F ↦ iteratedFDeriv ℝ 0 (fun x ↦ H (x, z.2)) z.1) =
        fun z ↦ (continuousMultilinearCurryFin0 ℝ E G).symm (H z) by
      ext z m; simp [iteratedFDeriv_zero_apply]]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.contDiff.comp_contDiffOn hH
  | k + 1 => by
    have ih := contDiffOn_iteratedFDeriv_param hU hH k
    have hopen : IsOpen (U ×ˢ (univ : Set F)) := hU.prod isOpen_univ
    have hfderiv : ContDiffOn ℝ ∞
        (fderiv ℝ (fun z : E × F ↦ iteratedFDeriv ℝ k (fun x ↦ H (x, z.2)) z.1)) (U ×ˢ univ) :=
      (ih.fderivWithin hopen.uniqueDiffOn (by simp) : ContDiffOn ℝ ∞ _ _).congr
        fun z hz ↦ (fderivWithin_of_isOpen hopen hz).symm
    let inlL : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
    let compL := (ContinuousLinearMap.compL ℝ E (E × F)
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) G)).flip inlL
    let curryL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) G
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine (curryL.contDiff.comp_contDiffOn (compL.contDiff.comp_contDiffOn hfderiv)).congr
      fun z hz ↦ ?_
    have hinl : HasFDerivAt (fun x : E ↦ (x, z.2)) inlL z.1 := by
      simpa [inlL, ContinuousLinearMap.inl] using
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hcomp :=
      ((ih.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.1 hinl
    ext m
    change iteratedFDeriv ℝ (k + 1) (fun x ↦ H (x, z.2)) z.1 m =
      curryL (compL (fderiv ℝ (fun w : E × F ↦ iteratedFDeriv ℝ k (fun x' ↦ H (x', w.2)) w.1) z)) m
    rw [iteratedFDeriv_succ_apply_left]
    change ((fderiv ℝ ((fun w : E × F ↦ iteratedFDeriv ℝ k (fun x' ↦ H (x', w.2)) w.1) ∘
      fun x : E ↦ (x, z.2)) z.1) (m 0)) (Fin.tail m) = _
    rw [hcomp.fderiv]; rfl

private theorem poly_bound_iteratedFDeriv_heisenbergHeatKernel_unit {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) : ∃ B > 0, ∀ p : ProdSpace n,
      ‖iteratedFDeriv ℝ m (heisenbergHeatKernel n 1 ∘ equivProd.symm) p‖ ≤
        B * (1 + ‖p‖) ^ m := by
  obtain ⟨C_rad, hC_rad1, hC_rad⟩ := norm_iteratedFDeriv_radSq_le n m
  let tauL : ProdSpace n →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have htauL : ‖tauL‖ ≤ 1 := tauL.opNorm_le_bound zero_le_one fun u ↦ by
    simpa [tauL] using (norm_snd_le u.2).trans (norm_snd_le u)
  let F : ProdSpace n → ℝ → ℝ := fun q s ↦ Real.cos ((s / 4) * q.2.2) *
    Real.exp (-(sCothR s / 4) * radSq n q) * sinhRatioR s ^ n
  let coeff : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (m - i) : ℝ)
  let pre : ℝ := 1 / (2 * (4 * π) ^ (n + 1))
  let I_s : ℝ := ∫ s : ℝ, (coeff * C_rad ^ m) * (1 + |s|) ^ m * sinhRatioR s ^ n
  have hI_s_nn : 0 ≤ I_s := integral_nonneg fun s ↦ by
    have : 0 ≤ coeff := Finset.sum_nonneg fun _ _ ↦ by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg this (by positivity)) (by positivity))
      (pow_nonneg (sinhRatioR_pos s).le n)
  refine ⟨pre * (I_s + 1), by positivity, fun p₀ ↦ ?_⟩
  let U : Set (ProdSpace n) := ball p₀ 1; have hU : IsOpen U := isOpen_ball
  let H : ProdSpace n × (ℝ × ℝ) → ℝ := fun w ↦
    Real.cos (w.2.1 * w.1.2.2) * Real.exp (-w.2.2 * radSq n w.1)
  have hH_smooth : ContDiffOn ℝ ∞ H (U ×ˢ univ) :=
    ((Real.contDiff_cos.comp ((contDiff_fst.comp contDiff_snd).mul
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).mul
      (Real.contDiff_exp.comp ((contDiff_snd.comp contDiff_snd).neg.mul
        ((contDiff_radSq n).comp contDiff_fst)))).contDiffOn
  have hF_bd : ∀ (i : ℕ), i ≤ m → ∀ (q : ProdSpace n) (s : ℝ),
      ‖iteratedFDeriv ℝ i (fun q' ↦ F q' s) q‖ ≤
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Nat.factorial j : ℝ) *
          (Nat.factorial (i - j) : ℝ)) * (C_rad * (1 + ‖q‖)) ^ i * (1 + |s|) ^ i *
          sinhRatioR s ^ n := fun i hi q s ↦ by
    have h1 : ContDiff ℝ ∞ (fun q' : ProdSpace n ↦ Real.cos ((s / 4) * q'.2.2)) :=
      Real.contDiff_cos.comp (contDiff_const.mul tauL.contDiff)
    have h2 : ContDiff ℝ ∞ (fun q' : ProdSpace n ↦ Real.exp (-(sCothR s / 4) * radSq n q')) :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_radSq n))
    have hsmul : iteratedFDeriv ℝ i (fun q' ↦ F q' s) q = sinhRatioR s ^ n •
        iteratedFDeriv ℝ i (fun q' ↦ Real.cos ((s / 4) * q'.2.2) *
          Real.exp (-(sCothR s / 4) * radSq n q')) q := by
      rw [show (fun q' ↦ F q' s) = sinhRatioR s ^ n •
          fun q' ↦ Real.cos ((s / 4) * q'.2.2) * Real.exp (-(sCothR s / 4) * radSq n q') by
        ext q'; simp only [F, Pi.smul_apply, smul_eq_mul]; ring]
      exact iteratedFDeriv_const_smul_apply (i := i) ((h1.mul h2).contDiffAt.of_le (by simp))
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sinhRatioR_pos s).le n)]
    have hD1 : 1 ≤ (1 + |s|) * (C_rad * (1 + ‖q‖)) :=
      one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg s])
        (one_le_mul_of_one_le_of_one_le hC_rad1 (by linarith [norm_nonneg q]))
    have hcos_bd : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun q' ↦ Real.cos ((s / 4) * q'.2.2)) q‖ ≤
        (Nat.factorial j : ℝ) * ((1 + |s|) * (C_rad * (1 + ‖q‖))) ^ j := fun j hj ↦
      norm_iteratedFDeriv_real_comp_const_mul Real.contDiff_cos tauL.contDiff q hD1
        (M := C_rad * (1 + ‖q‖)) (mul_le_mul (by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [abs_nonneg s])
          le_rfl (by positivity) (by positivity))
        (fun l _ ↦ by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
                      exact Real.abs_iteratedDeriv_cos_le_one l _)
        (fun l hl1 _ ↦ (norm_iteratedFDeriv_clm_le tauL hl1 q).trans <|
          htauL.trans (by nlinarith [norm_nonneg q]))
    have hexp_bd : ∀ j ≤ i,
        ‖iteratedFDeriv ℝ j (fun q' ↦ Real.exp (-(sCothR s / 4) * radSq n q')) q‖ ≤
        (Nat.factorial j : ℝ) * ((1 + |s|) * (C_rad * (1 + ‖q‖))) ^ j := fun j hj ↦
      norm_iteratedFDeriv_real_comp_const_mul Real.contDiff_exp (contDiff_radSq n) q hD1
        (M := C_rad * (1 + ‖q‖)) (by
          rw [abs_neg, abs_div, abs_of_pos (sCothR_pos s), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          exact mul_le_mul_of_nonneg_right
            (by linarith [sCothR_le_one_add_abs s, abs_nonneg s]) (by positivity))
        (fun l _ ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            show iteratedDeriv l Real.exp (-(sCothR s / 4) * radSq n q) =
              Real.exp (-(sCothR s / 4) * radSq n q) by
              simpa using congrFun (iteratedDeriv_exp_const_mul l (1 : ℝ)) _,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity [sCothR_pos s]))
            (by dsimp [radSq]; positivity))
        (fun l hl1 hlj ↦ hC_rad l hl1 (hlj.trans (hj.trans hi)) q)
    have hsum : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (fun q' ↦ Real.cos ((s / 4) * q'.2.2)) q‖ *
        ‖iteratedFDeriv ℝ (i - j) (fun q' ↦ Real.exp (-(sCothR s / 4) * radSq n q')) q‖ ≤
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Nat.factorial j : ℝ) *
          (Nat.factorial (i - j) : ℝ)) * (C_rad * (1 + ‖q‖)) ^ i * (1 + |s|) ^ i := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpr := mul_le_mul_of_nonneg_left (mul_le_mul (hcos_bd j hji)
        (hexp_bd (i - j) (Nat.sub_le i j)) (norm_nonneg _) (by positivity))
        (Nat.cast_nonneg (i.choose j))
      have hpow : ((1 + |s|) * (C_rad * (1 + ‖q‖))) ^ j *
          ((1 + |s|) * (C_rad * (1 + ‖q‖))) ^ (i - j) =
          (C_rad * (1 + ‖q‖)) ^ i * (1 + |s|) ^ i := by
        rw [← pow_add, Nat.add_sub_of_le hji, mul_pow, mul_comm]
      calc (i.choose j : ℝ) * _ * _ = (i.choose j : ℝ) * (_ * _) := mul_assoc _ _ _
        _ ≤ _ := hpr
        _ = (i.choose j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ) *
            (((1 + |s|) * (C_rad * (1 + ‖q‖))) ^ j *
              ((1 + |s|) * (C_rad * (1 + ‖q‖))) ^ (i - j)) := by ring
        _ = _ := by rw [hpow]; ring
    exact (mul_le_mul_of_nonneg_left
      ((norm_iteratedFDeriv_mul_le h1 h2 q (n := i) (by simp)).trans hsum)
      (pow_nonneg (sinhRatioR_pos s).le n)).trans_eq (by ring)
  have hcont_it : ∀ q ∈ U, ∀ i : ℕ,
      Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ i (fun q' ↦ F q' s) q) := fun q hq i ↦ by
    refine ((continuous_sinhRatioR.pow n).smul <|
      (contDiffOn_iteratedFDeriv_param hU hH_smooth i).continuousOn.comp_continuous
        (continuous_const.prodMk ((continuous_id.div_const 4).prodMk
          (continuous_sCothR.div_const 4))) fun _ ↦ ⟨hq, mem_univ _⟩).congr fun s ↦ ?_
    change sinhRatioR s ^ n • iteratedFDeriv ℝ i (fun x ↦ H (x, (s / 4, sCothR s / 4))) q =
      iteratedFDeriv ℝ i (fun q' ↦ F q' s) q
    rw [show (fun q' ↦ F q' s) = sinhRatioR s ^ n •
        fun q' ↦ H (q', (s / 4, sCothR s / 4)) by
      ext q'; simp [F, H, Pi.smul_apply, smul_eq_mul]; ring]
    exact (iteratedFDeriv_const_smul_apply (i := i) (a := sinhRatioR s ^ n)
      (((hH_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ hq' ↦ ⟨hq', mem_univ _⟩).contDiffAt (hU.mem_nhds hq)).of_le (by simp))).symm
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := (m : ℕ∞ω)) (μ := volume)
    (F := F) (p := fun q s ↦ ftaylorSeriesWithin ℝ (fun q' ↦ F q' s) U q)
    (bound := fun i s ↦ (∑ j ∈ Finset.range (i + 1),
      (i.choose j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
      (C_rad * (2 + ‖p₀‖)) ^ i * (1 + |s|) ^ i * sinhRatioR s ^ n) hU
    (fun q hq i _ ↦ (hcont_it q hq i).aestronglyMeasurable.congr
      (Eventually.of_forall fun s ↦ (iteratedFDerivWithin_of_isOpen i hU hq).symm))
    (Eventually.of_forall fun s q hq i hi ↦ by
      have him : i ≤ m := by exact_mod_cast hi
      change ‖iteratedFDerivWithin ℝ i (fun q' ↦ F q' s) U q‖ ≤ _
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      have hq_norm : 1 + ‖q‖ ≤ 2 + ‖p₀‖ := by
        linarith [norm_sub_norm_le q p₀, dist_eq_norm q p₀, mem_ball.mp hq]
      have hC0 : 0 ≤ C_rad := by linarith
      exact (hF_bd i him q s).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hq_norm hC0) i)
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (by positivity)) (pow_nonneg (sinhRatioR_pos s).le n)))
    (fun i _ ↦ integrable_poly_mul_sinhRatioR_pow hn _ i)
    (Eventually.of_forall fun s ↦
      ((((Real.contDiff_cos.comp (contDiff_const.mul tauL.contDiff)).mul
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_radSq n)))).mul
        contDiff_const).contDiffOn.of_le (by simp)).ftaylorSeriesWithin hU.uniqueDiffOn)
  have hfun_eq : pre • (fun q : ProdSpace n ↦ ∫ s : ℝ, F q s) =
      heisenbergHeatKernel n 1 ∘ equivProd.symm := by
    ext q; simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      heisenbergHeatKernel_eq_cos_integral hn zero_lt_one, equivProd_symm_apply, mul_one, F,
      radSq, pre]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring_nf)
  have heq_it := HasFTaylorSeriesUpToOn.eq_iteratedFDerivWithin_of_uniqueDiffOn htaylor
    (m := m) le_rfl hU.uniqueDiffOn (mem_ball_self zero_lt_one)
  rw [iteratedFDerivWithin_of_isOpen m hU (mem_ball_self zero_lt_one)] at heq_it
  have hit_eq : iteratedFDeriv ℝ m (heisenbergHeatKernel n 1 ∘ equivProd.symm) p₀ =
      pre • ∫ s : ℝ, iteratedFDeriv ℝ m (fun q' ↦ F q' s) p₀ := by
    rw [← hfun_eq, iteratedFDeriv_const_smul_apply
      (htaylor.contDiffOn.contDiffAt (hU.mem_nhds (mem_ball_self zero_lt_one))), ← heq_it]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun s ↦
      iteratedFDerivWithin_of_isOpen m hU (mem_ball_self zero_lt_one))
  rw [hit_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < pre)]
  have hint_norm : Integrable (fun s : ℝ ↦ ‖iteratedFDeriv ℝ m (fun q' ↦ F q' s) p₀‖) :=
    (integrable_poly_mul_sinhRatioR_pow hn (coeff * (C_rad * (1 + ‖p₀‖)) ^ m) m).mono'
      (hcont_it p₀ (mem_ball_self zero_lt_one) m).norm.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hF_bd m le_rfl p₀ s)
  have hint_le : ‖∫ s : ℝ, iteratedFDeriv ℝ m (fun q' ↦ F q' s) p₀‖ ≤ I_s * (1 + ‖p₀‖) ^ m :=
    (norm_integral_le_integral_norm _).trans <| (integral_mono hint_norm
      ((integrable_poly_mul_sinhRatioR_pow hn (coeff * C_rad ^ m) m).mul_const _)
      fun s ↦ (hF_bd m le_rfl p₀ s).trans_eq (by
        dsimp only [coeff]; rw [mul_pow]; ring)).trans_eq (integral_mul_const _ _)
  calc pre * ‖∫ s : ℝ, iteratedFDeriv ℝ m (fun q' ↦ F q' s) p₀‖
      ≤ pre * (I_s * (1 + ‖p₀‖) ^ m) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ pre * (I_s + 1) * (1 + ‖p₀‖) ^ m := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

private theorem rapid_decay_of_poly_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ k : ℕ, ∃ C > 0, ∀ p : E, (1 + ‖p‖) ^ k * |f p| ≤ C)
    (hpoly : ∀ m : ℕ, ∃ B > 0, ∀ p : E, ‖iteratedFDeriv ℝ m f p‖ ≤ B * (1 + ‖p‖) ^ m) :
    ∀ m k : ℕ, ∃ C > 0, ∀ p : E, (1 + ‖p‖) ^ k * ‖iteratedFDeriv ℝ m f p‖ ≤ C
  | 0, k => by
    obtain ⟨C, hC, h⟩ := h0 k
    exact ⟨C, hC, fun p ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h p⟩
  | m + 1, k => by
    obtain ⟨B₂, hB₂, hbd₂⟩ := hpoly (m + 2)
    obtain ⟨C₁, hC₁, hih⟩ := rapid_decay_of_poly_iteratedFDeriv hf h0 hpoly m (2 * k + m + 2)
    let M₂ : ℝ := B₂ * 2 ^ (m + 2); let C : ℝ := 2 ^ (2 * k + m + 2 + 1) * C₁ + M₂ + 1
    refine ⟨C, by positivity, fun p ↦ ?_⟩
    let h : ℝ := (1 + ‖p‖) ^ (-(k + m + 2 : ℤ))
    have hh_pos : 0 < h := by positivity
    have hh_le1 : h ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith [norm_nonneg p]) (by omega)
    let g := iteratedFDeriv ℝ m f
    have hg_smooth : ContDiff ℝ ∞ g := hf.iteratedFDeriv_right (by simp)
    have hfd_le : ‖iteratedFDeriv ℝ (m + 1) f p‖ ≤ C / (1 + ‖p‖) ^ k := by
      rw [← norm_fderiv_iteratedFDeriv]
      refine (fderiv ℝ g p).opNorm_le_bound (by positivity) fun u ↦ ?_
      rcases eq_or_ne u 0 with rfl | hu0; · simp
      let v : E := ‖u‖⁻¹ • u
      have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      have hu_eq : fderiv ℝ g p u = ‖u‖ • fderiv ℝ g p v := by
        rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu0), one_smul]
      rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u), mul_comm (‖u‖)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
      have hmv2 : ∀ q ∈ closedBall p h, ‖fderiv ℝ (fderiv ℝ g) q‖ ≤ M₂ * (1 + ‖p‖) ^ (m + 2) :=
        fun q hq ↦ by
          have hqp : 1 + ‖q‖ ≤ 2 * (1 + ‖p‖) := by
            have := mem_closedBall.mp hq; rw [dist_eq_norm] at this
            linarith [norm_sub_norm_le q p, norm_nonneg p]
          have hf2 : ‖fderiv ℝ (fderiv ℝ g) q‖ = ‖iteratedFDeriv ℝ (m + 2) f q‖ := by
            dsimp only [g]
            rw [fderiv_iteratedFDeriv, ← norm_iteratedFDeriv_one (𝕜 := ℝ),
              LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_one,
              norm_fderiv_iteratedFDeriv]
          rw [hf2]
          exact (hbd₂ q).trans ((mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hqp _) hB₂.le).trans_eq
            (by dsimp [M₂]; rw [mul_pow]; ring))
      have hlip : ∀ q ∈ closedBall p h, ‖fderiv ℝ g q - fderiv ℝ g p‖ ≤
          M₂ * (1 + ‖p‖) ^ (m + 2) * h := fun q hq ↦ by
        have hdiff_g' : Differentiable ℝ (fderiv ℝ g) :=
          ((hg_smooth.fderiv_right (m := 2) (by simp)).of_le le_rfl).differentiable two_ne_zero
        exact ((convex_closedBall p h).norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff_g' x)
          hmv2 (mem_closedBall_self hh_pos.le) hq).trans (mul_le_mul_of_nonneg_left
          (by simpa [mem_closedBall, dist_eq_norm] using hq) (by positivity))
      have hmem_ph : p + h • v ∈ closedBall p h := by
        simp [mem_closedBall, dist_eq_norm, norm_smul, hv_norm, abs_of_pos hh_pos]
      have hrem := (convex_closedBall p h).norm_image_sub_le_of_norm_fderiv_le'
        (fun x _ ↦ (hg_smooth.of_le (m := 2) (by simp)).differentiable two_ne_zero x) hlip
        (mem_closedBall_self hh_pos.le) hmem_ph
      have hstep_norm : h * ‖fderiv ℝ g p v‖ ≤
          ‖g (p + h • v)‖ + ‖g p‖ + M₂ * (1 + ‖p‖) ^ (m + 2) * h ^ 2 := by
        have hhv : ‖(p + h • v) - p‖ = h := by simp [norm_smul, hv_norm, abs_of_pos hh_pos]
        have hsm : fderiv ℝ g p ((p + h • v) - p) = h • fderiv ℝ g p v := by
          simp [add_sub_cancel_left]
        rw [hhv, hsm] at hrem
        have hsub := norm_sub_le (g (p + h • v) - g p) (g (p + h • v) - g p - h • fderiv ℝ g p v)
        rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos] at hsub
        nlinarith [norm_sub_le (g (p + h • v)) (g p)]
      have hgp_le : ‖g p‖ ≤ C₁ / (1 + ‖p‖) ^ (2 * k + m + 2) :=
        (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hih p)
      have hgph_le : ‖g (p + h • v)‖ ≤
          2 ^ (2 * k + m + 2) * C₁ / (1 + ‖p‖) ^ (2 * k + m + 2) := by
        have h1p : 1 + ‖p‖ ≤ 2 * (1 + ‖p + h • v‖) := by
          have := norm_sub_le (p + h • v) (h • v)
          simp only [add_sub_cancel_right, norm_smul, hv_norm, Real.norm_eq_abs,
            abs_of_pos hh_pos, mul_one] at this
          linarith [hh_le1, norm_nonneg (p + h • v)]
        have hpow := pow_le_pow_left₀ (by positivity) h1p (2 * k + m + 2)
        rw [mul_pow] at hpow; rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans <|
          (mul_le_mul_of_nonneg_left (hih (p + h • v)) (by positivity)).trans_eq' (by ring)
      have hdiv := (div_le_div_iff_of_pos_right hh_pos).mpr hstep_norm
      rw [mul_div_cancel_left₀ _ hh_pos.ne'] at hdiv
      have hterm1 : (‖g (p + h • v)‖ + ‖g p‖) / h ≤
          2 ^ (2 * k + m + 2 + 1) * C₁ / (1 + ‖p‖) ^ k := by
        have hsum_num : ‖g (p + h • v)‖ + ‖g p‖ ≤
            2 ^ (2 * k + m + 2 + 1) * C₁ / (1 + ‖p‖) ^ (2 * k + m + 2) := by
          have h1 : (1 : ℝ) ≤ 2 ^ (2 * k + m + 2) := one_le_pow₀ (by norm_num)
          have hc_le : 2 ^ (2 * k + m + 2) * C₁ + C₁ ≤ 2 ^ (2 * k + m + 2 + 1) * C₁ := by
            rw [pow_succ (2 : ℝ) (2 * k + m + 2)]; nlinarith [hC₁.le]
          exact ((add_le_add hgph_le hgp_le).trans_eq (add_div _ _ _).symm).trans
            (div_le_div_of_nonneg_right hc_le (by positivity))
        have hh_inv : h⁻¹ = (1 + ‖p‖) ^ (k + m + 2) := by
          dsimp [h]; rw [zpow_neg, inv_inv,
            show (k + m + 2 : ℤ) = ((k + m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        rw [div_eq_mul_inv, hh_inv]
        exact (mul_le_mul_of_nonneg_right hsum_num (by positivity)).trans_eq <| by
          have hp0 : (1 + ‖p‖) ^ (k + m + 2) ≠ 0 := by positivity
          rw [show (2 * k + m + 2 : ℕ) = k + (k + m + 2) by omega, pow_add]; field_simp; ring
      have hterm2 : M₂ * (1 + ‖p‖) ^ (m + 2) * h ^ 2 / h = M₂ / (1 + ‖p‖) ^ k := by
        have hp_eq : h = ((1 + ‖p‖) ^ k * (1 + ‖p‖) ^ (m + 2))⁻¹ := by
          dsimp [h]; rw [zpow_neg, show (k + m + 2 : ℤ) = ((k + m + 2 : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast, show (k + m + 2 : ℕ) = k + (m + 2) by omega, pow_add]
        have hp1 : (1 + ‖p‖) ^ k ≠ 0 := by positivity
        have hp2 : (1 + ‖p‖) ^ (m + 2) ≠ 0 := by positivity
        rw [show M₂ * (1 + ‖p‖) ^ (m + 2) * h ^ 2 = (M₂ * (1 + ‖p‖) ^ (m + 2) * h) * h by ring,
          mul_div_cancel_right₀ _ hh_pos.ne', hp_eq]; field_simp
      rw [add_div, hterm2] at hdiv
      exact hdiv.trans ((add_le_add hterm1 le_rfl).trans <| by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hfd_le

private theorem norm_prod_le_one_add_koranyiNorm_sq {n : ℕ} (p : ProdSpace n) :
    ‖p‖ ≤ 1 + koranyiNorm (equivProd.symm p) ^ 2 := by
  let η := equivProd.symm p
  have hp : p = (η.x, η.y, η.τ) := rfl; rw [hp, Prod.norm_def, Prod.norm_def]
  have hx : ‖η.x‖ ≤ 1 + koranyiNorm η ^ 2 := by
    have := norm_x_le_koranyiNorm η; nlinarith [sq_nonneg (koranyiNorm η - 1 / 2)]
  have hy : ‖η.y‖ ≤ 1 + koranyiNorm η ^ 2 := by
    have := norm_y_le_koranyiNorm η; nlinarith [sq_nonneg (koranyiNorm η - 1 / 2)]
  have hτ : ‖η.τ‖ ≤ 1 + koranyiNorm η ^ 2 := by
    rw [Real.norm_eq_abs]; linarith [abs_τ_le_koranyiNorm_sq η]
  exact max_le hx (max_le hy hτ)

/-- The unit-time Gaveau–Hulanicki heat kernel $h_1 \circ \mathrm{equivProd}^{-1}$ on
$\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}$ ($n \ge 1$) as a bundled Schwartz function in
$\mathcal{S}(\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}, \mathbb{R})$. -/
noncomputable def heisenbergHeatSchwartz {n : ℕ} (hn : 1 ≤ n) :
    SchwartzMap (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ℝ where
  toFun := heisenbergHeatKernel n 1 ∘ equivProd.symm
  smooth' := contDiff_heisenbergHeatKernel_space hn zero_lt_one
  decay' k m := by
    have h0 : ∀ j : ℕ, ∃ C > 0, ∀ p : ProdSpace n,
        (1 + ‖p‖) ^ j * |heisenbergHeatKernel n 1 (equivProd.symm p)| ≤ C := fun j ↦ by
      obtain ⟨C₀, hC₀, hbd⟩ := abs_heisenbergHeatKernel_le hn
      obtain ⟨M, hM, hMk⟩ := exists_one_add_rpow_mul_exp_neg_le (a := 1 / 40) (by norm_num) (j : ℝ)
      refine ⟨C₀ * 2 ^ j * M, by positivity, fun p ↦ ?_⟩
      have h1 : |heisenbergHeatKernel n 1 (equivProd.symm p)| ≤
          C₀ * Real.exp (-koranyiNorm (equivProd.symm p) ^ 2 / 40) := by
        simpa using hbd zero_lt_one (equivProd.symm p)
      have hp2 : 1 + ‖p‖ ≤ 2 * (1 + koranyiNorm (equivProd.symm p) ^ 2) := by
        have := norm_prod_le_one_add_koranyiNorm_sq p
        nlinarith [sq_nonneg (koranyiNorm (equivProd.symm p))]
      calc (1 + ‖p‖) ^ j * |heisenbergHeatKernel n 1 (equivProd.symm p)|
          ≤ (2 * (1 + koranyiNorm (equivProd.symm p) ^ 2)) ^ j *
              (C₀ * Real.exp (-koranyiNorm (equivProd.symm p) ^ 2 / 40)) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hp2 j) h1 (abs_nonneg _) (by positivity)
        _ = C₀ * 2 ^ j * ((1 + koranyiNorm (equivProd.symm p) ^ 2) ^ (j : ℝ) *
              Real.exp (-(1 / 40) * koranyiNorm (equivProd.symm p) ^ 2)) := by
            rw [mul_pow, Real.rpow_natCast, show -koranyiNorm (equivProd.symm p) ^ 2 / 40 =
              -(1 / 40) * koranyiNorm (equivProd.symm p) ^ 2 by ring]; ring
        _ ≤ C₀ * 2 ^ j * M :=
            mul_le_mul_of_nonneg_left (hMk _ (sq_nonneg _)) (by positivity)
    obtain ⟨C, _, hC⟩ := rapid_decay_of_poly_iteratedFDeriv
      (contDiff_heisenbergHeatKernel_space hn zero_lt_one) h0
      (poly_bound_iteratedFDeriv_heisenbergHeatKernel_unit hn) m k
    exact ⟨C, fun p ↦ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg p) (by linarith) k) (norm_nonneg _)).trans (hC p)⟩

@[simp, grind =]
theorem heisenbergHeatSchwartz_apply {n : ℕ} (hn : 1 ≤ n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    heisenbergHeatSchwartz hn p = heisenbergHeatKernel n 1 (equivProd.symm p) := rfl

end SchwartzKernel

/-! ### 3. Strongly Continuous Contraction Semigroup on $C_0(\mathbf{H}_n)$ -/

section ZeroAtInftySemigroup

/-- Pointwise evaluation at $\eta \in \mathbf{H}_n$ as a continuous linear functional on
$C_0(\mathbf{H}_n, \mathbb{R})$. -/
noncomputable def zeroAtInftyEvalCLM (n : ℕ) (η : HeisenbergGroupN n) :
    C₀(HeisenbergGroupN n, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v η, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by simpa [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
      BoundedContinuousFunction.norm_coe_le_norm v.toBCF η

@[simp, grind =]
theorem zeroAtInftyEvalCLM_apply (n : ℕ) (η : HeisenbergGroupN n)
    (v : C₀(HeisenbergGroupN n, ℝ)) : zeroAtInftyEvalCLM n η v = v η := rfl

/-- Pointwise evaluation commutes with interval Bochner integrals in
$C_0(\mathbf{H}_n, \mathbb{R})$. -/
theorem zeroAtInfty_intervalIntegral_apply {n : ℕ} {a b : ℝ}
    {g : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hg : IntervalIntegrable g volume a b)
    (η : HeisenbergGroupN n) : (∫ s in a..b, g s) η = ∫ s in a..b, g s η :=
  ((zeroAtInftyEvalCLM n η).intervalIntegral_comp_comm hg).symm

/-- Pointwise evaluation commutes with Bochner set integrals over `Ioo a b` in
$C_0(\mathbf{H}_n, \mathbb{R})$. -/
theorem zeroAtInfty_setIntegral_Ioo_apply {n : ℕ} {a b : ℝ}
    {g : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hg : IntegrableOn g (Ioo a b) volume)
    (η : HeisenbergGroupN n) : (∫ s in Ioo a b, g s) η = ∫ s in Ioo a b, g s η :=
  ((zeroAtInftyEvalCLM n η).integral_comp_comm hg).symm

private theorem abs_zeroAtInfty_le_norm {n : ℕ} (v : C₀(HeisenbergGroupN n, ℝ))
    (η : HeisenbergGroupN n) : |v η| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    BoundedContinuousFunction.norm_coe_le_norm v.toBCF η

private theorem norm_zeroAtInfty_le {n : ℕ} {v : C₀(HeisenbergGroupN n, ℝ)} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ η, |v η| ≤ M) : ‖v‖ ≤ M := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hM).mpr fun η ↦ by simpa [Real.norm_eq_abs] using h η

private theorem integrable_zeroAtInfty_right_kernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n) :
    Integrable (fun ζ : HeisenbergGroupN n ↦ v (η * ζ⁻¹) * heisenbergHeatKernel n t ζ) := by
  refine ((integrable_heisenbergHeatKernel hn ht).const_mul ‖v‖).mono'
    (((map_continuous v).comp (continuous_const.mul continuous_inv)).mul
      (continuous_heisenbergHeatKernel hn ht)).aestronglyMeasurable
    (Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn t ζ)]
  exact mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm v _)
    (heisenbergHeatKernel_nonneg hn t ζ)

private theorem integrable_zeroAtInfty_left_kernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n) :
    Integrable (fun ζ : HeisenbergGroupN n ↦ v ζ * heisenbergHeatKernel n t (ζ⁻¹ * η)) := by
  have hk_int : Integrable (fun ζ : HeisenbergGroupN n ↦ heisenbergHeatKernel n t (ζ⁻¹ * η)) :=
    ((integrable_heisenbergHeatKernel hn ht).comp_mul_left η⁻¹).congr
      (Eventually.of_forall fun ζ ↦ by dsimp only; rw [← heisenbergHeatKernel_inv hn t (η⁻¹ * ζ),
        mul_inv_rev, inv_inv])
  refine (hk_int.const_mul ‖v‖).mono' ((map_continuous v).mul
    ((continuous_heisenbergHeatKernel hn ht).comp (continuous_inv.mul continuous_const))
      ).aestronglyMeasurable (Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn t _)]
  exact mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm v ζ)
    (heisenbergHeatKernel_nonneg hn t _)

private theorem abs_heisenbergHeatSemigroup_zeroAtInfty_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n) :
    |heisenbergHeatSemigroup n t v η| ≤ ‖v‖ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [heisenbergHeatSemigroup_of_nonpos ht]; exact abs_zeroAtInfty_le_norm v η
  · rw [heisenbergHeatSemigroup_eq_right ht]
    refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans <|
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_heisenbergHeatKernel hn ht).const_mul ‖v‖)
        (Eventually.of_forall fun ζ ↦ ?_)).trans_eq
      (by rw [integral_const_mul, integral_heisenbergHeatKernel hn ht, mul_one])
    change ‖v (η * ζ⁻¹) * heisenbergHeatKernel n t ζ‖ ≤ ‖v‖ * heisenbergHeatKernel n t ζ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn t ζ)]
    exact mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm v _)
      (heisenbergHeatKernel_nonneg hn t ζ)

/-- Spatial continuity of `heisenbergHeatSemigroup n t v` for
$v \in C_0(\mathbf{H}_n, \mathbb{R})$. -/
theorem continuous_heisenbergHeatSemigroup_zeroAtInfty {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (v : C₀(HeisenbergGroupN n, ℝ)) : Continuous (heisenbergHeatSemigroup n t v) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [funext fun η ↦ heisenbergHeatSemigroup_of_nonpos ht v η]; exact map_continuous v
  · rw [funext fun η ↦ heisenbergHeatSemigroup_eq_right ht v η]
    exact continuous_of_dominated (bound := fun ζ ↦ ‖v‖ * heisenbergHeatKernel n t ζ)
      (fun η ↦ (((map_continuous v).comp (continuous_const.mul continuous_inv)).mul
        (continuous_heisenbergHeatKernel hn ht)).aestronglyMeasurable)
      (fun η ↦ Eventually.of_forall fun ζ ↦ by
        change ‖v (η * ζ⁻¹) * heisenbergHeatKernel n t ζ‖ ≤ ‖v‖ * heisenbergHeatKernel n t ζ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn t ζ)]
        exact mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm v _)
          (heisenbergHeatKernel_nonneg hn t ζ))
      ((integrable_heisenbergHeatKernel hn ht).const_mul ‖v‖)
      (Eventually.of_forall fun ζ ↦
        ((map_continuous v).comp (continuous_id.mul continuous_const)).mul continuous_const)

private theorem tendsto_tail_h1 {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ > 0, ∫ w : HeisenbergGroupN n,
      Set.indicator {w | M₀ ≤ koranyiNorm w} (heisenbergHeatKernel n 1) w < ε := by
  let g : ℕ → HeisenbergGroupN n → ℝ := fun k w ↦
    Set.indicator {w | (k : ℝ) ≤ koranyiNorm w} (heisenbergHeatKernel n 1) w
  have hlim : Tendsto (fun k : ℕ ↦ ∫ w, g k w) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : HeisenbergGroupN n, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (F := g) (heisenbergHeatKernel n 1)
      (fun k ↦ (continuous_heisenbergHeatKernel hn zero_lt_one).aestronglyMeasurable.indicator
        (isClosed_le continuous_const continuous_koranyiNorm).measurableSet)
      (integrable_heisenbergHeatKernel hn zero_lt_one)
      (fun k ↦ Eventually.of_forall fun w ↦ by
        dsimp only [g]; rw [Real.norm_eq_abs, abs_of_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ heisenbergHeatKernel_nonneg hn 1 _) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ heisenbergHeatKernel_nonneg hn 1 _) w)
      (Eventually.of_forall fun w ↦ tendsto_atTop_of_eventually_const
        (i₀ := Nat.floor (koranyiNorm w) + 1) fun k hk ↦ by
          dsimp only [g]; rw [Set.indicator_of_notMem]; simp only [Set.mem_ofPred_eq, not_le]
          exact (Nat.lt_floor_add_one (koranyiNorm w)).trans_le (by exact_mod_cast hk))
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨(max k 1 : ℕ), by positivity, ?_⟩
  have h1 := hk (max k 1) (le_max_left k 1)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun w ↦
    Set.indicator_nonneg (fun _ _ ↦ heisenbergHeatKernel_nonneg hn 1 _) w)] at h1

private theorem integral_tail_h_le_h1 {n : ℕ} (hn : 1 ≤ n) {t M M₀ : ℝ} (ht : 0 < t)
    (hM : M₀ ≤ M / Real.sqrt t) :
    ∫ ζ : HeisenbergGroupN n,
      Set.indicator {ζ | M ≤ koranyiNorm ζ} (heisenbergHeatKernel n t) ζ ≤
    ∫ w : HeisenbergGroupN n,
      Set.indicator {w | M₀ ≤ koranyiNorm w} (heisenbergHeatKernel n 1) w := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hscale : (fun ζ : HeisenbergGroupN n ↦
      Set.indicator {ζ | M ≤ koranyiNorm ζ} (heisenbergHeatKernel n t) ζ) =
      fun ζ ↦ t ^ (-(n + 1 : ℤ)) * Set.indicator {w | M / Real.sqrt t ≤ koranyiNorm w}
        (heisenbergHeatKernel n 1) (dilation (Real.sqrt t)⁻¹ ζ) := by
    ext ζ
    have hk : M ≤ koranyiNorm ζ ↔ M / Real.sqrt t ≤ koranyiNorm (dilation (Real.sqrt t)⁻¹ ζ) := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hst), inv_mul_eq_div,
        div_le_div_iff_of_pos_right hst]
    by_cases h : M ≤ koranyiNorm ζ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hk.mp h), heisenbergHeatKernel_eq_unit n ht]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hk.mpr h), mul_zero]
  have hpow : t ^ (-(n + 1 : ℤ)) * (Real.sqrt t)⁻¹ ^ (-(2 * n + 2 : ℝ)) = 1 := by
    rw [Real.inv_rpow hst.le, Real.rpow_neg hst.le, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le, show ((1 / 2 : ℝ) * (2 * n + 2)) = ((n + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast,
      show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]
  rw [hscale, integral_const_mul, integral_comp_dilation_real (inv_pos.mpr hst), ← mul_assoc,
    hpow, one_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ heisenbergHeatKernel_nonneg hn 1 _) _)
    ((integrable_heisenbergHeatKernel hn zero_lt_one).indicator
      (isClosed_le continuous_const continuous_koranyiNorm).measurableSet)
    (Eventually.of_forall fun w ↦ ?_)
  by_cases h : M / Real.sqrt t ≤ koranyiNorm w
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hM.trans h)]
  · rw [Set.indicator_of_notMem h]
    exact Set.indicator_nonneg (fun _ _ ↦ heisenbergHeatKernel_nonneg hn 1 _) _

private theorem exists_koranyiNorm_bound_of_isCompact {n : ℕ} {K : Set (HeisenbergGroupN n)}
    (hK : IsCompact K) : ∃ R : ℝ, 0 ≤ R ∧ K ⊆ closedBall (1 : HeisenbergGroupN n) R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, empty_subset _⟩
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne continuous_koranyiNorm.continuousOn
    exact ⟨koranyiNorm x₀, koranyiNorm_nonneg x₀, fun x hx ↦ by
      simpa [mem_closedBall, dist_eq] using isMaxOn_iff.mp hx₀ x hx⟩

private theorem abs_integral_split_tail {n : ℕ} (hn : 1 ≤ n) {t δ : ℝ} (ht : 0 < t)
    (a b : ℝ) (ha : 0 ≤ a) {f : HeisenbergGroupN n → ℝ}
    (hnear : ∀ ζ, koranyiNorm ζ < δ → |f ζ| ≤ a) (hfar : ∀ ζ, δ ≤ koranyiNorm ζ → |f ζ| ≤ b) :
    |∫ ζ, f ζ * heisenbergHeatKernel n t ζ| ≤
      a + b * ∫ ζ, Set.indicator {ζ | δ ≤ koranyiNorm ζ} (heisenbergHeatKernel n t) ζ := by
  let S : Set (HeisenbergGroupN n) := {ζ | δ ≤ koranyiNorm ζ}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_koranyiNorm).measurableSet
  have hint_k := integrable_heisenbergHeatKernel hn ht
  let bd : HeisenbergGroupN n → ℝ := fun ζ ↦
    a * heisenbergHeatKernel n t ζ + b * S.indicator (heisenbergHeatKernel n t) ζ
  have hbd_int : Integrable bd := (hint_k.const_mul a).add ((hint_k.indicator hS_meas).const_mul b)
  refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans <|
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd_int
      (Eventually.of_forall fun ζ ↦ ?_)).trans_eq ?_
  · dsimp only [bd]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn t ζ)]
    by_cases hζ : ζ ∈ S
    · rw [Set.indicator_of_mem hζ]
      linarith [mul_le_mul_of_nonneg_right (hfar ζ hζ) (heisenbergHeatKernel_nonneg hn t ζ),
        mul_nonneg ha (heisenbergHeatKernel_nonneg hn t ζ)]
    · rw [Set.indicator_of_notMem hζ, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (hnear ζ (not_le.mp hζ)) (heisenbergHeatKernel_nonneg hn t ζ)
  · dsimp only [bd]
    rw [integral_add (hint_k.const_mul a) ((hint_k.indicator hS_meas).const_mul b),
      integral_const_mul, integral_const_mul, integral_heisenbergHeatKernel hn ht, mul_one]

/-- Uniform spatial vanishing at infinity of `heisenbergHeatSemigroup n t v` over all $t \le T$
for $v \in C_0(\mathbf{H}_n, \mathbb{R})$ ($n \ge 1$). -/
theorem vanish_heisenbergHeatSemigroup_zeroAtInfty {n : ℕ} (hn : 1 ≤ n) (T : ℝ)
    (v : C₀(HeisenbergGroupN n, ℝ)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ t ≤ T, ∀ η : HeisenbergGroupN n,
      R < koranyiNorm η → |heisenbergHeatSemigroup n t v η| < ε := by
  intro ε hε
  obtain ⟨K, hK_comp, hK⟩ := mem_cocompact.mp
    (Metric.tendsto_nhds.mp (zero_at_infty v) (ε / 2) (half_pos hε))
  obtain ⟨R₁, _, hKR₁⟩ := exists_koranyiNorm_bound_of_isCompact hK_comp
  have hv_far : ∀ ξ : HeisenbergGroupN n, R₁ < koranyiNorm ξ → |v ξ| < ε / 2 := fun ξ hξ ↦ by
    have hnot : ξ ∉ K := fun h ↦ by
      have : koranyiNorm ξ ≤ R₁ := by simpa [mem_closedBall, dist_eq] using hKR₁ h
      linarith
    simpa [Real.dist_eq] using hK hnot
  obtain ⟨M₀, hM₀, htail⟩ := tendsto_tail_h1 hn (ε := ε / (2 * (‖v‖ + 1))) (by positivity)
  let M_cut := M₀ * Real.sqrt (max T 0)
  refine ⟨R₁ + M_cut, fun t htT η hη ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · rw [heisenbergHeatSemigroup_of_nonpos ht]
    exact (hv_far η (by linarith [mul_nonneg hM₀.le (Real.sqrt_nonneg (max T 0))])).trans
      (half_lt_self hε)
  · rw [heisenbergHeatSemigroup_eq_right ht]
    have h1 := abs_integral_split_tail hn ht (δ := M_cut) (ε / 2) ‖v‖ (half_pos hε).le
      (fun ζ hζ ↦ (hv_far (η * ζ⁻¹) (by
        have hk := koranyiNorm_mul_le (η * ζ⁻¹) ζ
        simp only [inv_mul_cancel_right] at hk; linarith)).le)
      (fun ζ _ ↦ abs_zeroAtInfty_le_norm v (η * ζ⁻¹))
    have htail_le := integral_tail_h_le_h1 hn ht (M := M_cut) (M₀ := M₀) (by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htT.trans (le_max_left T 0))) hM₀.le)
    have h2 : ‖v‖ * ∫ ζ, Set.indicator {ζ | M_cut ≤ koranyiNorm ζ} (heisenbergHeatKernel n t) ζ <
        ε / 2 :=
      (mul_le_mul_of_nonneg_left (htail_le.trans_lt htail).le (norm_nonneg v)).trans_lt
        (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v])
    linarith

/-- The **Heisenberg heat semigroup** on $C_0(\mathbf{H}_n, \mathbb{R})$ ($n \ge 1$) as a bundled
continuous linear contraction $C_0(\mathbf{H}_n, \mathbb{R}) \toL[\mathbb{R}]
C_0(\mathbf{H}_n, \mathbb{R})$. -/
noncomputable def heisenbergHeatSemigroupZeroAtInfty (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    C₀(HeisenbergGroupN n, ℝ) →L[ℝ] C₀(HeisenbergGroupN n, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨⟨heisenbergHeatSemigroup n t v, continuous_heisenbergHeatSemigroup_zeroAtInfty hn t v⟩,
          Metric.tendsto_nhds.mpr fun ε hε ↦ by
            obtain ⟨R, hR⟩ := vanish_heisenbergHeatSemigroup_zeroAtInfty hn t v ε hε
            refine Filter.mem_of_superset
              (mem_cocompact.mpr ⟨closedBall 1 (max R 0), isCompact_closedBall_one _, Subset.rfl⟩)
              fun η hη ↦ ?_
            have hgt : max R 0 < koranyiNorm η := by
              simpa [mem_compl_iff, mem_closedBall, dist_eq, not_le] using hη
            simpa [Real.dist_eq] using hR t le_rfl η ((le_max_left R 0).trans_lt hgt)⟩
      map_add' := fun u v ↦ by
        ext η; rcases le_or_gt t 0 with ht | ht
        · simp [heisenbergHeatSemigroup_of_nonpos ht]
        · simp only [ZeroAtInftyContinuousMap.coe_mk, add_apply,
            heisenbergHeatSemigroup_eq_right ht]
          simp_rw [add_mul]
          exact integral_add (integrable_zeroAtInfty_right_kernel hn ht u η)
            (integrable_zeroAtInfty_right_kernel hn ht v η)
      map_smul' := fun c v ↦ by
        ext η; rcases le_or_gt t 0 with ht | ht
        · simp [heisenbergHeatSemigroup_of_nonpos ht]
        · simp only [ZeroAtInftyContinuousMap.coe_mk, RingHom.id_apply, smul_apply, smul_eq_mul,
            heisenbergHeatSemigroup_eq_right ht]
          simp_rw [mul_assoc]; exact integral_const_mul _ _ }
    1 fun v ↦ by
      rw [one_mul]
      exact norm_zeroAtInfty_le (norm_nonneg v) (abs_heisenbergHeatSemigroup_zeroAtInfty_le hn t v)

@[simp, grind =]
theorem heisenbergHeatSemigroupZeroAtInfty_apply (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroupZeroAtInfty n hn t v η = heisenbergHeatSemigroup n t v η := rfl

@[simp, grind =]
theorem heisenbergHeatSemigroupZeroAtInfty_of_nonpos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≤ 0)
    (v : C₀(HeisenbergGroupN n, ℝ)) :
    heisenbergHeatSemigroupZeroAtInfty n hn t v = v := by ext η; simp [ht]

/-- At $t = 0$, `heisenbergHeatSemigroupZeroAtInfty` acts as the identity on
$C_0(\mathbf{H}_n, \mathbb{R})$. -/
@[grind =]
theorem heisenbergHeatSemigroupZeroAtInfty_zero {n : ℕ} (hn : 1 ≤ n)
    (v : C₀(HeisenbergGroupN n, ℝ)) : heisenbergHeatSemigroupZeroAtInfty n hn 0 v = v :=
  heisenbergHeatSemigroupZeroAtInfty_of_nonpos hn le_rfl v

/-- $L^\infty$-contractivity of `heisenbergHeatSemigroupZeroAtInfty` on
$C_0(\mathbf{H}_n, \mathbb{R})$. -/
theorem norm_heisenbergHeatSemigroupZeroAtInfty_le (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (v : C₀(HeisenbergGroupN n, ℝ)) : ‖heisenbergHeatSemigroupZeroAtInfty n hn t v‖ ≤ ‖v‖ :=
  norm_zeroAtInfty_le (norm_nonneg v) (abs_heisenbergHeatSemigroup_zeroAtInfty_le hn t v)

/-- The operator norm of `heisenbergHeatSemigroupZeroAtInfty n hn t` is at most $1$. -/
theorem opNorm_heisenbergHeatSemigroupZeroAtInfty_le (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖heisenbergHeatSemigroupZeroAtInfty n hn t‖ ≤ 1 :=
  (heisenbergHeatSemigroupZeroAtInfty n hn t).opNorm_le_bound zero_le_one fun v ↦ by
    simpa [one_mul] using norm_heisenbergHeatSemigroupZeroAtInfty_le n hn t v

/-- Order monotonicity of `heisenbergHeatSemigroupZeroAtInfty`. -/
theorem heisenbergHeatSemigroupZeroAtInfty_mono {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {u v : C₀(HeisenbergGroupN n, ℝ)} (h : ∀ η, u η ≤ v η) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroupZeroAtInfty n hn t u η ≤
      heisenbergHeatSemigroupZeroAtInfty n hn t v η := by
  simp only [heisenbergHeatSemigroupZeroAtInfty_apply]
  rcases le_or_gt t 0 with ht | ht
  · simpa [ht] using h η
  · rw [heisenbergHeatSemigroup_eq_right ht, heisenbergHeatSemigroup_eq_right ht]
    exact integral_mono (integrable_zeroAtInfty_right_kernel hn ht u η)
      (integrable_zeroAtInfty_right_kernel hn ht v η) fun ζ ↦
      mul_le_mul_of_nonneg_right (h _) (heisenbergHeatKernel_nonneg hn t ζ)

/-- Nonnegativity preservation of `heisenbergHeatSemigroupZeroAtInfty`. -/
theorem heisenbergHeatSemigroupZeroAtInfty_nonneg {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {v : C₀(HeisenbergGroupN n, ℝ)} (hv : ∀ η, 0 ≤ v η) (η : HeisenbergGroupN n) :
    0 ≤ heisenbergHeatSemigroupZeroAtInfty n hn t v η := by
  simpa using heisenbergHeatSemigroupZeroAtInfty_mono hn t (u := 0) hv η

/-- Strict positivity of `heisenbergHeatSemigroupZeroAtInfty` at positive times on nonnegative
nontrivial initial data in $C_0(\mathbf{H}_n, \mathbb{R})$. -/
theorem heisenbergHeatSemigroupZeroAtInfty_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    {v : C₀(HeisenbergGroupN n, ℝ)} (hv_nn : ∀ η, 0 ≤ v η) (hv_ne : ∃ η, v η ≠ 0)
    (η : HeisenbergGroupN n) : 0 < heisenbergHeatSemigroupZeroAtInfty n hn t v η := by
  obtain ⟨ζ₀, hζ₀⟩ := hv_ne
  rw [heisenbergHeatSemigroupZeroAtInfty_apply, heisenbergHeatSemigroup_of_pos ht]
  have : Measure.IsOpenPosMeasure (volume : Measure (HeisenbergGroupN n)) := by
    rw [← haarMeasure_eq_volume]; infer_instance
  exact integral_pos_of_integrable_nonneg_ne_zero
    ((map_continuous v).mul ((continuous_heisenbergHeatKernel hn ht).comp
      (continuous_inv.mul continuous_const)))
    (integrable_zeroAtInfty_left_kernel hn ht v η)
    (fun ζ ↦ mul_nonneg (hv_nn ζ) (heisenbergHeatKernel_nonneg hn t _))
    (x := ζ₀) (mul_ne_zero hζ₀ (heisenbergHeatKernel_pos hn ht (ζ₀⁻¹ * η)).ne')

open scoped Pointwise in
/-- Algebraic semigroup law $e^{s \Delta_{\mathrm{H}}}(e^{t \Delta_{\mathrm{H}}} v) =
e^{(s + t)\Delta_{\mathrm{H}}} v$ on $C_0(\mathbf{H}_n, \mathbb{R})$ for $s, t \ge 0$. -/
theorem heisenbergHeatSemigroupZeroAtInfty_add {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (v : C₀(HeisenbergGroupN n, ℝ)) :
    heisenbergHeatSemigroupZeroAtInfty n hn s (heisenbergHeatSemigroupZeroAtInfty n hn t v) =
      heisenbergHeatSemigroupZeroAtInfty n hn (s + t) v := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp [zero_add]
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [add_zero]
  ext η; simp only [heisenbergHeatSemigroupZeroAtInfty_apply,
    heisenbergHeatSemigroup_of_pos hs_pos, heisenbergHeatSemigroup_of_pos ht_pos,
    heisenbergHeatSemigroup_of_pos (add_pos hs_pos ht_pos)]
  have : SigmaFinite (volume : Measure (HeisenbergGroupN n)) := by
    rw [← haarMeasure_eq_volume]; infer_instance
  let μH : Measure (HeisenbergGroupN n) := volume
  let Φ : HeisenbergGroupN n × HeisenbergGroupN n → HeisenbergGroupN n × HeisenbergGroupN n :=
    fun p ↦ (p.1⁻¹ * η, p.2⁻¹ * p.1)
  have hΦ_meas : Measurable Φ :=
    ((continuous_fst.inv.mul continuous_const).prodMk
      (continuous_snd.inv.mul continuous_fst)).measurable
  have hmp_Φ : MeasurePreserving Φ (μH.prod μH) (μH.prod μH) := by
    refine ⟨hΦ_meas, (Measure.prod_eq (μ := μH) (ν := μH)
      (μν := Measure.map Φ (μH.prod μH)) fun A B hA hB ↦ ?_).symm⟩
    rw [Measure.map_apply hΦ_meas (hA.prod hB), Measure.prod_apply (hΦ_meas (hA.prod hB))]
    have hsec : ∀ ξ : HeisenbergGroupN n, μH (Prod.mk ξ ⁻¹' (Φ ⁻¹' (A ×ˢ B))) =
        ((fun ξ ↦ ξ⁻¹ * η) ⁻¹' A).indicator (fun _ ↦ μH B) ξ := fun ξ ↦ by
      by_cases hξ : ξ⁻¹ * η ∈ A
      · have hmem : ξ ∈ (fun ξ ↦ ξ⁻¹ * η) ⁻¹' A := hξ; rw [Set.indicator_of_mem hmem]
        have hset : Prod.mk ξ ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ((fun w ↦ w * ξ) ⁻¹' B)⁻¹ := by
          ext ζ; simp [Φ, hξ]
        rw [hset, ← Measure.inv_apply μH, Measure.inv_eq_self μH, measure_preimage_mul_right μH ξ B]
      · have hnot : ξ ∉ (fun ξ ↦ ξ⁻¹ * η) ⁻¹' A := hξ; rw [Set.indicator_of_notMem hnot,
          show Prod.mk ξ ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ∅ by ext ζ; simp [Φ, hξ], measure_empty]
    have hA_meas : MeasurableSet ((fun ξ ↦ ξ⁻¹ * η) ⁻¹' A) :=
      (continuous_inv.mul continuous_const).measurable hA
    have hA_vol : μH ((fun ξ ↦ ξ⁻¹ * η) ⁻¹' A) = μH A := by
      have : (fun ξ ↦ ξ⁻¹ * η) ⁻¹' A = ((fun w ↦ w * η) ⁻¹' A)⁻¹ := by ext ξ; simp
      rw [this, ← Measure.inv_apply μH, Measure.inv_eq_self μH, measure_preimage_mul_right μH η A]
    simp_rw [hsec]; rw [lintegral_indicator hA_meas, setLIntegral_const, hA_vol, mul_comm]
  have hjoint : Integrable (Function.uncurry fun ξ ζ : HeisenbergGroupN n ↦
      v ζ * heisenbergHeatKernel n t (ζ⁻¹ * ξ) * heisenbergHeatKernel n s (ξ⁻¹ * η))
      (μH.prod μH) := by
    refine ((hmp_Φ.integrable_comp_of_integrable ((integrable_heisenbergHeatKernel hn
      hs_pos).mul_prod (integrable_heisenbergHeatKernel hn ht_pos))).const_mul ‖v‖).mono'
      ((((map_continuous v).comp continuous_snd).mul ((continuous_heisenbergHeatKernel hn
        ht_pos).comp (continuous_snd.inv.mul continuous_fst))).mul
        ((continuous_heisenbergHeatKernel hn hs_pos).comp
          (continuous_fst.inv.mul continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn t _),
      abs_of_nonneg (heisenbergHeatKernel_nonneg hn s _)]
    have hcomp : ((fun z : HeisenbergGroupN n × HeisenbergGroupN n ↦
        heisenbergHeatKernel n s z.1 * heisenbergHeatKernel n t z.2) ∘ Φ) p =
        heisenbergHeatKernel n s (p.1⁻¹ * η) * heisenbergHeatKernel n t (p.2⁻¹ * p.1) := rfl
    rw [hcomp]; linarith [mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm v p.2)
      (mul_nonneg (heisenbergHeatKernel_nonneg hn t (p.2⁻¹ * p.1))
        (heisenbergHeatKernel_nonneg hn s (p.1⁻¹ * η)))]
  simp_rw [← integral_mul_const]
  change ∫ ξ : HeisenbergGroupN n,
      (∫ ζ : HeisenbergGroupN n,
        v ζ * heisenbergHeatKernel n t (ζ⁻¹ * ξ) * heisenbergHeatKernel n s (ξ⁻¹ * η) ∂μH) ∂μH = _
  rw [integral_integral_swap hjoint]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  simp_rw [mul_assoc]; rw [integral_const_mul]; congr 1
  have hsh := integral_mul_left_eq_self (μ := μH)
    (fun ξ ↦ heisenbergHeatKernel n t (ζ⁻¹ * ξ) * heisenbergHeatKernel n s (ξ⁻¹ * η)) ζ
  simp only [inv_mul_cancel_left, mul_inv_rev] at hsh
  rw [← hsh, show (fun ξ ↦ heisenbergHeatKernel n t ξ * heisenbergHeatKernel n s (ξ⁻¹ * ζ⁻¹ * η)) =
      fun ξ ↦ heisenbergHeatKernel n t ξ * heisenbergHeatKernel n s (ξ⁻¹ * (ζ⁻¹ * η)) by
      ext ξ; rw [mul_assoc],
    heisenbergHeatKernel_conv hn ht_pos hs_pos (ζ⁻¹ * η), add_comm]

private theorem continuousAt_heisenbergHeatSemigroupZeroAtInfty_zero {n : ℕ} (hn : 1 ≤ n)
    (v : C₀(HeisenbergGroupN n, ℝ)) :
    ContinuousAt (fun t : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn t v) 0 := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hv_uc⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous v) (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀, htail⟩ := tendsto_tail_h1 hn (ε := ε / (4 * (‖v‖ + 1))) (by positivity)
  refine ⟨(δ / M₀) ^ 2, by positivity, fun t ht_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_dist; rw [heisenbergHeatSemigroupZeroAtInfty_zero, dist_eq_norm]
  rcases le_or_gt t 0 with ht | ht
  · rw [heisenbergHeatSemigroupZeroAtInfty_of_nonpos hn ht, sub_self, norm_zero]; exact hε
  · refine lt_of_le_of_lt (b := ε / 2 + 2 * ‖v‖ * (ε / (4 * (‖v‖ + 1)))) ?_ ?_
    · refine norm_zeroAtInfty_le (by positivity) fun η ↦ ?_
      rw [sub_apply, heisenbergHeatSemigroupZeroAtInfty_apply, heisenbergHeatSemigroup_eq_right ht]
      have hsub_eq : (∫ ζ, v (η * ζ⁻¹) * heisenbergHeatKernel n t ζ) - v η =
          ∫ ζ, (v (η * ζ⁻¹) - v η) * heisenbergHeatKernel n t ζ := by
        simp_rw [sub_mul]
        rw [integral_sub (integrable_zeroAtInfty_right_kernel hn ht v η)
            ((integrable_heisenbergHeatKernel hn ht).const_mul _),
          integral_const_mul, integral_heisenbergHeatKernel hn ht, mul_one]
      rw [hsub_eq]
      have h1 := abs_integral_split_tail hn ht (δ := δ) (ε / 2) (2 * ‖v‖) (half_pos hε).le
        (fun ζ hζ ↦ by
          have hd_ζ : dist (η * ζ⁻¹) η < δ := by
            rw [dist_eq, inv_mul_cancel_left, koranyiNorm_inv]; exact hζ
          simpa [Real.dist_eq] using (hv_uc hd_ζ).le)
        (fun ζ _ ↦ (abs_sub _ _).trans
          (by linarith [abs_zeroAtInfty_le_norm v (η * ζ⁻¹), abs_zeroAtInfty_le_norm v η]))
      have ht_lt : t < (δ / M₀) ^ 2 := by rwa [abs_of_pos ht] at ht_dist
      have htail_le := integral_tail_h_le_h1 hn ht (M := δ) (M₀ := M₀) (by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr ht)]
        have := mul_lt_mul_of_pos_left ((Real.sqrt_lt' (by positivity)).mpr ht_lt) hM₀
        have h2 : M₀ * (δ / M₀) = δ := mul_div_cancel₀ _ hM₀.ne'; linarith)
      have hmul := mul_le_mul_of_nonneg_left (htail_le.trans htail.le)
        (show 0 ≤ 2 * ‖v‖ by positivity)
      linarith
    · have : 2 * ‖v‖ * (ε / (4 * (‖v‖ + 1))) < ε / 2 := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
      linarith

/-- Strong continuity of every orbit $t \mapsto e^{t \Delta_{\mathrm{H}}} v$ in
$C_0(\mathbf{H}_n, \mathbb{R})$. -/
theorem continuous_heisenbergHeatSemigroupZeroAtInfty (n : ℕ) (hn : 1 ≤ n)
    (v : C₀(HeisenbergGroupN n, ℝ)) :
    Continuous (fun t : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn t v) := by
  have hbound : ∀ t s : ℝ, ‖heisenbergHeatSemigroupZeroAtInfty n hn t v -
        heisenbergHeatSemigroupZeroAtInfty n hn s v‖ ≤
        ‖heisenbergHeatSemigroupZeroAtInfty n hn |max t 0 - max s 0| v - v‖ := by
    have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        ‖heisenbergHeatSemigroupZeroAtInfty n hn b v -
          heisenbergHeatSemigroupZeroAtInfty n hn a v‖ ≤
          ‖heisenbergHeatSemigroupZeroAtInfty n hn (b - a) v - v‖ := fun a b ha hab ↦ by
      have hadd := heisenbergHeatSemigroupZeroAtInfty_add hn ha (sub_nonneg.mpr hab) v
      rw [show a + (b - a) = b by ring] at hadd
      rw [← hadd, ← map_sub]; exact norm_heisenbergHeatSemigroupZeroAtInfty_le n hn a _
    have hclamp : ∀ r : ℝ, heisenbergHeatSemigroupZeroAtInfty n hn r v =
        heisenbergHeatSemigroupZeroAtInfty n hn (max r 0) v := fun r ↦ by
      rcases le_or_gt r 0 with h | h
      · rw [max_eq_right h, heisenbergHeatSemigroupZeroAtInfty_of_nonpos hn h,
          heisenbergHeatSemigroupZeroAtInfty_zero hn]
      · rw [max_eq_left h.le]
    intro t s; rw [hclamp t, hclamp s]
    rcases le_total (max s 0) (max t 0) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact haux _ _ (le_max_right s 0) hle
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact haux _ _ (le_max_right t 0) hle
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, h0⟩ := Metric.continuousAt_iff.mp
    (continuousAt_heisenbergHeatSemigroupZeroAtInfty_zero hn v) ε hε
  have hshift_cont : Continuous (fun t : ℝ ↦ |max t 0 - max t₀ 0|) :=
    ((continuous_id.max continuous_const).sub continuous_const).abs
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (hshift_cont.continuousAt (x := t₀)) δ hδ
  refine ⟨δ₁, hδ₁, fun t ht ↦ ?_⟩
  have hd : dist |max t 0 - max t₀ 0| 0 < δ := by
    have h1t := h1 ht; rwa [show |max t₀ 0 - max t₀ 0| = 0 by simp] at h1t
  have h2 := h0 hd
  rw [heisenbergHeatSemigroupZeroAtInfty_zero hn, dist_eq_norm] at h2
  rw [dist_eq_norm]; exact (hbound t t₀).trans_lt h2

/-- Joint continuity of $(t, v) \mapsto e^{t \Delta_{\mathrm{H}}} v$ on
$\mathbb{R} \times C_0(\mathbf{H}_n, \mathbb{R})$. -/
theorem continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun p : ℝ × C₀(HeisenbergGroupN n, ℝ) ↦
      heisenbergHeatSemigroupZeroAtInfty n hn p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, v₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, ht_cont⟩ := Metric.continuousAt_iff.mp
    ((continuous_heisenbergHeatSemigroupZeroAtInfty n hn v₀).continuousAt (x := t₀))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun ⟨t, v⟩ hd ↦ ?_⟩
  simp only [Prod.dist_eq, max_lt_iff] at hd
  rw [dist_eq_norm, show heisenbergHeatSemigroupZeroAtInfty n hn t v -
      heisenbergHeatSemigroupZeroAtInfty n hn t₀ v₀ =
      heisenbergHeatSemigroupZeroAtInfty n hn t (v - v₀) +
        (heisenbergHeatSemigroupZeroAtInfty n hn t v₀ -
          heisenbergHeatSemigroupZeroAtInfty n hn t₀ v₀) by rw [map_sub]; abel]
  calc ‖heisenbergHeatSemigroupZeroAtInfty n hn t (v - v₀) +
          (heisenbergHeatSemigroupZeroAtInfty n hn t v₀ -
            heisenbergHeatSemigroupZeroAtInfty n hn t₀ v₀)‖
      ≤ ‖heisenbergHeatSemigroupZeroAtInfty n hn t (v - v₀)‖ +
          ‖heisenbergHeatSemigroupZeroAtInfty n hn t v₀ -
            heisenbergHeatSemigroupZeroAtInfty n hn t₀ v₀‖ := norm_add_le _ _
    _ ≤ ‖v - v₀‖ + dist (heisenbergHeatSemigroupZeroAtInfty n hn t v₀)
          (heisenbergHeatSemigroupZeroAtInfty n hn t₀ v₀) :=
        add_le_add (norm_heisenbergHeatSemigroupZeroAtInfty_le n hn t (v - v₀))
          (dist_eq_norm _ _).symm.le
    _ < ε / 2 + ε / 2 := add_lt_add
        (by rw [← dist_eq_norm]; exact hd.2.trans_le (min_le_right _ _))
        (ht_cont (hd.1.trans_le (min_le_left _ _)))
    _ = ε := add_halves ε

end ZeroAtInftySemigroup

end HeisenbergGroupN
