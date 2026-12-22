module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SmoothRegularity

import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Pullback
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiUniqueness
import TauCeti.Analysis.Complex.Beltrami.Holder
import TauCeti.Analysis.Complex.Beltrami.Linear
import TauCeti.Analysis.Complex.LocalNormalForm
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Smooth Beltrami Homeomorphism and Uniform Inverse Bounds

For a smooth compactly supported Beltrami coefficient `μ : ℂ → ℂ` with `‖μ z‖ ≤ k < 1` and
`k * ‖B_p‖ < 1` (`p > 2`), the `C¹` principal solution `f = principalBeltramiMap` established in
`SmoothRegularity.lean` is a global orientation-preserving `C¹` diffeomorphism of `ℂ`, and its
inverse `f⁻¹` coincides with the principal Beltrami map of the pushforward coefficient
`ν(w) = -μ(f⁻¹ w) * ∂f(f⁻¹ w) / conj (∂f(f⁻¹ w))`.

Consequently, `f⁻¹` obeys uniform sup-norm, `(1 - 2/p)`-Hölder, and `L^p`-gradient bounds
depending only on `(p, k, R)` where `support μ ⊆ closedBall 0 R`.

## Strategy

1. **Local straightening and Stoilow factorization**: Near any `z₀ ∈ ℂ`, affine precomposition
   by `A = TauCeti.Beltrami.linearEquiv (μ z₀)` reduces to a `C¹` Beltrami coefficient `μ₁`
   vanishing at `w₀ = A z₀`. Multiplying `μ₁` by a scaled smooth cutoff supported in
   `closedBall w₀ (2 s)` yields a `C^{0, 1/2}` coefficient `ν_s` of arbitrarily small Hölder norm
   equal to `μ₁` on `closedBall w₀ s`. Applying
   `TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv` produces a local `C¹` diffeomorphism
   `ψ` solving `∂̄ψ = μ₁ ∂ψ` near `w₀`, so `f ∘ A⁻¹ ∘ ψ⁻¹` is holomorphic near `ψ w₀`.
2. **Local power normal form**: Non-constancy of `f` (from `f z - z = O(1)`) and the identity
   theorem show every holomorphic factor has finite positive order `m ≥ 1`. By
   `AnalyticAt.exists_openPartialHomeomorph_sub_eq_pow`, near every `z₀` there is a `C¹` chart
   `χ` with `f z - f z₀ = χ(z)^m`. Hence critical points are isolated (thus countable), and any
   point with `m ≥ 2` produces a ball of values with at least `2` preimages.
3. **Degree 1 and global diffeomorphism**: Proper homotopy `H(t, z) = z + t (f z - z)` to `id`
   gives topological degree `1`. Since `det Df ≥ 0` everywhere, every regular value has exactly
   one preimage (`degree_eq_ncard_sub_ncard`). Since critical values have Lebesgue measure `0`,
   this rules out `m ≥ 2` everywhere, so `det Df > 0` everywhere, `f` is a proper continuous
   bijection (hence a `C¹` diffeomorphism `e : ℂ ≃ₜ ℂ`), and `e.symm` satisfies the inverse
   Beltrami equation and equals its `principalBeltramiMap` by
   `eq_zero_of_compactBeltrami_vanishing`.
-/

namespace Complex

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

/-! ### Step 1: Small-support `C^{0, 1/2}` cutoff -/

/-- Multiplying a `C¹` map vanishing at `w₀` by a small-scale smooth cutoff yields an element of
`supportedHolderSubmodule (1 / 2) (closedBall w₀ 1)` of arbitrarily small Hölder norm that agrees
with `μ₁` on `closedBall w₀ s`. -/
private lemma exists_small_holder_cutoff {μ₁ : ℂ → ℂ} {w₀ : ℂ}
    (hμ₁_cd : ContDiff ℝ 1 μ₁) (hμ₁_zero : μ₁ w₀ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s > 0, s ≤ (1 / 2 : ℝ) ∧
      ∃ ν : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ,
        ν ∈ TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall w₀ 1) ∧
        ‖ν‖ < δ ∧
        ∀ w ∈ closedBall w₀ s, ν w = μ₁ w := by
  obtain ⟨C₀, hC₀, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := ℂ)
  -- Bound `‖fderiv ℝ μ₁‖` on `closedBall w₀ 1`.
  have hfd_cont : Continuous (fun w ↦ ‖fderiv ℝ μ₁ w‖) :=
    (hμ₁_cd.continuous_fderiv one_ne_zero).norm
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall w₀ 1).exists_bound_of_continuousOn hfd_cont.continuousOn
  set L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
  have hL_bd : ∀ w ∈ closedBall w₀ 1, ‖fderiv ℝ μ₁ w‖ ≤ L := fun w hw ↦ by
    have h1 : ‖‖fderiv ℝ μ₁ w‖‖ ≤ L₀ := hL₀ w hw
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left L₀ 1)
  have hμ₁_diff : Differentiable ℝ μ₁ := hμ₁_cd.differentiable one_ne_zero
  have hμ₁_lip : ∀ w ∈ closedBall w₀ 1, ‖μ₁ w‖ ≤ L * dist w w₀ := fun w hw ↦ by
    have hmv := (convex_closedBall w₀ 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hμ₁_diff x) hL_bd (mem_closedBall_self zero_le_one) hw
    simpa [hμ₁_zero, dist_eq_norm] using hmv
  set M₁ : ℝ := (2 * C₀ + 1) * L
  have hM₁_pos : 0 < M₁ := by positivity
  -- Choose `s > 0` small enough so `2 L s + 2 √(L M₁ s) < δ`.
  set s : ℝ := min (1 / 2) (min (δ / (4 * L + 1)) (δ ^ 2 / (16 * L * M₁ + 1)))
  have hs_pos : 0 < s := by
    refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity
  have hs_le : s ≤ (1 / 2 : ℝ) := min_le_left _ _
  have hs_1 : s ≤ δ / (4 * L + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hs_2 : s ≤ δ ^ 2 / (16 * L * M₁ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨χ, χ', hχ_cd, hχ_01, hχ_one, hχ_zero, hχ_deriv, hχ'_bd, -, -⟩ := hcut w₀ s hs_pos
  set νFun : ℂ → ℂ := fun w ↦ χ w • μ₁ w
  have hν_supp2 : ∀ w, 2 * s < dist w w₀ → νFun w = 0 := fun w hw ↦ by
    simp [νFun, hχ_zero w hw]
  have hν_supp1 : ∀ w, w ∉ closedBall w₀ 1 → νFun w = 0 := fun w hw ↦ by
    rw [mem_closedBall, not_le] at hw
    exact hν_supp2 w (by linarith)
  have hν_sup : ∀ w, ‖νFun w‖ ≤ 2 * L * s := fun w ↦ by
    by_cases hw : 2 * s < dist w w₀
    · rw [hν_supp2 w hw, norm_zero]; positivity
    · push Not at hw
      have hw1 : w ∈ closedBall w₀ 1 := by rw [mem_closedBall]; linarith
      calc ‖νFun w‖ = ‖χ w‖ * ‖μ₁ w‖ := norm_smul (χ w) (μ₁ w)
        _ = χ w * ‖μ₁ w‖ := by rw [Real.norm_of_nonneg (hχ_01 w).1]
        _ ≤ 1 * (L * dist w w₀) :=
            mul_le_mul (hχ_01 w).2 (hμ₁_lip w hw1) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (L * (2 * s)) := by gcongr
        _ = 2 * L * s := by ring
  have hν_diff : Differentiable ℝ νFun := fun w ↦
    ((hχ_deriv w).differentiableAt).smul (hμ₁_diff w)
  have hν_fd : ∀ w, ‖fderiv ℝ νFun w‖ ≤ M₁ := fun w ↦ by
    by_cases hw : 2 * s < dist w w₀
    · have hU : {x : ℂ | 2 * s < dist x w₀} ∈ 𝓝 w :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hw
      have hev : νFun =ᶠ[𝓝 w] (fun _ ↦ (0 : ℂ)) :=
        Filter.eventually_of_mem hU fun x hx ↦ hν_supp2 x hx
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℂ), norm_zero]
      exact hM₁_pos.le
    · push Not at hw
      have hw1 : w ∈ closedBall w₀ 1 := by rw [mem_closedBall]; linarith
      have hd : HasFDerivAt νFun
          (χ w • fderiv ℝ μ₁ w + (χ' w).smulRight (μ₁ w)) w :=
        (hχ_deriv w).smul (hμ₁_diff w).hasFDerivAt
      rw [hd.fderiv]
      have hsr : ‖(χ' w).smulRight (μ₁ w)‖ ≤ ‖χ' w‖ * ‖μ₁ w‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_assoc, mul_comm ‖μ₁ w‖ ‖v‖,
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((χ' w).le_opNorm v) (norm_nonneg _)
      calc ‖χ w • fderiv ℝ μ₁ w + (χ' w).smulRight (μ₁ w)‖
          ≤ ‖χ w • fderiv ℝ μ₁ w‖ + ‖(χ' w).smulRight (μ₁ w)‖ := norm_add_le _ _
        _ ≤ ‖χ w‖ * ‖fderiv ℝ μ₁ w‖ + ‖χ' w‖ * ‖μ₁ w‖ :=
            add_le_add (norm_smul_le _ _) hsr
        _ ≤ 1 * L + (C₀ * s⁻¹) * (L * (2 * s)) := by
            have h1 : ‖χ w‖ ≤ 1 := by
              rw [Real.norm_of_nonneg (hχ_01 w).1]; exact (hχ_01 w).2
            have h2 : ‖μ₁ w‖ ≤ L * (2 * s) :=
              (hμ₁_lip w hw1).trans (mul_le_mul_of_nonneg_left hw hL_pos.le)
            exact add_le_add
              (mul_le_mul h1 (hL_bd w hw1) (norm_nonneg _) zero_le_one)
              (mul_le_mul (hχ'_bd w) h2 (norm_nonneg _) (by positivity))
        _ = (2 * C₀ + 1) * L := by
            have hsne : s ≠ 0 := hs_pos.ne'
            field_simp [hsne]
            ring
  -- Global Lipschitz bound on `νFun` with constant `M₁`.
  have hν_lip : ∀ x y : ℂ, ‖νFun x - νFun y‖ ≤ M₁ * dist x y := fun x y ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hν_diff z) (fun z _ ↦ hν_fd z) (mem_univ y) (mem_univ x)
    simpa [dist_eq_norm] using hmv
  -- Interpolate sup bound and Lipschitz bound to get a `(1/2)`-Hölder bound.
  set K₀ : ℝ := 2 * Real.sqrt (L * M₁ * s)
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  set K₀nn : ℝ≥0 := ⟨K₀, hK₀_nonneg⟩
  have hν_H : HolderWith K₀nn (1 / 2 : ℝ≥0) νFun := by
    intro x y
    rw [edist_dist, edist_dist]
    have hα : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K₀nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, hα]
    have hsup2 : ‖νFun x - νFun y‖ ≤ 4 * L * s := by
      calc ‖νFun x - νFun y‖ ≤ ‖νFun x‖ + ‖νFun y‖ := norm_sub_le _ _
        _ ≤ 2 * L * s + 2 * L * s := add_le_add (hν_sup x) (hν_sup y)
        _ = 4 * L * s := by ring
    have hsq : ‖νFun x - νFun y‖ ^ 2 ≤ (K₀ * dist x y ^ (1 / 2 : ℝ)) ^ 2 := by
      calc ‖νFun x - νFun y‖ ^ 2
          = ‖νFun x - νFun y‖ * ‖νFun x - νFun y‖ := sq _
        _ ≤ (4 * L * s) * (M₁ * dist x y) :=
            mul_le_mul hsup2 (hν_lip x y) (norm_nonneg _) (by positivity)
        _ = (2 * Real.sqrt (L * M₁ * s)) ^ 2 * (dist x y ^ (1 / 2 : ℝ)) ^ 2 := by
            have hsq1 : (2 * Real.sqrt (L * M₁ * s)) ^ 2 = 4 * (L * M₁ * s) := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
            have hsq2 : (dist x y ^ (1 / 2 : ℝ)) ^ 2 = dist x y := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]; norm_num
            rw [hsq1, hsq2]; ring
        _ = (K₀ * dist x y ^ (1 / 2 : ℝ)) ^ 2 := by rw [← mul_pow]
    have hrhs : 0 ≤ K₀ * dist x y ^ (1 / 2 : ℝ) := by positivity
    change ‖νFun x - νFun y‖ ≤ K₀ * dist x y ^ (1 / 2 : ℝ)
    nlinarith [norm_nonneg (νFun x - νFun y)]
  -- Package `νFun` into `TauCeti.HolderSpace (1 / 2) ℂ ℂ`.
  let νB : BoundedContinuousFunction ℂ ℂ :=
    BoundedContinuousFunction.mkOfBound ⟨νFun, hν_diff.continuous⟩ (4 * L * s) fun x y ↦ by
      rw [dist_eq_norm]
      calc ‖νFun x - νFun y‖ ≤ ‖νFun x‖ + ‖νFun y‖ := norm_sub_le _ _
        _ ≤ 2 * L * s + 2 * L * s := add_le_add (hν_sup x) (hν_sup y)
        _ = 4 * L * s := by ring
  let ν : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction νB hν_H.memHolder
  have hν_apply : ∀ w, ν w = νFun w := fun w ↦ by
    simpa [ν, νB] using TauCeti.HolderSpace.ofBoundedContinuousFunction_apply νB hν_H.memHolder w
  refine ⟨s, hs_pos, hs_le, ν, ?_, ?_, ?_⟩
  · rw [TauCeti.mem_supportedHolderSubmodule_iff]
    intro w hw
    rw [hν_apply w]
    exact hν_supp1 w hw
  · have hnorm_le : ‖ν‖ ≤ 2 * L * s + K₀ :=
      TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (M := 2 * L * s) (K := K₀nn)
        (by positivity) (fun w ↦ by rw [hν_apply w]; exact hν_sup w)
        (by simpa [funext hν_apply] using hν_H)
    have hterm1 : 2 * L * s < δ / 2 := by
      have hden : 0 < 4 * L + 1 := by positivity
      calc 2 * L * s ≤ 2 * L * (δ / (4 * L + 1)) := by gcongr
        _ = δ * (2 * L / (4 * L + 1)) := by ring
        _ < δ * (1 / 2) := mul_lt_mul_of_pos_left
            (by rw [div_lt_div_iff₀ hden two_pos]; linarith) hδ
        _ = δ / 2 := by ring
    have hterm2 : K₀ < δ / 2 := by
      have hden : 0 < 16 * L * M₁ + 1 := by positivity
      have hrad : L * M₁ * s < (δ / 4) ^ 2 := by
        calc L * M₁ * s ≤ L * M₁ * (δ ^ 2 / (16 * L * M₁ + 1)) := by gcongr
          _ = δ ^ 2 * (L * M₁ / (16 * L * M₁ + 1)) := by ring
          _ < δ ^ 2 * (1 / 16) := mul_lt_mul_of_pos_left
              (by rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 16)]; linarith)
              (sq_pos_of_pos hδ)
          _ = (δ / 4) ^ 2 := by ring
      have hsq : Real.sqrt (L * M₁ * s) < δ / 4 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ δ / 4)]
        exact Real.sqrt_lt_sqrt (by positivity) hrad
      dsimp [K₀]
      linarith
    linarith
  · intro w hw
    rw [hν_apply w]
    change χ w • μ₁ w = μ₁ w
    rw [hχ_one w hw, one_smul]

/-! ### Step 2: Local analytic factorization (Stoilow) for `C¹` Beltrami solutions -/

/-- Wirtinger derivatives of the inverse affine Beltrami map `A.symm`. -/
private lemma planarWirtingerDeriv_beltramiLinearEquiv_symm (a : ℂ) (ha : Complex.normSq a ≠ 1)
    (w : ℂ) :
    planarWirtingerDeriv (TauCeti.Beltrami.linearEquiv a ha).symm w =
        ((1 - Complex.normSq a : ℝ) : ℂ)⁻¹ ∧
      planarWirtingerDerivBar (TauCeti.Beltrami.linearEquiv a ha).symm w =
        -((1 - Complex.normSq a : ℝ) : ℂ)⁻¹ * a := by
  set A := TauCeti.Beltrami.linearEquiv a ha
  have hfd : fderiv ℝ (A.symm : ℂ → ℂ) w = (A.symm : ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.fderiv (A.symm : ℂ →L[ℝ] ℂ)
  have h1 : A.symm 1 = ((1 - Complex.normSq a : ℝ) : ℂ)⁻¹ * (1 - a) := by
    rw [TauCeti.Beltrami.linearEquiv_symm_apply]; simp [Complex.real_smul]
  have hI : A.symm I = ((1 - Complex.normSq a : ℝ) : ℂ)⁻¹ * (I + a * I) := by
    rw [TauCeti.Beltrami.linearEquiv_symm_apply]
    simp [Complex.real_smul]
    ring
  constructor
  · rw [planarWirtingerDeriv_eq_fderiv, hfd]
    change (2 : ℂ)⁻¹ * (A.symm 1 - I * A.symm I) = _
    rw [h1, hI]
    linear_combination ((1 - Complex.normSq a : ℝ) : ℂ)⁻¹ * (-2⁻¹) * (1 + a) * Complex.I_sq
  · rw [planarWirtingerDerivBar_eq_fderiv, hfd]
    change (2 : ℂ)⁻¹ * (A.symm 1 + I * A.symm I) = _
    rw [h1, hI]
    linear_combination ((1 - Complex.normSq a : ℝ) : ℂ)⁻¹ * (2⁻¹) * (1 + a) * Complex.I_sq

/-- **Local Stoilow analytic factorization**: near any `z₀ ∈ ℂ`, a `C¹` solution `f` of
`∂̄f = μ ∂f` with `C¹` coefficient `μ` (`‖μ‖ < 1` everywhere) factors as `f = F ∘ φ` where `φ` is a
local `C¹` diffeomorphism onto a disc `φ.target` and `F` is analytic on `φ.target`. -/
private lemma exists_local_analytic_chart {f μ : ℂ → ℂ}
    (hf_cd : ContDiff ℝ 1 f) (hμ_cd : ContDiff ℝ 1 μ) (hμ_lt : ∀ z, ‖μ z‖ < 1)
    (hbel : ∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z) (z₀ : ℂ) :
    ∃ (φ : OpenPartialHomeomorph ℂ ℂ) (F : ℂ → ℂ),
      z₀ ∈ φ.source ∧ ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
      AnalyticOnNhd ℂ F φ.target ∧ IsPreconnected φ.target ∧
      ∀ z ∈ φ.source, f z = F (φ z) := by
  set a : ℂ := μ z₀
  have ha_lt : ‖a‖ < 1 := hμ_lt z₀
  have hnormSq : Complex.normSq a ≠ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  set A : ℂ ≃L[ℝ] ℂ := TauCeti.Beltrami.linearEquiv a hnormSq
  set w₀ : ℂ := A z₀
  set f₁ : ℂ → ℂ := f ∘ A.symm
  set μ₁ : ℂ → ℂ := fun w ↦ (μ (A.symm w) - a) / (1 - μ (A.symm w) * conj a)
  have hden_ne : ∀ w, 1 - μ (A.symm w) * conj a ≠ 0 := fun w h ↦ by
    have heq : μ (A.symm w) * conj a = 1 := sub_eq_zero.mp h |>.symm
    have hlt : ‖μ (A.symm w) * conj a‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖μ (A.symm w)‖ * ‖a‖ ≤ 1 * ‖a‖ :=
            mul_le_mul_of_nonneg_right (hμ_lt _).le (norm_nonneg a)
        _ = ‖a‖ := one_mul _
        _ < 1 := ha_lt
    rw [heq, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hμ₁_cd : ContDiff ℝ 1 μ₁ := by
    have hcomp : ContDiff ℝ 1 (fun w ↦ μ (A.symm w)) := hμ_cd.comp A.symm.contDiff
    have heq : μ₁ = fun w ↦ (μ (A.symm w) - a) * (1 - μ (A.symm w) * conj a)⁻¹ :=
      funext fun w ↦ div_eq_mul_inv _ _
    rw [heq]
    exact (hcomp.sub contDiff_const).mul
      ((contDiff_const.sub (hcomp.mul contDiff_const)).inv hden_ne)
  have hμ₁_zero : μ₁ w₀ = 0 := by simp [μ₁, w₀, a]
  have hf₁_cd : ContDiff ℝ 1 f₁ := hf_cd.comp A.symm.contDiff
  have hf₁_bel : ∀ w, planarWirtingerDerivBar f₁ w = μ₁ w * planarWirtingerDeriv f₁ w := fun w ↦ by
    refine wirtingerDerivBar_comp_eq_mul_of_intertwining
      (A.symm.differentiableAt) (hf_cd.differentiable one_ne_zero _) (hbel _) ?_
    obtain ⟨hd, hdb⟩ := planarWirtingerDeriv_beltramiLinearEquiv_symm a hnormSq w
    rw [hd, hdb]
    set c : ℂ := ((1 - Complex.normSq a : ℝ) : ℂ)⁻¹
    have hc_conj : conj c = c := by simp [c]
    have hne : 1 - μ (A.symm w) * conj a ≠ 0 := hden_ne w
    simp only [μ₁, map_neg, map_mul, hc_conj]
    field_simp [hne]
    ring
  -- Build a small-norm `C^{0, 1/2}` cutoff `ν` and solve `∂̄ψ = ν ∂ψ` near `w₀`.
  obtain ⟨δ, hδ, _, hsolve⟩ :=
    TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv (α := (1 / 2 : ℝ≥0))
      (by norm_num) (by norm_num) w₀ 1
  obtain ⟨s, hs_pos, hs_le, ν, hν_supp, hν_lt, hν_eq⟩ :=
    exists_small_holder_cutoff hμ₁_cd hμ₁_zero hδ
  obtain ⟨h, _, _, hψ_cd, _, hψ_bel, _, _, hψ_strict⟩ := hsolve ν hν_supp hν_lt
  set ψ : ℂ → ℂ := fun w ↦ w + (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • h z
  obtain ⟨L₀, hL₀⟩ := hψ_strict w₀ (mem_closedBall_self zero_le_one)
  set eψ : OpenPartialHomeomorph ℂ ℂ := hL₀.toOpenPartialHomeomorph ψ
  have hw₀_src : w₀ ∈ eψ.source := hL₀.mem_toOpenPartialHomeomorph_source
  have heψ_coe : (eψ : ℂ → ℂ) = ψ := hL₀.toOpenPartialHomeomorph_coe
  set V : Set ℂ := eψ.target ∩ eψ.symm ⁻¹' (ball w₀ s)
  have hV_open : IsOpen V := eψ.isOpen_inter_preimage_symm isOpen_ball
  have hψw₀_V : ψ w₀ ∈ V := by
    refine ⟨?_, ?_⟩
    · rw [← heψ_coe]; exact eψ.map_source hw₀_src
    · change eψ.symm (ψ w₀) ∈ ball w₀ s
      rw [← heψ_coe, eψ.left_inv hw₀_src]
      exact mem_ball_self hs_pos
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hV_open (ψ w₀) hψw₀_V
  -- On `V`, `eψ.symm` is `C¹` and `F := f₁ ∘ eψ.symm` is holomorphic.
  have heψ_symm_cd : ∀ u ∈ V, ContDiffAt ℝ 1 eψ.symm u := fun u hu ↦ by
    set w := eψ.symm u
    have hw_s : w ∈ ball w₀ s := hu.2
    have hw_1 : w ∈ closedBall w₀ 1 := by
      rw [mem_closedBall]; exact (mem_ball.mp hw_s).le.trans (by linarith)
    have hw_2 : w ∈ ball w₀ (1 + 1) := by
      rw [mem_ball]; exact (mem_ball.mp hw_s).trans (by linarith)
    obtain ⟨Lw, hLw⟩ := hψ_strict w hw_1
    have hfd_eψ : HasFDerivAt eψ (Lw : ℂ →L[ℝ] ℂ) w := by
      rw [heψ_coe]; exact hLw.hasFDerivAt
    have hcd_eψ : ContDiffAt ℝ 1 eψ w := by
      rw [heψ_coe]; exact hψ_cd.contDiffAt (isOpen_ball.mem_nhds hw_2)
    exact eψ.contDiffAt_symm hu.1 hfd_eψ hcd_eψ
  set F : ℂ → ℂ := f₁ ∘ eψ.symm
  have hF_diffC : DifferentiableOn ℂ F V := fun u hu ↦ by
    have hcd_inv : ContDiffAt ℝ 1 eψ.symm u := heψ_symm_cd u hu
    have hdiff_inv : DifferentiableAt ℝ eψ.symm u := hcd_inv.differentiableAt one_ne_zero
    set w := eψ.symm u
    have hw_s : w ∈ ball w₀ s := hu.2
    have hw_cb : w ∈ closedBall w₀ s := ball_subset_closedBall hw_s
    have hw_1 : w ∈ closedBall w₀ 1 := by
      rw [mem_closedBall]; exact (mem_ball.mp hw_s).le.trans (by linarith)
    have hw_2 : w ∈ ball w₀ (1 + 1) := by
      rw [mem_ball]; exact (mem_ball.mp hw_s).trans (by linarith)
    obtain ⟨Lw, hLw⟩ := hψ_strict w hw_1
    have hdiff_ψ : DifferentiableAt ℝ ψ w := hLw.hasFDerivAt.differentiableAt
    have hdiff_F : DifferentiableAt ℝ F u :=
      (hf₁_cd.differentiable one_ne_zero w).comp u hdiff_inv
    refine ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hdiff_F).mpr ?_)
      |>.differentiableWithinAt
    change planarWirtingerDerivBar F u = 0
    -- Differentiating `ψ ∘ eψ.symm = id` on `V` gives
    -- `∂̄(eψ.symm) u + μ₁ w * conj (∂(eψ.symm) u) = 0`.
    have hid_ev : (ψ ∘ eψ.symm) =ᶠ[𝓝 u] id := by
      filter_upwards [eψ.open_target.mem_nhds hu.1] with y hy
      change ψ (eψ.symm y) = y
      rw [← heψ_coe]
      exact eψ.right_inv hy
    have hbar_id : planarWirtingerDerivBar (ψ ∘ eψ.symm) u = 0 := by
      rw [planarWirtingerDerivBar_eq_fderiv, hid_ev.fderiv_eq, ← planarWirtingerDerivBar_eq_fderiv]
      exact planarWirtingerDerivBar_id u
    have hchain_id := planarWirtingerDerivBar_comp hdiff_ψ hdiff_inv
    have hψ_bel_w : planarWirtingerDerivBar ψ w = μ₁ w * planarWirtingerDeriv ψ w := by
      change TauCeti.conjWirtingerDeriv ψ w 1 = μ₁ w * TauCeti.wirtingerDeriv ψ w 1
      rw [hψ_bel w hw_2, hν_eq w hw_cb]
    rw [hbar_id, hψ_bel_w] at hchain_id
    -- `planarWirtingerDeriv ψ w ≠ 0` since `det (fderiv ℝ ψ w) = det Lw ≠ 0`.
    have hdet_ne : (fderiv ℝ ψ w).det ≠ 0 := by
      rw [hLw.hasFDerivAt.fderiv]
      intro h0
      have hcomp : ((Lw.symm : ℂ →L[ℝ] ℂ).toLinearMap).comp ((Lw : ℂ →L[ℝ] ℂ).toLinearMap) =
          LinearMap.id := by
        ext x; simp
      have h1 : LinearMap.det (((Lw.symm : ℂ →L[ℝ] ℂ).toLinearMap).comp
          ((Lw : ℂ →L[ℝ] ℂ).toLinearMap)) = 1 := by
        rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      change LinearMap.det (Lw : ℂ →L[ℝ] ℂ).toLinearMap = 0 at h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    have hdψ_ne : planarWirtingerDeriv ψ w ≠ 0 := by
      intro h0
      apply hdet_ne
      rw [det_fderiv_eq_complexJacobian_smooth, complexJacobian_apply, hψ_bel_w, h0]
      simp
    have hkill : planarWirtingerDerivBar eψ.symm u +
        μ₁ w * conj (planarWirtingerDeriv eψ.symm u) = 0 := by
      have hfac : planarWirtingerDeriv ψ w *
          (planarWirtingerDerivBar eψ.symm u +
            μ₁ w * conj (planarWirtingerDeriv eψ.symm u)) = 0 := by
        linear_combination -hchain_id
      exact (mul_eq_zero.mp hfac).resolve_left hdψ_ne
    rw [planarWirtingerDerivBar_comp (hf₁_cd.differentiable one_ne_zero w) hdiff_inv, hf₁_bel w]
    calc planarWirtingerDeriv f₁ w * planarWirtingerDerivBar eψ.symm u +
          μ₁ w * planarWirtingerDeriv f₁ w * conj (planarWirtingerDeriv eψ.symm u)
        = planarWirtingerDeriv f₁ w *
            (planarWirtingerDerivBar eψ.symm u + μ₁ w * conj (planarWirtingerDeriv eψ.symm u)) := by
          ring
      _ = 0 := by rw [hkill, mul_zero]
  -- Assemble chart `φ` with target `ball (ψ w₀) ρ`.
  set e : OpenPartialHomeomorph ℂ ℂ := A.toHomeomorph.toOpenPartialHomeomorph.trans eψ
  set B : Set ℂ := ball (ψ w₀) ρ
  set φ : OpenPartialHomeomorph ℂ ℂ := (e.symm.restr B).symm
  have hB_sub_etgt : B ⊆ e.target := fun u hu ↦ by
    have huV : u ∈ V := hρ_sub hu
    exact ⟨huV.1, mem_univ _⟩
  have hφ_tgt : φ.target = B := by
    change e.target ∩ interior B = B
    rw [isOpen_ball.interior_eq, inter_eq_right.mpr hB_sub_etgt]
  have hφ_src_eq : φ.source = e.source ∩ e ⁻¹' B := by
    change e.source ∩ e ⁻¹' interior B = e.source ∩ e ⁻¹' B
    rw [isOpen_ball.interior_eq]
  have hz₀_e : z₀ ∈ e.source := ⟨mem_univ z₀, hw₀_src⟩
  have he_z₀ : e z₀ = ψ w₀ := by
    change eψ (A z₀) = ψ w₀
    rw [heψ_coe]
  have hz₀_φ : z₀ ∈ φ.source := by
    rw [hφ_src_eq]
    exact ⟨hz₀_e, by rw [mem_preimage, he_z₀]; exact mem_ball_self hρ_pos⟩
  have hφ_coe : ∀ z, φ z = ψ (A z) := fun z ↦ by
    change eψ (A z) = ψ (A z)
    rw [heψ_coe]
  have hφ_symm_coe : ∀ u, φ.symm u = A.symm (eψ.symm u) := fun _ ↦ rfl
  refine ⟨φ, F, hz₀_φ, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ContDiffOn ℝ 1 φ φ.source`
    intro z hz
    have hφ_eq : (φ : ℂ → ℂ) = fun x ↦ ψ (A x) := funext hφ_coe
    rw [hφ_eq]
    rw [hφ_src_eq] at hz
    have hAz_src : A z ∈ eψ.source := hz.1.2
    have hψAz_B : ψ (A z) ∈ B := by
      have : e z ∈ B := hz.2
      rwa [show e z = ψ (A z) from hφ_coe z] at this
    have hAz_s : A z ∈ ball w₀ s := by
      have hV := hρ_sub hψAz_B
      have hinv : eψ.symm (ψ (A z)) = A z := by
        rw [← heψ_coe]; exact eψ.left_inv hAz_src
      have := hV.2
      rwa [mem_preimage, hinv] at this
    have hAz_2 : A z ∈ ball w₀ (1 + 1) := by
      rw [mem_ball]; exact (mem_ball.mp hAz_s).trans (by linarith)
    exact ((hψ_cd.contDiffAt (isOpen_ball.mem_nhds hAz_2)).comp z A.contDiff.contDiffAt)
      |>.contDiffWithinAt
  · -- `ContDiffOn ℝ 1 φ.symm φ.target`
    intro u hu
    rw [hφ_tgt] at hu
    have hsymm_eq : (φ.symm : ℂ → ℂ) = fun y ↦ A.symm (eψ.symm y) := funext hφ_symm_coe
    rw [hsymm_eq]
    exact (A.symm.contDiff.contDiffAt.comp u (heψ_symm_cd u (hρ_sub hu))).contDiffWithinAt
  · -- `AnalyticOnNhd ℂ F φ.target`
    intro u hu
    rw [hφ_tgt] at hu
    exact hF_diffC.analyticAt (hV_open.mem_nhds (hρ_sub hu))
  · -- `IsPreconnected φ.target`
    rw [hφ_tgt]
    exact (convex_ball (ψ w₀) ρ).isPreconnected
  · -- `∀ z ∈ φ.source, f z = F (φ z)`
    intro z hz
    rw [hφ_src_eq] at hz
    have hAz_src : A z ∈ eψ.source := hz.1.2
    have hinv : eψ.symm (φ z) = A z := by
      rw [hφ_coe z, ← heψ_coe]
      exact eψ.left_inv hAz_src
    change f z = f (A.symm (eψ.symm (φ z)))
    rw [hinv, A.symm_apply_apply]

/-! ### Step 3: Local power normal form, discrete critical set, and degree 1 -/

/-- If `f` admits local analytic factorizations everywhere and `‖f z - z‖ ≤ C₀`, then `f` cannot
be constant on any nonempty open set. -/
private lemma not_eventuallyEq_const_of_local_analytic {f : ℂ → ℂ} {C₀ : ℝ}
    (hbd : ∀ z, ‖f z - z‖ ≤ C₀)
    (hchart : ∀ z₀ : ℂ, ∃ (φ : OpenPartialHomeomorph ℂ ℂ) (F : ℂ → ℂ),
      z₀ ∈ φ.source ∧ ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
      AnalyticOnNhd ℂ F φ.target ∧ IsPreconnected φ.target ∧
      ∀ z ∈ φ.source, f z = F (φ z))
    (z₀ : ℂ) (c : ℂ) : ¬ (f =ᶠ[𝓝 z₀] fun _ ↦ c) := by
  intro hev
  set U : Set ℂ := interior {z : ℂ | f z = c}
  have hU_ne : U.Nonempty := ⟨z₀, mem_interior_iff_mem_nhds.mpr hev⟩
  have hU_open : IsOpen U := isOpen_interior
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    obtain ⟨φ, F, hz_src, -, -, hF_an, hφ_conn, hfac⟩ := hchart z
    obtain ⟨z₁, hz₁_src, hz₁_U⟩ := mem_closure_iff.mp hz φ.source φ.open_source hz_src
    have hnhds : φ.source ∩ U ∈ 𝓝 z₁ :=
      (φ.open_source.inter hU_open).mem_nhds ⟨hz₁_src, hz₁_U⟩
    have hU_tgt : φ.target ∩ φ.symm ⁻¹' (φ.source ∩ U) ∈ 𝓝 (φ z₁) := by
      refine (φ.isOpen_inter_preimage_symm (φ.open_source.inter hU_open)).mem_nhds ?_
      exact ⟨φ.map_source hz₁_src, by rw [mem_preimage, φ.left_inv hz₁_src]; exact ⟨hz₁_src, hz₁_U⟩⟩
    have hF_ev : (fun u ↦ F u - c) =ᶠ[𝓝 (φ z₁)] 0 := by
      filter_upwards [hU_tgt] with u hu
      have hsub : f (φ.symm u) = c := interior_subset hu.2.2
      have hEq : f (φ.symm u) = F u := by
        simpa [φ.right_inv hu.1] using hfac (φ.symm u) hu.2.1
      simp [← hEq, hsub]
    have hF_zero : EqOn (fun u ↦ F u - c) 0 φ.target :=
      (hF_an.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hφ_conn (φ.map_source hz₁_src) hF_ev
    have hsub_src : φ.source ⊆ {x : ℂ | f x = c} := fun x hx ↦ by
      have := hF_zero (φ.map_source hx)
      change f x = c
      rw [hfac x hx]
      exact sub_eq_zero.mp this
    exact mem_interior.mpr ⟨φ.source, hsub_src, φ.open_source, hz_src⟩
  have hU_univ : U = univ := (isClopen_iff.mp ⟨hU_closed, hU_open⟩).resolve_left hU_ne.ne_empty
  have hf_const : ∀ z, f z = c := fun z ↦ interior_subset (hU_univ.symm ▸ mem_univ z)
  -- Contradicts `‖f z - z‖ ≤ C₀` for large `z`.
  set R : ℝ := max C₀ 0 + ‖c‖ + 1
  set z : ℂ := (R : ℂ)
  have hnorm_z : ‖z‖ = R := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle : ‖z‖ ≤ C₀ + ‖c‖ := by
    calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ = ‖f z - z‖ + ‖c‖ := by rw [hf_const z, norm_sub_rev]
      _ ≤ C₀ + ‖c‖ := add_le_add (hbd z) le_rfl
  linarith [le_max_left C₀ 0]

/-- Local power normal form for `f` at every `z₀`: `f z - f z₀ = χ(z)^m` in a `C¹` chart `χ`
centered at `z₀` with `m ≥ 1`. -/
private lemma exists_local_power_chart {f μ : ℂ → ℂ} {C₀ : ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hμ_cd : ContDiff ℝ 1 μ) (hμ_lt : ∀ z, ‖μ z‖ < 1)
    (hbel : ∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z)
    (hbd : ∀ z, ‖f z - z‖ ≤ C₀) (z₀ : ℂ) :
    ∃ (χ : OpenPartialHomeomorph ℂ ℂ) (m : ℕ), 0 < m ∧
      z₀ ∈ χ.source ∧ χ z₀ = 0 ∧
      ContDiffOn ℝ 1 χ χ.source ∧ ContDiffOn ℝ 1 χ.symm χ.target ∧
      ∀ z ∈ χ.source, f z - f z₀ = χ z ^ m := by
  have hchart := exists_local_analytic_chart hf_cd hμ_cd hμ_lt hbel
  obtain ⟨φ, F, hz₀, hφ_cd, hφ_symm_cd, hF_an, hφ_conn, hfac⟩ := hchart z₀
  have hF_at : AnalyticAt ℂ F (φ z₀) := hF_an (φ z₀) (φ.map_source hz₀)
  have hord_ne_top : analyticOrderAt (fun u ↦ F u - F (φ z₀)) (φ z₀) ≠ ⊤ := by
    intro htop
    have hevF : (fun u ↦ F u - F (φ z₀)) =ᶠ[𝓝 (φ z₀)] 0 := analyticOrderAt_eq_top.mp htop
    have hevf : f =ᶠ[𝓝 z₀] fun _ ↦ f z₀ := by
      have hmem := (φ.continuousOn.continuousAt (φ.open_source.mem_nhds hz₀)).preimage_mem_nhds hevF
      filter_upwards [φ.open_source.mem_nhds hz₀, hmem] with z hz hFz
      rw [hfac z hz, hfac z₀ hz₀]
      exact sub_eq_zero.mp hFz
    exact not_eventuallyEq_const_of_local_analytic hbd hchart z₀ (f z₀) hevf
  obtain ⟨m, hm_eq⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_zero
    have h0 : analyticOrderAt (fun u ↦ F u - F (φ z₀)) (φ z₀) = 0 := hm_eq.symm
    have hne : (fun u ↦ F u - F (φ z₀)) (φ z₀) ≠ 0 :=
      (hF_at.sub analyticAt_const).analyticOrderAt_eq_zero.mp h0
    exact hne (sub_self _)
  obtain ⟨e, he_src, he0, he_sub, he_an, he_symm_an, he_pow⟩ :=
    hF_at.exists_openPartialHomeomorph_sub_eq_pow hm_pos hm_eq.symm
      (φ.open_target.mem_nhds (φ.map_source hz₀))
  set χ : OpenPartialHomeomorph ℂ ℂ := φ.trans e
  have hz₀_χ : z₀ ∈ χ.source := ⟨hz₀, he_src⟩
  refine ⟨χ, m, hm_pos, hz₀_χ, by change e (φ z₀) = 0; exact he0, ?_, ?_, ?_⟩
  · intro z hz
    have hφz_src : φ z ∈ e.source := hz.2
    have he_cd : ContDiffAt ℝ 1 e (φ z) :=
      ((he_an (φ z) hφz_src).contDiffAt.of_le le_top).restrict_scalars ℝ
    have hφ_at : ContDiffAt ℝ 1 φ z := hφ_cd.contDiffAt (φ.open_source.mem_nhds hz.1)
    exact (he_cd.comp z hφ_at).contDiffWithinAt
  · intro u hu
    have he_symm_u : e.symm u ∈ φ.target := he_sub (e.map_target hu.1)
    have he_symm_cd : ContDiffAt ℝ 1 e.symm u :=
      ((he_symm_an u hu.1).contDiffAt.of_le le_top).restrict_scalars ℝ
    have hφ_symm_at : ContDiffAt ℝ 1 φ.symm (e.symm u) :=
      hφ_symm_cd.contDiffAt (φ.open_target.mem_nhds he_symm_u)
    exact (hφ_symm_at.comp u he_symm_cd).contDiffWithinAt
  · intro z hz
    rw [hfac z hz.1, hfac z₀ hz₀]
    exact he_pow (φ z) hz.2

/-- Determinant formula in a local power chart `f z - f z₀ = χ(z)^m`: the critical point (if any)
is isolated in `χ.source`, and if `m = 1` then `(fderiv ℝ f z₀).det ≠ 0`. -/
private lemma det_fderiv_in_power_chart {f : ℂ → ℂ} {χ : OpenPartialHomeomorph ℂ ℂ} {z₀ : ℂ} {m : ℕ}
    (hχ_cd : ContDiffOn ℝ 1 χ χ.source)
    (hχ_symm_cd : ContDiffOn ℝ 1 χ.symm χ.target)
    (hpow : ∀ z ∈ χ.source, f z - f z₀ = χ z ^ m) {z : ℂ} (hz : z ∈ χ.source) :
    (fderiv ℝ f z).det =
      ‖(m : ℂ) * χ z ^ (m - 1)‖ ^ 2 * (fderiv ℝ χ z).det ∧ (fderiv ℝ χ z).det ≠ 0 := by
  have hχ_at : DifferentiableAt ℝ χ z :=
    (hχ_cd.contDiffAt (χ.open_source.mem_nhds hz)).differentiableAt one_ne_zero
  have hχ_symm_at : DifferentiableAt ℝ χ.symm (χ z) :=
    (hχ_symm_cd.contDiffAt (χ.open_target.mem_nhds (χ.map_source hz))).differentiableAt one_ne_zero
  -- `(fderiv ℝ χ z).det ≠ 0` from `χ.symm ∘ χ = id` near `z`.
  have hχ_det_ne : (fderiv ℝ χ z).det ≠ 0 := by
    have hev : (χ.symm ∘ χ) =ᶠ[𝓝 z] id := by
      filter_upwards [χ.open_source.mem_nhds hz] with w hw using χ.left_inv hw
    have hcomp : (fderiv ℝ χ.symm (χ z)).comp (fderiv ℝ χ z) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z hχ_symm_at hχ_at, hev.fderiv_eq, fderiv_id]
    have hdet1 : ((fderiv ℝ χ.symm (χ z)).comp (fderiv ℝ χ z)).det = 1 := by
      rw [hcomp]; exact LinearMap.det_id
    change LinearMap.det ((fderiv ℝ χ.symm (χ z)).toLinearMap.comp (fderiv ℝ χ z).toLinearMap) = 1
      at hdet1
    rw [LinearMap.det_comp] at hdet1
    intro h0
    change LinearMap.det (fderiv ℝ χ z).toLinearMap = 0 at h0
    rw [h0, mul_zero] at hdet1
    exact zero_ne_one hdet1
  -- Express `fderiv ℝ f z` via the chain rule for `w ↦ f z₀ + (χ w) ^ m`.
  set g : ℂ → ℂ := fun u ↦ f z₀ + u ^ m
  have hg_deriv : HasDerivAt g ((m : ℂ) * χ z ^ (m - 1)) (χ z) :=
    (hasDerivAt_pow m (χ z)).const_add (f z₀)
  have hg_diff : DifferentiableAt ℝ g (χ z) := hg_deriv.differentiableAt.restrictScalars ℝ
  have hev_f : f =ᶠ[𝓝 z] g ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hz] with w hw
    change f w = f z₀ + χ w ^ m
    exact eq_add_of_sub_eq' (hpow w hw)
  have hfd_f : fderiv ℝ f z = (fderiv ℝ g (χ z)).comp (fderiv ℝ χ z) := by
    rw [hev_f.fderiv_eq, fderiv_comp z hg_diff hχ_at]
  have hdet_g : (fderiv ℝ g (χ z)).det = ‖(m : ℂ) * χ z ^ (m - 1)‖ ^ 2 := by
    rw [det_fderiv_eq_complexJacobian_smooth g (χ z), complexJacobian_apply,
      planarWirtingerDeriv_of_hasDerivAt hg_deriv,
      planarWirtingerDerivBar_of_hasDerivAt hg_deriv, norm_zero]
    ring
  refine ⟨?_, hχ_det_ne⟩
  rw [hfd_f]
  change LinearMap.det ((fderiv ℝ g (χ z)).toLinearMap.comp (fderiv ℝ χ z).toLinearMap) = _
  rw [LinearMap.det_comp]
  exact congrArg (· * (fderiv ℝ χ z).det) hdet_g

/-- If `m ≥ 2` and `0 < ‖w‖ < r ^ m`, there exist two distinct `m`-th roots of `w` in `ball 0 r`. -/
private lemma exists_two_roots_in_ball {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r)
    {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < r ^ m) :
    ∃ ξ₁ ξ₂ : ℂ, ξ₁ ≠ ξ₂ ∧ ξ₁ ∈ ball (0 : ℂ) r ∧ ξ₂ ∈ ball (0 : ℂ) r ∧
      ξ₁ ^ m = w ∧ ξ₂ ^ m = w := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ξ₁ : ℂ := Complex.exp (Complex.log w / (m : ℂ))
  set ζ : ℂ := Complex.exp (2 * Real.pi * I / (m : ℂ))
  set ξ₂ : ℂ := ξ₁ * ζ
  have hξ₁_pow : ξ₁ ^ m = w := by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hm_ne, Complex.exp_log hw0]
  have hζ_pow : ζ ^ m = 1 := by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hm_ne, Complex.exp_two_pi_mul_I]
  have hξ₂_pow : ξ₂ ^ m = w := by rw [mul_pow, hξ₁_pow, hζ_pow, mul_one]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hdiv : (m : ℂ)⁻¹ = (n : ℂ) := by
      have : (2 * (Real.pi : ℂ) * I) * (m : ℂ)⁻¹ = (2 * (Real.pi : ℂ) * I) * (n : ℂ) := by
        calc (2 * (Real.pi : ℂ) * I) * (m : ℂ)⁻¹
            = 2 * (Real.pi : ℂ) * I / (m : ℂ) := by rw [div_eq_mul_inv]
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * I) := hn
          _ = (2 * (Real.pi : ℂ) * I) * (n : ℂ) := mul_comm _ _
      exact mul_left_cancel₀ h2pi_ne this
    have hmul : (n : ℂ) * (m : ℂ) = 1 := by rw [← hdiv, inv_mul_cancel₀ hm_ne]
    have hmul_int : (n : ℤ) * (m : ℤ) = 1 := by
      have hre := congrArg Complex.re hmul
      simp only [mul_re, intCast_re, intCast_im, natCast_re, natCast_im, mul_zero, sub_zero,
        one_re] at hre
      exact_mod_cast hre
    have hdvd : (m : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have hle : m ≤ 1 := by
      have := Int.le_of_dvd zero_lt_one hdvd
      omega
    omega
  have hne : ξ₁ ≠ ξ₂ := fun h ↦ by
    have h0 : ξ₁ ≠ 0 := Complex.exp_ne_zero _
    have : ξ₁ * 1 = ξ₁ * ζ := by simpa using h
    exact hζ_ne (mul_left_cancel₀ h0 this).symm
  have hnorm1 : ‖ξ₁‖ < r := by
    by_contra hge
    push Not at hge
    have : r ^ m ≤ ‖ξ₁‖ ^ m := pow_le_pow_left₀ hr.le hge m
    rw [← norm_pow, hξ₁_pow] at this
    linarith
  have hζ_norm : ‖ζ‖ = 1 := by
    have heq : (2 * (Real.pi : ℂ) * I) / (m : ℂ) = ((2 * Real.pi / m : ℝ) : ℂ) * I := by
      push_cast; ring
    dsimp [ζ]
    rw [heq]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm2 : ‖ξ₂‖ < r := by
    rw [norm_mul, hζ_norm, mul_one]; exact hnorm1
  exact ⟨ξ₁, ξ₂, hne, by simpa [mem_ball, dist_zero_right] using hnorm1,
    by simpa [mem_ball, dist_zero_right] using hnorm2, hξ₁_pow, hξ₂_pow⟩

/-- Properness of the straight-line homotopy `H(t, z) = z + t • (f z - z)` when `‖f z - z‖ ≤ C₀`. -/
private lemma isProperMap_straightLineHomotopy {f : C(ℂ, ℂ)} {C₀ : ℝ}
    (hbd : ∀ z, ‖f z - z‖ ≤ C₀) :
    let H : (ContinuousMap.id ℂ).Homotopy f :=
      { toFun := fun p ↦ p.2 + (p.1 : ℝ) • (f p.2 - p.2)
        continuous_toFun := continuous_snd.add
          ((continuous_subtypeVal.comp continuous_fst).smul
            ((f.continuous.comp continuous_snd).sub continuous_snd))
        map_zero_left := fun z ↦ by simp
        map_one_left := fun z ↦ by simp }
    IsProperMap H := by
  intro H
  refine isProperMap_iff_isCompact_preimage.mpr ⟨H.continuous, fun K hK ↦ ?_⟩
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hsub : H ⁻¹' K ⊆ (univ : Set unitInterval) ×ˢ closedBall (0 : ℂ) (max M 0 + max C₀ 0) := by
    rintro ⟨t, z⟩ htz
    refine ⟨mem_univ t, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have hHM : ‖H (t, z)‖ ≤ max M 0 := by
      have hm := hM htz
      rw [mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left M 0)
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have hsmul : ‖(t : ℝ) • (f z - z)‖ ≤ max C₀ 0 := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      calc (t : ℝ) * ‖f z - z‖ ≤ 1 * max C₀ 0 :=
            mul_le_mul ht1 ((hbd z).trans (le_max_left C₀ 0)) (norm_nonneg _) zero_le_one
        _ = max C₀ 0 := one_mul _
    calc ‖z‖ = ‖H (t, z) - (t : ℝ) • (f z - z)‖ := by
          congr 1; change z = (z + (t : ℝ) • (f z - z)) - (t : ℝ) • (f z - z); abel
      _ ≤ ‖H (t, z)‖ + ‖(t : ℝ) • (f z - z)‖ := norm_sub_le _ _
      _ ≤ max M 0 + max C₀ 0 := add_le_add hHM hsmul
  exact (isCompact_univ.prod (isCompact_closedBall _ _)).of_isClosed_subset
    (hK.isClosed.preimage H.continuous) hsub

/-- Properness of a continuous map `f : ℂ → ℂ` with `‖f z - z‖ ≤ C₀`. -/
private lemma isProperMap_of_sub_id_bounded {f : ℂ → ℂ} {C₀ : ℝ}
    (hf : Continuous f) (hbd : ∀ z, ‖f z - z‖ ≤ C₀) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun K hK ↦ ?_⟩
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hsub : f ⁻¹' K ⊆ closedBall (0 : ℂ) (max M 0 + max C₀ 0) := fun z hz ↦ by
    rw [mem_closedBall, dist_zero_right]
    have hfz : ‖f z‖ ≤ max M 0 := by
      have hm := hM hz
      rw [mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left M 0)
    calc ‖z‖ = ‖f z - (f z - z)‖ := by abel_nf
      _ ≤ ‖f z‖ + ‖f z - z‖ := norm_sub_le _ _
      _ ≤ max M 0 + max C₀ 0 := add_le_add hfz ((hbd z).trans (le_max_left C₀ 0))
  exact (isCompact_closedBall _ _).of_isClosed_subset (hK.isClosed.preimage hf) hsub

/-! ### Step 4: Global `C¹` diffeomorphism for smooth compactly supported `μ` -/

/-- **Global `C¹` diffeomorphism theorem for smooth Beltrami coefficients.** If `μ : ℂ → ℂ` is
smooth and compactly supported with `‖μ z‖ ≤ k < 1` everywhere and `k * ‖B_p‖ < 1` (`p > 2`), then
`principalBeltramiMap` is a homeomorphism `e : ℂ ≃ₜ ℂ` with `C¹` inverse and strictly positive
real Jacobian determinant everywhere. -/
public theorem homeomorph_principalBeltramiMap_of_smooth {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hk1 : k < 1)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hμk : ∀ z : ℂ, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ e : ℂ ≃ₜ ℂ,
      (e : ℂ → ℂ) = principalBeltramiMap hp2 hk hμs.continuous.aestronglyMeasurable
        hμc (ae_of_all _ hμk) hcontr ∧
      ContDiff ℝ 1 (e.symm : ℂ → ℂ) ∧
      ∀ z : ℂ, 0 < (fderiv ℝ (e : ℂ → ℂ) z).det := by
  set hμm := hμs.continuous.aestronglyMeasurable
  set f := principalBeltramiMap hp2 hk hμm hμc (ae_of_all _ hμk) hcontr
  have hf_cd : ContDiff ℝ 1 f :=
    contDiff_one_principalBeltramiMap hp2 hk hμs hμc (ae_of_all _ hμk) hcontr
  have hμ_cd1 : ContDiff ℝ 1 μ := hμs.of_le (by simp)
  have hμ_lt : ∀ z, ‖μ z‖ < 1 := fun z ↦ (hμk z).trans_lt hk1
  have hf_bel : ∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z :=
    beltrami_principalBeltramiMap_everywhere hp2 hk hμs hμc (ae_of_all _ hμk) hcontr
  have hf_det_nn : ∀ z, 0 ≤ (fderiv ℝ f z).det :=
    det_fderiv_principalBeltramiMap_nonneg hp2 hk hk1 hμs hμc hμk hcontr
  obtain ⟨R₀, hR₀⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C₀, _, _, _, _, _, hbounds⟩ :=
    exists_uniform_bounds_principalBeltramiMap p hp2 k R₀ hk hcontr
  obtain ⟨hbd, _, _⟩ := hbounds hμm hμc ((subset_tsupport μ).trans hR₀) (ae_of_all _ hμk)
  -- Local power chart at every point.
  have hpow_all := exists_local_power_chart hf_cd hμ_cd1 hμ_lt hf_bel hbd
  -- Critical set `Crit = {z | (fderiv ℝ f z).det = 0}` is discrete, hence countable.
  set Crit : Set ℂ := {z : ℂ | (fderiv ℝ f z).det = 0}
  have hCrit_disc : DiscreteTopology Crit := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨z₀, hz₀⟩
    obtain ⟨χ, m, hm_pos, hz₀_χ, hχ0, hχ_cd, hχ_symm_cd, hpow⟩ := hpow_all z₀
    have heq : ({⟨z₀, hz₀⟩} : Set Crit) = (Subtype.val ⁻¹' χ.source : Set Crit) := by
      ext ⟨z, hz⟩
      simp only [mem_singleton_iff, Subtype.mk.injEq, mem_preimage]
      refine ⟨fun h ↦ h ▸ hz₀_χ, fun hz_src ↦ ?_⟩
      by_contra hne
      obtain ⟨hdet_eq, hχ_det⟩ := det_fderiv_in_power_chart hχ_cd hχ_symm_cd hpow hz_src
      have hχz_ne : χ z ≠ 0 := by
        rw [← hχ0]
        exact fun h ↦ hne (χ.injOn hz_src hz₀_χ h)
      have hprod_ne : (fderiv ℝ f z).det ≠ 0 := by
        rw [hdet_eq]
        refine mul_ne_zero ?_ hχ_det
        refine pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
        exact mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') (pow_ne_zero _ hχz_ne)
      exact hprod_ne hz
    rw [heq]
    exact χ.open_source.preimage continuous_subtypeVal
  have hCrit_cnt : Crit.Countable := by
    rw [Set.countable_coe_iff.symm]
    exact @countable_of_Lindelof_of_discrete Crit _ inferInstance hCrit_disc
  -- Degree of `f` is `1` via proper straight-line homotopy to `id`.
  set fC : C(ℂ, ℂ) := ⟨f, hf_cd.continuous⟩
  have hproper_f : IsProperMap fC := isProperMap_of_sub_id_bounded hf_cd.continuous hbd
  have hproper_H := isProperMap_straightLineHomotopy (f := fC) hbd
  set H : (ContinuousMap.id ℂ).Homotopy fC :=
    { toFun := fun p ↦ p.2 + (p.1 : ℝ) • (fC p.2 - p.2)
      continuous_toFun := continuous_snd.add
        ((continuous_subtypeVal.comp continuous_fst).smul
          ((fC.continuous.comp continuous_snd).sub continuous_snd))
      map_zero_left := fun z ↦ by simp
      map_one_left := fun z ↦ by simp }
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := ℂ) (E := ℂ) (d := 2) Complex.finrank_real_complex
  have hdeg : o.degree o Complex.finrank_real_complex fC = 1 := by
    have h1 := o.degree_eq_of_homotopy o Complex.finrank_real_complex Complex.finrank_real_complex
      H hproper_H
    rw [o.degree_id Complex.finrank_real_complex] at h1
    exact h1.symm
  -- Every regular value `y ∉ f '' Crit` has a unique preimage (`ncard = 1`).
  have hreg_unique : ∀ y, y ∉ f '' Crit → ∃ a, f ⁻¹' {y} = {a} := fun y hy ↦ by
    have hdet_ne : ∀ x ∈ fC ⁻¹' {y}, (fderiv ℝ f x).det ≠ 0 := fun x hx h0 ↦
      hy ⟨x, h0, hx⟩
    have hnc := o.degree_eq_ncard_sub_ncard Complex.finrank_real_complex hproper_f
      (f' := fderiv ℝ f) (fun x _ ↦ (hf_cd.differentiable one_ne_zero x).hasFDerivAt) hdet_ne
    have hneg_empty : {x : ℂ | (fderiv ℝ f x).det < 0} ∩ fC ⁻¹' {y} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hlt; linarith [hf_det_nn x]
    have hpos_eq : {x : ℂ | 0 < (fderiv ℝ f x).det} ∩ fC ⁻¹' {y} = f ⁻¹' {y} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, fC,
        ContinuousMap.coe_mk, and_iff_right_iff_imp]
      intro hx
      exact lt_of_le_of_ne (hf_det_nn x) (hdet_ne x hx).symm
    rw [hdeg, hneg_empty, hpos_eq, Set.ncard_empty, Nat.cast_zero, sub_zero] at hnc
    have hnc1 : (f ⁻¹' {y}).ncard = 1 := by exact_mod_cast hnc.symm
    exact Set.ncard_eq_one.mp hnc1
  -- Rule out `m ≥ 2` everywhere, hence `(fderiv ℝ f z).det > 0` everywhere.
  have hdet_pos : ∀ z : ℂ, 0 < (fderiv ℝ f z).det := fun z₀ ↦ by
    obtain ⟨χ, m, hm_pos, hz₀_χ, hχ0, hχ_cd, hχ_symm_cd, hpow⟩ := hpow_all z₀
    have hm1 : m = 1 := by
      by_contra hne1
      have hm2 : 2 ≤ m := by omega
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.isOpen_iff.mp χ.open_target 0 (hχ0 ▸ χ.map_source hz₀_χ)
      -- `(f '' Crit) ∪ {f z₀}` is countable, hence measure `0`, so `ball (f z₀) (r ^ m)`
      -- contains a regular value `y ≠ f z₀`.
      have hbad_zero : volume ((f '' Crit) ∪ {f z₀}) = 0 :=
        ((hCrit_cnt.image f).union (Set.countable_singleton (f z₀))).measure_zero volume
      have hball_pos : 0 < volume (ball (f z₀) (r ^ m)) :=
        measure_ball_pos volume (f z₀) (pow_pos hr_pos m)
      have hex_y : ∃ y ∈ ball (f z₀) (r ^ m), y ∉ (f '' Crit) ∪ {f z₀} := by
        by_contra hall
        push Not at hall
        have hle : volume (ball (f z₀) (r ^ m)) ≤ volume ((f '' Crit) ∪ {f z₀}) :=
          measure_mono hall
        rw [hbad_zero, nonpos_iff_eq_zero] at hle
        exact hball_pos.ne' hle
      obtain ⟨y, hy_ball, hy_good⟩ := hex_y
      have hy_reg : y ∉ f '' Crit := fun h ↦ hy_good (Or.inl h)
      have hy_ne : y ≠ f z₀ := fun h ↦ hy_good (Or.inr h)
      have hw0 : y - f z₀ ≠ 0 := sub_ne_zero.mpr hy_ne
      have hw_norm : ‖y - f z₀‖ < r ^ m := by
        simpa [mem_ball, dist_eq_norm] using hy_ball
      obtain ⟨ξ₁, ξ₂, hξ_ne, hξ₁_b, hξ₂_b, hξ₁_p, hξ₂_p⟩ :=
        exists_two_roots_in_ball hm2 hr_pos hw0 hw_norm
      have hz₁_src : χ.symm ξ₁ ∈ χ.source := χ.map_target (hr_sub hξ₁_b)
      have hz₂_src : χ.symm ξ₂ ∈ χ.source := χ.map_target (hr_sub hξ₂_b)
      have hz_ne : χ.symm ξ₁ ≠ χ.symm ξ₂ := fun h ↦ by
        have h1 : χ (χ.symm ξ₁) = χ (χ.symm ξ₂) := congrArg χ h
        rw [χ.right_inv (hr_sub hξ₁_b), χ.right_inv (hr_sub hξ₂_b)] at h1
        exact hξ_ne h1
      have hfz₁ : f (χ.symm ξ₁) = y := by
        have hp := hpow (χ.symm ξ₁) hz₁_src
        rw [χ.right_inv (hr_sub hξ₁_b), hξ₁_p] at hp
        exact sub_left_inj.mp hp
      have hfz₂ : f (χ.symm ξ₂) = y := by
        have hp := hpow (χ.symm ξ₂) hz₂_src
        rw [χ.right_inv (hr_sub hξ₂_b), hξ₂_p] at hp
        exact sub_left_inj.mp hp
      obtain ⟨a, ha⟩ := hreg_unique y hy_reg
      have h1 : χ.symm ξ₁ = a := by
        have : χ.symm ξ₁ ∈ f ⁻¹' {y} := hfz₁
        rw [ha, mem_singleton_iff] at this
        exact this
      have h2 : χ.symm ξ₂ = a := by
        have : χ.symm ξ₂ ∈ f ⁻¹' {y} := hfz₂
        rw [ha, mem_singleton_iff] at this
        exact this
      exact hz_ne (h1.trans h2.symm)
    obtain ⟨hdet_eq, hχ_det⟩ := det_fderiv_in_power_chart hχ_cd hχ_symm_cd hpow hz₀_χ
    have hdet_ne : (fderiv ℝ f z₀).det ≠ 0 := by
      rw [hdet_eq, hm1]
      simpa using hχ_det
    exact lt_of_le_of_ne (hf_det_nn z₀) hdet_ne.symm
  -- Hence `Crit = ∅`, so every `y` is regular and `f` is bijective.
  have hCrit_empty : Crit = ∅ := by
    ext z; simp only [Crit, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact (hdet_pos z).ne'
  have hbij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hreg_unique (f x₁) (by simp [hCrit_empty])
      have h1 : x₁ = a := by
        have : x₁ ∈ f ⁻¹' {f x₁} := rfl; rwa [ha, mem_singleton_iff] at this
      have h2 : x₂ = a := by
        have : x₂ ∈ f ⁻¹' {f x₁} := h.symm; rwa [ha, mem_singleton_iff] at this
      exact h1.trans h2.symm
    · obtain ⟨a, ha⟩ := hreg_unique y (by simp [hCrit_empty])
      refine ⟨a, ?_⟩
      have : a ∈ f ⁻¹' {y} := by rw [ha]; exact mem_singleton a
      exact this
  let e : ℂ ≃ₜ ℂ :=
    (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf_cd.continuous hproper_f.isClosedMap
  have he_coe : (e : ℂ → ℂ) = f := rfl
  have he_symm_cd : ContDiff ℝ 1 (e.symm : ℂ → ℂ) :=
    Homeomorph.contDiff_symm e
      (f₀' := fun a ↦ (fderiv ℝ f a).toContinuousLinearEquivOfDetNeZero (hdet_pos a).ne')
      (fun a ↦ by
        rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
        exact (hf_cd.differentiable one_ne_zero a).hasFDerivAt)
      hf_cd
  exact ⟨e, he_coe, he_symm_cd, hdet_pos⟩

/-! ### Step 5: Inverse Beltrami representation and uniform inverse bounds -/

/-- **Uniform inverse bounds for smooth Beltrami diffeomorphisms**: for smooth compactly supported
`μ` with `support μ ⊆ closedBall 0 R` and `‖μ z‖ ≤ k < 1` (`k * ‖B_p‖ < 1`, `p > 2`), the inverse
`e.symm` of `principalBeltramiMap` equals the principal Beltrami map of its pushforward Beltrami
coefficient and obeys uniform sup-norm, `(1 - 2/p)`-Hölder, and `L^p`-gradient bounds depending
only on `(p, k, R)`. -/
public theorem exists_uniform_inverse_bounds_of_smooth (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (k R : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ (C₀ C_H C_D : ℝ), 0 ≤ C₀ ∧ 0 ≤ C_H ∧ 0 ≤ C_D ∧
      ∀ {μ : ℂ → ℂ} (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ),
        Function.support μ ⊆ closedBall (0 : ℂ) R →
        ∀ (hμk : ∀ z : ℂ, ‖μ z‖ ≤ k),
        ∃ e : ℂ ≃ₜ ℂ,
          (e : ℂ → ℂ) = principalBeltramiMap hp2 hk hμs.continuous.aestronglyMeasurable
            hμc (ae_of_all _ hμk) hcontr ∧
          ContDiff ℝ 1 (e.symm : ℂ → ℂ) ∧
          (∀ w : ℂ, ‖e.symm w - w‖ ≤ C₀) ∧
          (∀ x y : ℂ, ‖e.symm x - e.symm y‖ ≤ ‖x - y‖ + C_H * ‖x - y‖ ^ (1 - 2 / (p : ℝ))) ∧
          eLpNorm (fderiv ℝ (fun z ↦ e.symm z - z)) (p : ℝ≥0∞) volume ≤ ENNReal.ofReal C_D := by
  obtain ⟨Cf, _, _, hCf_nn, _, _, hfwd⟩ :=
    exists_uniform_bounds_principalBeltramiMap p hp2 k R hk hcontr
  obtain ⟨C₀, C_H, C_D, hC₀_nn, hCH_nn, hCD_nn, hinv⟩ :=
    exists_uniform_bounds_principalBeltramiMap p hp2 k (R + Cf) hk hcontr
  refine ⟨C₀, C_H, C_D, hC₀_nn, hCH_nn, hCD_nn, fun {μ} hμs hμc hsupp hμk ↦ ?_⟩
  set hμm := hμs.continuous.aestronglyMeasurable
  obtain ⟨e, he_coe, hg_cd, hdet_pos⟩ :=
    homeomorph_principalBeltramiMap_of_smooth hp2 hk hk1 hμs hμc hμk hcontr
  set f : ℂ → ℂ := principalBeltramiMap hp2 hk hμm hμc (ae_of_all _ hμk) hcontr
  set g : ℂ → ℂ := ⇑e.symm
  have hf_cd : ContDiff ℝ 1 f :=
    contDiff_one_principalBeltramiMap hp2 hk hμs hμc (ae_of_all _ hμk) hcontr
  have hf_bel : ∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z :=
    beltrami_principalBeltramiMap_everywhere hp2 hk hμs hμc (ae_of_all _ hμk) hcontr
  have hf_bd : ∀ z, ‖f z - z‖ ≤ Cf := (hfwd hμm hμc hsupp (ae_of_all _ hμk)).1
  have hgf : ∀ z, g (f z) = z := fun z ↦ by
    change e.symm (f z) = z
    rw [← he_coe]
    exact e.symm_apply_apply z
  have hfg : ∀ w, f (g w) = w := fun w ↦ by
    change f (e.symm w) = w
    rw [← he_coe]
    exact e.apply_symm_apply w
  -- `planarWirtingerDeriv f z ≠ 0` everywhere since `det (fderiv ℝ f z) > 0`.
  have hdf_ne : ∀ z, planarWirtingerDeriv f z ≠ 0 := fun z h0 ↦ by
    have hpos : 0 < (fderiv ℝ f z).det := by rw [← he_coe]; exact hdet_pos z
    rw [det_fderiv_principalBeltramiMap hp2 hk hμs hμc (ae_of_all _ hμk) hcontr z, h0] at hpos
    simp at hpos
  -- Define the inverse Beltrami coefficient `ν(w) = -(μ(g w) * ∂f(g w) / conj (∂f(g w)))`.
  set ν : ℂ → ℂ := fun w ↦
    -(μ (g w) * planarWirtingerDeriv f (g w) / conj (planarWirtingerDeriv f (g w)))
  have hdf_cont : Continuous (planarWirtingerDeriv f) := by
    have heq : planarWirtingerDeriv f =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) :=
      funext fun z ↦ planarWirtingerDeriv_eq_fderiv f z
    rw [heq]
    have hfd := hf_cd.continuous_fderiv one_ne_zero
    exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
      (continuous_const.mul (hfd.clm_apply continuous_const)))
  have hν_cont : Continuous ν :=
    (((hμs.continuous.comp hg_cd.continuous).mul (hdf_cont.comp hg_cd.continuous)).div
      (continuous_conj.comp (hdf_cont.comp hg_cd.continuous))
      (fun w ↦ by simp [hdf_ne (g w)])).neg
  have hν_k : ∀ w, ‖ν w‖ ≤ k := fun w ↦ by
    have hne : ‖planarWirtingerDeriv f (g w)‖ ≠ 0 := norm_ne_zero_iff.mpr (hdf_ne (g w))
    dsimp [ν]
    rw [norm_neg, norm_div, norm_mul, RCLike.norm_conj, mul_div_cancel_right₀ _ hne]
    exact hμk (g w)
  have hν_supp : Function.support ν ⊆ closedBall (0 : ℂ) (R + Cf) := fun w hw ↦ by
    rw [Function.mem_support] at hw
    have hμ_ne : μ (g w) ≠ 0 := fun h0 ↦ hw (by simp [ν, h0])
    have hgw_R : ‖g w‖ ≤ R := by
      have hm := hsupp (Function.mem_support.mpr hμ_ne)
      rwa [mem_closedBall, dist_zero_right] at hm
    rw [mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(f (g w) - g w) + g w‖ := by rw [hfg w]; abel_nf
      _ ≤ ‖f (g w) - g w‖ + ‖g w‖ := norm_add_le _ _
      _ ≤ Cf + R := add_le_add (hf_bd (g w)) hgw_R
      _ = R + Cf := add_comm _ _
  have hν_cpt : HasCompactSupport ν :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + Cf)) fun w hw ↦
      Function.notMem_support.mp fun hm ↦ hw (hν_supp hm)
  -- Check `∂̄g w = ν w * ∂g w` everywhere by differentiating `g ∘ f = id` at `z = g w`.
  have hg_bel : ∀ w, planarWirtingerDerivBar g w = ν w * planarWirtingerDeriv g w := fun w ↦ by
    set z := g w
    have hid : g ∘ f = id := funext hgf
    have h0 : planarWirtingerDerivBar (g ∘ f) z = 0 := by
      rw [hid]; exact planarWirtingerDerivBar_id z
    have hch := planarWirtingerDerivBar_comp
      (hg_cd.differentiable one_ne_zero (f z)) (hf_cd.differentiable one_ne_zero z)
    rw [h0, hfg w, hf_bel z] at hch
    have hconj_ne : conj (planarWirtingerDeriv f z) ≠ 0 := by simp [hdf_ne z]
    change planarWirtingerDerivBar g w =
      -(μ z * planarWirtingerDeriv f z / conj (planarWirtingerDeriv f z)) *
        planarWirtingerDeriv g w
    field_simp [hconj_ne]
    linear_combination -hch
  -- Show `g = principalBeltramiMap` of `ν` via `eq_zero_of_compactBeltrami_vanishing`.
  set g₀ : ℂ → ℂ := principalBeltramiMap hp2 hk hν_cont.aestronglyMeasurable
    hν_cpt (ae_of_all _ hν_k) hcontr
  have hg₀_cont : Continuous g₀ :=
    continuous_principalBeltramiMap hp2 hk hν_cont.aestronglyMeasurable
      hν_cpt (ae_of_all _ hν_k) hcontr
  set u : ℂ → ℂ := fun w ↦ g w - g₀ w
  have hu_cont : Continuous u := hg_cd.continuous.sub hg₀_cont
  have hu_acl : IsACLOn Set.univ u := by
    have hg_acl : IsACLOn Set.univ g := isACLOn_of_contDiffOn hg_cd.contDiffOn
    have hg₀_acl : IsACLOn Set.univ g₀ :=
      isACLOn_principalBeltramiMap hp2 hk hν_cont.aestronglyMeasurable
        hν_cpt (ae_of_all _ hν_k) hcontr
    have hng₀_acl : IsACLOn Set.univ (fun w ↦ -g₀ w) :=
      isACLOn_comp_left_contDiffOn hg₀_acl hg₀_cont.continuousOn (mapsTo_univ _ _)
        contDiff_neg.contDiffOn isOpen_univ
    have hadd := hg_acl.add hng₀_acl
    exact hadd.congr fun w _ ↦ (sub_eq_add_neg (g w) (g₀ w)).symm
  have hu_diff : ∀ᵐ w : ℂ ∂volume, DifferentiableAt ℝ u w := by
    filter_upwards [ae_hasFDerivAt_principalBeltramiMap hp2 hk hν_cont.aestronglyMeasurable
      hν_cpt (ae_of_all _ hν_k) hcontr] with w hw
    exact (hg_cd.differentiable one_ne_zero w).sub hw.differentiableAt
  have hu_l2loc : LocallyIntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ u w‖ ^ 2) Set.univ volume := by
    rw [locallyIntegrableOn_univ]
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hK_g : IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ g w‖ ^ 2) K volume :=
      (((hg_cd.continuous_fderiv one_ne_zero).norm).pow 2).continuousOn.integrableOn_compact hK
    have hK_g₀ : IntegrableOn (fun w : ℂ ↦ ‖fderiv ℝ g₀ w‖ ^ 2) K volume :=
      (locallyIntegrableOn_norm_fderiv_sq_principalBeltramiMap hp2 hk
        hν_cont.aestronglyMeasurable hν_cpt (ae_of_all _ hν_k) hcontr).integrableOn_compact_subset
        (subset_univ K) hK
    have hdom : IntegrableOn (fun w : ℂ ↦ 2 * ‖fderiv ℝ g w‖ ^ 2 + 2 * ‖fderiv ℝ g₀ w‖ ^ 2)
        K volume := (hK_g.const_mul 2).add (hK_g₀.const_mul 2)
    have hmeas : AEStronglyMeasurable (fun w : ℂ ↦ ‖fderiv ℝ u w‖ ^ 2) (volume.restrict K) :=
      ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae (ae_hasFDerivAt_principalBeltramiMap hp2 hk
      hν_cont.aestronglyMeasurable hν_cpt (ae_of_all _ hν_k) hcontr)] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hfd_u : fderiv ℝ u w = fderiv ℝ g w - fderiv ℝ g₀ w :=
      ((hg_cd.differentiable one_ne_zero w).hasFDerivAt.sub hw).fderiv.trans
        (by rw [hw.fderiv])
    rw [hfd_u]
    have htri : ‖fderiv ℝ g w - fderiv ℝ g₀ w‖ ≤ ‖fderiv ℝ g w‖ + ‖fderiv ℝ g₀ w‖ :=
      norm_sub_le _ _
    have hsq : ‖fderiv ℝ g w - fderiv ℝ g₀ w‖ ^ 2 ≤ (‖fderiv ℝ g w‖ + ‖fderiv ℝ g₀ w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖fderiv ℝ g w‖ - ‖fderiv ℝ g₀ w‖)]
  have hu_bel : ∀ᵐ w : ℂ ∂volume,
      planarWirtingerDerivBar u w = ν w * planarWirtingerDeriv u w := by
    filter_upwards [ae_hasFDerivAt_principalBeltramiMap hp2 hk hν_cont.aestronglyMeasurable
        hν_cpt (ae_of_all _ hν_k) hcontr,
      ae_beltrami_principalBeltramiMap hp2 hk hν_cont.aestronglyMeasurable
        hν_cpt (ae_of_all _ hν_k) hcontr] with w hw hbel₀
    have hfd_u : fderiv ℝ u w = fderiv ℝ g w - fderiv ℝ g₀ w :=
      ((hg_cd.differentiable one_ne_zero w).hasFDerivAt.sub hw).fderiv.trans
        (by rw [hw.fderiv])
    have hd_u : planarWirtingerDeriv u w =
        planarWirtingerDeriv g w - planarWirtingerDeriv g₀ w := by
      simp only [planarWirtingerDeriv_eq_fderiv, hfd_u, sub_apply]; ring
    have hdb_u : planarWirtingerDerivBar u w =
        planarWirtingerDerivBar g w - planarWirtingerDerivBar g₀ w := by
      simp only [planarWirtingerDerivBar_eq_fderiv, hfd_u, sub_apply]; ring
    rw [hd_u, hdb_u, hg_bel w, hbel₀]
    ring
  have hu_hol : DifferentiableOn ℂ u (tsupport ν)ᶜ := by
    have hg_hol : DifferentiableOn ℂ g (tsupport ν)ᶜ := fun w hw ↦ by
      have hν0 : ν w = 0 := notMem_tsupport_iff_eventuallyEq.mp hw |>.self_of_nhds
      have hbar0 : TauCeti.conjWirtingerDeriv g w 1 = 0 := by
        change planarWirtingerDerivBar g w = 0
        rw [hg_bel w, hν0, zero_mul]
      exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
        (hg_cd.differentiable one_ne_zero w)).mpr hbar0).differentiableWithinAt
    exact hg_hol.sub (differentiableOn_principalBeltramiMap_compl_tsupport hp2 hk
      hν_cont.aestronglyMeasurable hν_cpt (ae_of_all _ hν_k) hcontr)
  have hu_lim : Tendsto u (cocompact ℂ) (𝓝 0) := by
    have hg_lim : Tendsto (fun w ↦ g w - w) (cocompact ℂ) (𝓝 0) := by
      have hf_lim :=
        tendsto_principalBeltramiMap_sub_id_cocompact hp2 hk hμm hμc (ae_of_all _ hμk) hcontr
      have hg_cocomp : Tendsto g (cocompact ℂ) (cocompact ℂ) :=
        e.symm.map_cocompact.le
      have hcomp := (hf_lim.comp hg_cocomp).neg
      rw [neg_zero] at hcomp
      refine hcomp.congr fun w ↦ ?_
      change -(f (g w) - g w) = g w - w
      rw [hfg w]
      ring
    have hg₀_lim := tendsto_principalBeltramiMap_sub_id_cocompact hp2 hk
      hν_cont.aestronglyMeasurable hν_cpt (ae_of_all _ hν_k) hcontr
    have hsub := hg_lim.sub hg₀_lim
    rw [sub_self] at hsub
    refine hsub.congr fun w ↦ ?_
    change (g w - w) - (g₀ w - w) = g w - g₀ w
    ring
  have hu_zero : ∀ w, u w = 0 :=
    eq_zero_of_compactBeltrami_vanishing ⟨hk, hk1⟩ hν_cpt (ae_of_all _ hν_k)
      hu_cont hu_acl hu_diff hu_l2loc hu_bel hu_hol hu_lim
  have hg_eq : g = g₀ := funext fun w ↦ sub_eq_zero.mp (hu_zero w)
  obtain ⟨h1, h2, h3⟩ := hinv hν_cont.aestronglyMeasurable hν_cpt hν_supp (ae_of_all _ hν_k)
  refine ⟨e, he_coe, hg_cd, ?_, ?_, ?_⟩
  · intro w; change ‖g w - w‖ ≤ C₀; rw [hg_eq]; exact h1 w
  · intro x y; change ‖g x - g y‖ ≤ _; rw [hg_eq]; exact h2 x y
  · change eLpNorm (fderiv ℝ (fun z ↦ g z - z)) (p : ℝ≥0∞) volume ≤ ENNReal.ofReal C_D
    rw [hg_eq]
    have hmem := memLp_fderiv_principalBeltramiMap_sub_id hp2 hk
      hν_cont.aestronglyMeasurable hν_cpt (ae_of_all _ hν_k) hcontr
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal h3

end Complex
