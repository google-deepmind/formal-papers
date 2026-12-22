module

public import PaperLib.Analysis.Sobolev.SharpStability.NonlinearExcess
public import PaperLib.Analysis.Sobolev.SharpStability.OrthogonalProjection

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Finite-Codimension Flat-Origin Density and Weighted Coercivity in `D^{1,p}_0(ℝⁿ)`

This module establishes the finite-codimension punctured test-function (`flatOriginSubmodule`)
density and orthogonality-correction infrastructure on `EuclideanSpace ℝ (Fin n)` (`1 < p < n`,
`2 < sobolevConjugate n p`), continuity of `TauCeti.talentiLinMass` on `L^{p*}(ℝⁿ)`, and the
`D^{1,p}_0` extension of the linearized `p`-Laplace spectral gap for `2 ≤ p < n`.

## Main declarations

* `TauCeti.exists_mem_inf_ker_norm_sub_lt_of_dense`:
  norm-dense approximation inside `S ∩ ker L` for any continuous linear map `L` into a
  finite-dimensional space.
* `TauCeti.talentiOrthogonalityLpCLM`, `TauCeti.talentiOrthogonalityLpCLM_apply_eq_zero_iff`:
  continuous linear map packaging the `(n + 2)` Talenti orthogonality pairings on `L^{p*}(ℝⁿ)`.
* `TauCeti.flatOriginSubmodule`, `TauCeti.exists_flatOrigin_orthogonality_corrector`,
  `TauCeti.dense_range_flatOriginToD1p0ₗ`:
  `C_c^1(ℝⁿ)` functions flat near `0`, bounded finite-dimensional orthogonality right-inverse, and
  norm density in `D^{1,p}_0(ℝⁿ)`.
* `TauCeti.tendsto_talentiLinMass_of_tendsto_Lp`:
  continuity of `talentiLinMass` along `L^{p*}(ℝⁿ)`-convergent sequences (`2 < p*`).
* `TauCeti.talenti_secondVar_spectral_gap_d1p0_of_two_le`:
  `D^{1,p}_0(ℝⁿ)` second-variation spectral gap for `2 ≤ p < n`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 3. Finite-codimension test-function density, Fatou LSC, and `D^{1,p}_0` coercivity -/

section DensitySpectralGap

/-- Any continuous linear map `L : X →L[ℝ] Y` into a finite-dimensional normed space restricts to a
dense subspace of `ker L`: if `S` is a dense linear subspace of `X`, then every `x ∈ ker L` can be
approximated arbitrarily closely in norm by elements of `S ∩ ker L`. -/
theorem exists_mem_inf_ker_norm_sub_lt_of_dense {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {S : Submodule ℝ X} (hS : Dense (S : Set X)) (L : X →L[ℝ] Y)
    {x : X} (hx : L x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S, L y = 0 ∧ ‖y - x‖ < ε := by
  let R : Submodule ℝ Y := LinearMap.range L.toLinearMap
  let L_R : X →L[ℝ] R := L.codRestrict R fun z ↦ LinearMap.mem_range_self _ z
  have hL_R_surj : Function.Surjective L_R := by
    rintro ⟨_, ⟨z, rfl⟩⟩
    exact ⟨z, rfl⟩
  let S_R : Submodule ℝ R := S.map L_R.toLinearMap
  have hS_R_dense : Dense (S_R : Set R) := by
    change Dense (L_R '' (S : Set X))
    exact hL_R_surj.denseRange.dense_image L_R.continuous hS
  have hS_R_eq_top : S_R = ⊤ := by
    apply SetLike.ext'
    rw [← S_R.isClosed_of_finiteDimensional.closure_eq]
    exact hS_R_dense.closure_eq
  have hL_S_surj : Function.Surjective (L_R.toLinearMap.comp S.subtype) := fun r ↦ by
    have hr : r ∈ S_R := by rw [hS_R_eq_top]; trivial
    obtain ⟨z, hzS, rfl⟩ := Submodule.mem_map.mp hr
    exact ⟨⟨z, hzS⟩, rfl⟩
  obtain ⟨g₀, hg₀⟩ := (L_R.toLinearMap.comp S.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hL_S_surj)
  let g : R →L[ℝ] X := (S.subtype.comp g₀).toContinuousLinearMap
  have hg_mem_S : ∀ r : R, g r ∈ S := fun r ↦ (g₀ r).property
  have hL_g : ∀ r : R, L_R (g r) = r := fun r ↦ LinearMap.congr_fun hg₀ r
  let P : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - g.comp L_R
  have hPx : P x = x := by
    have hLRx : L_R x = 0 := Subtype.ext hx
    simp [P, hLRx]
  have hP_pos : 0 < ‖P‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg P) one_pos
  obtain ⟨z, hz_dist, hzS⟩ := Metric.dense_iff.mp hS x (ε / (‖P‖ + 1)) (div_pos hε hP_pos)
  refine ⟨P z, S.sub_mem hzS (hg_mem_S (L_R z)), ?_, ?_⟩
  · have h1 : L_R (P z) = 0 := by simp [P, hL_g]
    exact congrArg Subtype.val h1
  · rw [← hPx, ← map_sub]
    rw [mem_ball, dist_eq_norm] at hz_dist
    calc ‖P (z - x)‖ ≤ ‖P‖ * ‖z - x‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (ε / (‖P‖ + 1)) := mul_le_mul_of_nonneg_left hz_dist.le (norm_nonneg P)
      _ < (‖P‖ + 1) * (ε / (‖P‖ + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one ‖P‖) (div_pos hε hP_pos)
      _ = ε := mul_div_cancel₀ ε hP_pos.ne'

/-- Continuous linear map packaging the `(n + 2)` weighted `L²(V^{p*-2})` orthogonality pairings on
`L^{p*}(ℝⁿ)` (`1 < p < n`, `2 < sobolevConjugate n p`). -/
def talentiOrthogonalityLpCLM (n : ℕ) (p : ℝ) (hp : 1 < p) (hpn : p < n)
    (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p))] :
    Lp ℝ (ENNReal.ofReal (sobolevConjugate n p))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ × ℝ × (Fin n → ℝ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let qsE := ENNReal.ofReal (sobolevConjugate n p / (sobolevConjugate n p - 1))
  have hps1 : 1 < sobolevConjugate n p := by linarith
  have hps0 : 0 < sobolevConjugate n p := zero_lt_one.trans hps1
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  have hqs_fact : Fact ((1 : ℝ≥0∞) ≤ qsE) :=
    ⟨by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hps_sub).mpr (by linarith))⟩
  have hconj : qsE.HolderConjugate psE := (holderConjugate_ofReal_div_sub_one hps1).symm
  have hmode_memLp : ∀ (M : E → ℝ), Continuous M →
      (∃ K_M, ∀ y, |M y| ≤ K_M * talentiProfile p y) →
      MemLp (fun y : E ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) * M y) qsE volume := by
    intro M hMc ⟨K_M, hKM⟩
    have hq_pos : 0 < sobolevConjugate n p / (sobolevConjugate n p - 1) := div_pos hps0 hps_sub
    have hK_nn : 0 ≤ K_M := by
      have := hKM 0; have hV0 := talentiProfile_pos hp hpn (0 : E)
      nlinarith [abs_nonneg (M 0)]
    have hmeas : AEStronglyMeasurable
        (fun y : E ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) * M y) volume :=
      (((contDiff_talentiProfile hp).continuous.rpow_const fun _ ↦
        Or.inr (sub_nonneg.mpr hps2.le)).mul hMc).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
    refine ((integrable_talentiProfile_rpow_sobolevConjugate hp hpn).const_mul
      (K_M ^ (sobolevConjugate n p / (sobolevConjugate n p - 1)))).mono'
      (hmeas.norm.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hV_pos := talentiProfile_pos hp hpn y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hV_pos.le _)]
    have hle : talentiProfile p y ^ (sobolevConjugate n p - 2) * |M y| ≤
        K_M * talentiProfile p y ^ (sobolevConjugate n p - 1) := by
      calc talentiProfile p y ^ (sobolevConjugate n p - 2) * |M y|
          ≤ talentiProfile p y ^ (sobolevConjugate n p - 2) * (K_M * talentiProfile p y) :=
            mul_le_mul_of_nonneg_left (hKM y) (Real.rpow_nonneg hV_pos.le _)
        _ = K_M * (talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiProfile p y) := by ring
        _ = K_M * talentiProfile p y ^ (sobolevConjugate n p - 1) := by
            rw [← Real.rpow_add_one hV_pos.ne']; congr 2; ring
    calc (talentiProfile p y ^ (sobolevConjugate n p - 2) * |M y|) ^
            (sobolevConjugate n p / (sobolevConjugate n p - 1))
        ≤ (K_M * talentiProfile p y ^ (sobolevConjugate n p - 1)) ^
            (sobolevConjugate n p / (sobolevConjugate n p - 1)) :=
          Real.rpow_le_rpow (by positivity) hle hq_pos.le
      _ = K_M ^ (sobolevConjugate n p / (sobolevConjugate n p - 1)) *
            talentiProfile p y ^ sobolevConjugate n p := by
          rw [Real.mul_rpow hK_nn (Real.rpow_nonneg hV_pos.le _),
            ← Real.rpow_mul hV_pos.le, mul_div_cancel₀ _ hps_sub.ne']
  have hamp_c : Continuous (talentiAmpMode (n := n) p) := (contDiff_talentiProfile hp).continuous
  have hdil_c : Continuous (talentiDilMode (n := n) p) := by
    have hV' : Continuous (fun y : E ↦ talentiRadialDeriv n p ‖y‖) := by
      have : (fun y : E ↦ talentiRadialDeriv n p ‖y‖) =
          fun y ↦ -‖gradient (talentiProfile p) y‖ := by
        ext y; rw [norm_gradient_talentiProfile hp hpn y]
        by_cases hy : y = 0
        · simp [hy, talentiRadialDeriv_zero n hp]
        · rw [abs_of_neg (talentiRadialDeriv_neg hp hpn (norm_pos_iff.mpr hy)), neg_neg]
      rw [this]
      exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)).norm.neg
    rw [show (talentiDilMode (n := n) p) = fun y ↦
      (((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * talentiRadialDeriv n p ‖y‖ from
      funext (talentiDilMode_def p)]
    exact (continuous_const.mul hamp_c).add (continuous_norm.mul hV')
  have htr_c (i : Fin n) : Continuous (talentiTransMode (n := n) p i) := by
    rw [show (talentiTransMode (n := n) p i) = fun y : E ↦
        -⟪gradient (talentiProfile p) y, EuclideanSpace.single i 1⟫ from
      funext (talentiTransMode_eq_neg_inner_gradient hp i)]
    exact (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)).inner continuous_const).neg
  let B_mul := ContinuousLinearMap.mul ℝ ℝ
  let lamp : Lp ℝ psE volume →L[ℝ] ℝ :=
    B_mul.lpPairing volume qsE psE
      ((hmode_memLp (talentiAmpMode p) hamp_c
        ⟨1, fun y ↦ by
          rw [talentiAmpMode_def, abs_of_nonneg (talentiProfile_nonneg hp hpn y), one_mul]⟩).toLp _)
  let ldil : Lp ℝ psE volume →L[ℝ] ℝ :=
    B_mul.lpPairing volume qsE psE
      ((hmode_memLp (talentiDilMode p) hdil_c
        ⟨_, abs_talentiDilMode_le_mul_talentiProfile hp hpn⟩).toLp _)
  let ltrans (i : Fin n) : Lp ℝ psE volume →L[ℝ] ℝ :=
    B_mul.lpPairing volume qsE psE
      ((hmode_memLp (talentiTransMode p i) (htr_c i)
        ⟨_, abs_talentiTransMode_le_mul_talentiProfile hp hpn i⟩).toLp _)
  exact lamp.prod (ldil.prod (ContinuousLinearMap.pi ltrans))

/-- Characterization of the kernel of `talentiOrthogonalityLpCLM` by vanishing of the `(n + 2)`
weighted `L²(V^{p*-2})` orthogonality integrals. -/
theorem talentiOrthogonalityLpCLM_apply_eq_zero_iff {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p))]
    (f : Lp ℝ (ENNReal.ofReal (sobolevConjugate n p))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    talentiOrthogonalityLpCLM n p hp hpn hps2 f = 0 ↔
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * f y = 0) ∧
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * f y = 0) ∧
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * f y = 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hps1 : 1 < sobolevConjugate n p := by linarith
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let qsE := ENNReal.ofReal (sobolevConjugate n p / (sobolevConjugate n p - 1))
  have hqs_fact : Fact ((1 : ℝ≥0∞) ≤ qsE) :=
    ⟨by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hps_sub).mpr (by linarith))⟩
  have hconj : qsE.HolderConjugate psE := (holderConjugate_ofReal_div_sub_one hps1).symm
  have hpair_eq (M : E → ℝ) (hm : MemLp (fun y ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) *
      M y) qsE volume) :
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume qsE psE (hm.toLp _) f =
      ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) * M y * f y := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [ContinuousLinearMap.mul_apply', hy]
  unfold talentiOrthogonalityLpCLM
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, Prod.mk_eq_zero,
    funext_iff, Pi.zero_apply]
  refine and_congr (by rw [hpair_eq]) (and_congr (by rw [hpair_eq]) (forall_congr' fun i ↦ ?_))
  rw [hpair_eq]

/-- Linear subspace of `C_c^1(ℝⁿ)` functions whose gradient vanishes on a ball around `0`.
Every function in this subspace has integrable `|V'(‖y‖)|^{p-2} ‖∇φ(y)‖²` for ALL `1 < p < n`. -/
@[expose] def flatOriginSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    ∃ δ > 0, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, gradient φ y = 0}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, 1, one_pos, fun y _ ↦ by
    simp [_root_.gradient]⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    obtain ⟨hc₁, hs₁, δ₁, hδ₁, hg₁⟩ := h₁
    obtain ⟨hc₂, hs₂, δ₂, hδ₂, hg₂⟩ := h₂
    refine ⟨hc₁.add hc₂, hs₁.add hs₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
    have hd₁ : DifferentiableAt ℝ φ₁ y := hc₁.differentiable one_ne_zero y
    have hd₂ : DifferentiableAt ℝ φ₂ y := hc₂.differentiable one_ne_zero y
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, fderiv_add hd₁ hd₂,
      ← toDual_gradient, ← toDual_gradient,
      hg₁ y (ball_subset_ball (min_le_left _ _) hy),
      hg₂ y (ball_subset_ball (min_le_right _ _) hy), map_zero, add_zero]
  smul_mem' c {φ} hφ := by
    obtain ⟨hc, hs, δ, hδ, hg⟩ := hφ
    refine ⟨contDiff_const.smul hc, hs.smul_left, δ, hδ, fun y hy ↦ ?_⟩
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, fderiv_const_smul (hc.differentiable one_ne_zero y), ← toDual_gradient,
      hg y hy, map_zero, smul_zero]

/-- Membership characterization for `TauCeti.flatOriginSubmodule`. -/
@[simp] theorem mem_flatOriginSubmodule_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} :
    φ ∈ flatOriginSubmodule n ↔
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
        ∃ δ > 0, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, gradient φ y = 0 := Iff.rfl

/-- Every `φ ∈ flatOriginSubmodule n` has integrable `|V'(‖y‖)|^{p-2} ‖∇φ(y)‖²` (`1 < p < n`). -/
theorem integrable_weighted_grad_sq_of_mem_flatOriginSubmodule {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : φ ∈ flatOriginSubmodule n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient φ y‖ ^ 2) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hc, hs, δ, hδ, hg₀⟩ := hφ
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hc.continuous_fderiv one_ne_zero)
  have hgrad_supp : HasCompactSupport (gradient φ) :=
    HasCompactSupport.of_support_subset_isCompact hs fun y hy ↦ by
      by_contra hnot
      have heq : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      exact hy (by simp [_root_.gradient, heq.fderiv_eq])
  obtain ⟨R, hR⟩ := hgrad_supp.isBounded.subset_ball (0 : E)
  let R₁ : ℝ := max R (δ + 1)
  let K : Set E := closedBall (0 : E) R₁ \ ball (0 : E) δ
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 R₁).diff isOpen_ball
  have hzero_out : ∀ y ∉ K,
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient φ y‖ ^ 2 = 0 := fun y hy ↦ by
    by_cases hyδ : y ∈ ball (0 : E) δ
    · simp [hg₀ y hyδ]
    · have hyR₁ : y ∉ closedBall (0 : E) R₁ := fun h ↦ hy ⟨h, hyδ⟩
      have hy_not_supp : gradient φ y = 0 := by
        by_contra hne
        exact hyR₁ (ball_subset_closedBall
          (ball_subset_ball (le_max_left R (δ + 1)) (hR (subset_tsupport _ hne))))
      simp [hy_not_supp]
  have hcontOn : ContinuousOn
      (fun y : E ↦ |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient φ y‖ ^ 2) K := by
    refine (((continuousOn_talentiRadialDeriv n p).abs.rpow_const fun r hr ↦
      Or.inl (abs_talentiRadialDeriv_pos hp hpn hr).ne').comp
      continuous_norm.continuousOn fun y hy ↦ ?_).mul (hgrad_cont.norm.pow 2).continuousOn
    have hnot : y ∉ ball (0 : E) δ := hy.2
    rw [mem_ball_zero_iff, not_lt] at hnot
    exact hδ.trans_le hnot
  rw [← integrableOn_univ]
  have huniv : (univ : Set E) = K ∪ Kᶜ := (union_compl_self K).symm
  rw [huniv]
  refine IntegrableOn.union (hcontOn.integrableOn_compact hK_cpt) ?_
  exact integrableOn_zero.congr_fun (fun y hy ↦ (hzero_out y hy).symm)
    hK_cpt.isClosed.measurableSet.compl

/-- Bounded finite-dimensional linear right-inverse in `flatOriginSubmodule n` for the range of
`talentiOrthogonalityLpCLM` on `flatOriginSubmodule n`. -/
theorem exists_flatOrigin_orthogonality_corrector {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p))] :
    let E := EuclideanSpace ℝ (Fin n)
    let psE := ENNReal.ofReal (sobolevConjugate n p)
    let L := talentiOrthogonalityLpCLM n p hp hpn hps2
    ∃ (R₀ : Submodule ℝ (ℝ × ℝ × (Fin n → ℝ)))
      (G : R₀ →ₗ[ℝ] flatOriginSubmodule n) (C_G : ℝ),
      0 ≤ C_G ∧
      (∀ φ : flatOriginSubmodule n,
        L ((φ.property.1.continuous.memLp_of_hasCompactSupport (μ := volume) (p :=
            psE) φ.property.2.1).toLp
          φ.val) ∈ R₀) ∧
      (∀ z : R₀,
        L (((G z).property.1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := psE)
          (G z).property.2.1).toLp (G z).val) = z.val) ∧
      (∀ z : R₀,
        ‖((G z).property.1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := psE)
          (G z).property.2.1).toLp (G z).val‖ ≤ C_G * ‖z‖) ∧
      (∀ z : R₀, ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient (G z).val y‖ ^ 2 ≤
        C_G * ‖z‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let Y := ℝ × ℝ × (Fin n → ℝ)
  let L := talentiOrthogonalityLpCLM n p hp hpn hps2
  have hmemLp (φ : flatOriginSubmodule n) : MemLp φ.val psE volume :=
    φ.property.1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := psE) φ.property.2.1
  let ιLp : flatOriginSubmodule n →ₗ[ℝ] Lp ℝ psE volume :=
    { toFun := fun φ ↦ (hmemLp φ).toLp φ.val
      map_add' := fun φ₁ φ₂ ↦ by
        apply Lp.ext
        filter_upwards [(hmemLp (φ₁ + φ₂)).coeFn_toLp,
          Lp.coeFn_add ((hmemLp φ₁).toLp φ₁.val) ((hmemLp φ₂).toLp φ₂.val),
          (hmemLp φ₁).coeFn_toLp, (hmemLp φ₂).coeFn_toLp] with y h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
      map_smul' := fun c φ ↦ by
        apply Lp.ext
        filter_upwards [(hmemLp (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c ((hmemLp φ).toLp φ.val), (hmemLp φ).coeFn_toLp] with y hc hsm h1
        simp only [RingHom.id_apply]
        rw [hc, hsm, Pi.smul_apply, h1]; rfl }
  let Λ : flatOriginSubmodule n →ₗ[ℝ] Y := L.toLinearMap.comp ιLp
  let R₀ : Submodule ℝ Y := LinearMap.range Λ
  let Λ_R : flatOriginSubmodule n →ₗ[ℝ] R₀ := Λ.codRestrict R₀ fun φ ↦ LinearMap.mem_range_self Λ φ
  have hsurj : LinearMap.range Λ_R = ⊤ :=
    LinearMap.range_eq_top.mpr fun ⟨y, φ, hφ⟩ ↦ ⟨φ, Subtype.ext hφ⟩
  obtain ⟨G, hG⟩ := Λ_R.exists_rightInverse_of_surjective hsurj
  -- Bound both norms on `R₀` using the continuous coordinate functionals of `Module.finBasis`.
  let b := Module.finBasis ℝ R₀
  let m := Module.finrank ℝ R₀
  let coordL (i : Fin m) : R₀ →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let C_lp : ℝ := ∑ i : Fin m, ‖coordL i‖ * ‖ιLp (G (b i))‖
  let C_en : ℝ := (m : ℝ) * ∑ i : Fin m, ‖coordL i‖ ^ 2 *
    ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient (G (b i)).val y‖ ^ 2
  let C_G : ℝ := max C_lp C_en
  have hC_lp_nn : 0 ≤ C_lp := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨R₀, G, C_G, le_trans hC_lp_nn (le_max_left _ _),
    fun φ ↦ LinearMap.mem_range_self Λ φ,
    fun z ↦ congrArg Subtype.val (LinearMap.congr_fun hG z),
    fun z ↦ ?_, fun z ↦ ?_⟩
  · have hz_eq : ιLp (G z) = ∑ i : Fin m, (coordL i z) • ιLp (G (b i)) := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul]; rfl
    change ‖ιLp (G z)‖ ≤ C_G * ‖z‖
    rw [hz_eq]
    calc ‖∑ i : Fin m, (coordL i z) • ιLp (G (b i))‖
        ≤ ∑ i : Fin m, ‖(coordL i z) • ιLp (G (b i))‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, |coordL i z| * ‖ιLp (G (b i))‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin m, (‖coordL i‖ * ‖z‖) * ‖ιLp (G (b i))‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          simpa only [Real.norm_eq_abs] using (coordL i).le_opNorm z
      _ = C_lp * ‖z‖ := by
          dsimp only [C_lp]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C_G * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
  · have hz_eq : G z = ∑ i : Fin m, (coordL i z) • G (b i) := by
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
    have hgrad_sum : ∀ y : E, gradient (G z).val y =
        ∑ i : Fin m, (coordL i z) • gradient (G (b i)).val y := by
      intro y
      rw [hz_eq]
      have hval : (∑ i : Fin m, (coordL i z) • G (b i)).val =
          fun x ↦ ∑ i : Fin m, (coordL i z) * (G (b i)).val x := by
        ext x; simp
      rw [hval]
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient, fderiv_fun_sum fun i _ ↦
        (contDiff_const.mul (G (b i)).property.1).differentiable one_ne_zero y, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_const_mul ((G
          (b i)).property.1.differentiable one_ne_zero y), map_smul, toDual_gradient]
    have hcs_fin : ∀ (u : Fin m → ℝ), (∑ i : Fin m, u i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, u i ^ 2 := by
      intro u
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ ↦ (1 : ℝ)) u
      simpa using h
    have hpt : ∀ y : E, ‖gradient (G z).val y‖ ^ 2 ≤
        (m : ℝ) * ∑ i : Fin m, (coordL i z) ^ 2 * ‖gradient (G (b i)).val y‖ ^ 2 := fun y ↦ by
      rw [hgrad_sum y]
      calc ‖∑ i : Fin m, (coordL i z) • gradient (G (b i)).val y‖ ^ 2
          ≤ (∑ i : Fin m, ‖(coordL i z) • gradient (G (b i)).val y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (m : ℝ) * ∑ i : Fin m, ‖(coordL i z) • gradient (G (b i)).val y‖ ^ 2 :=
            hcs_fin _
        _ = (m : ℝ) * ∑ i : Fin m, (coordL i z) ^ 2 * ‖gradient (G (b i)).val y‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hint_z := integrable_weighted_grad_sq_of_mem_flatOriginSubmodule hp hpn (G z).property
    have hint_i (i : Fin m) :=
      integrable_weighted_grad_sq_of_mem_flatOriginSubmodule hp hpn (G (b i)).property
    have heq_fn : (fun y : E ↦ |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ((m : ℝ) * ∑ i : Fin m, (coordL i z) ^ 2 * ‖gradient (G (b i)).val y‖ ^ 2)) =
        fun y : E ↦ ∑ i : Fin m, ((m : ℝ) * (coordL i z) ^ 2) *
          (|talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient (G (b i)).val y‖ ^ 2) := by
      ext y; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_rhs : Integrable (fun y : E ↦ |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ((m : ℝ) * ∑ i : Fin m, (coordL i z) ^ 2 * ‖gradient (G (b i)).val y‖ ^ 2)) volume := by
      rw [heq_fn]
      exact integrable_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦ (hint_i i).const_mul _
    calc ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient (G z).val y‖ ^ 2
        ≤ ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
            ((m : ℝ) * ∑ i : Fin m, (coordL i z) ^ 2 * ‖gradient (G (b i)).val y‖ ^ 2) :=
          integral_mono hint_z hint_rhs fun y ↦
            mul_le_mul_of_nonneg_left (hpt y) (Real.rpow_nonneg (abs_nonneg _) _)
      _ = ∑ i : Fin m, ((m : ℝ) * (coordL i z) ^ 2) *
            ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient (G (b i)).val y‖ ^ 2 := by
          rw [heq_fn, integral_finsetSum (Finset.univ : Finset (Fin m))
            fun i _ ↦ (hint_i i).const_mul _]
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
      _ ≤ ∑ i : Fin m, ((m : ℝ) * (‖coordL i‖ * ‖z‖) ^ 2) *
            ∫ y : E, |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient (G (b i)).val y‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
            (integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
          rw [← sq_abs (coordL i z)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by simpa only [Real.norm_eq_abs] using (coordL i).le_opNorm z) 2
      _ = C_en * ‖z‖ ^ 2 := by
          dsimp only [C_en]; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ C_G * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Canonical `D^{1,p}_0(ℝⁿ)` lift of any `C_c^1(ℝⁿ)` function (`1 < p < n`). -/
theorem exists_d1p0_of_contDiff_hasCompactSupport {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c1 : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) :
    ∃ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp)
        hpn) u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] g ∧
      (u : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) =ᵐ[volume] gradient g := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_eq : nu = volume := Measure.restrict_univ
  have hgrad_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_c1.continuous_fderiv one_ne_zero)
  have hgrad_supp : HasCompactSupport (gradient g) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp fun y hy ↦ by
      by_contra hnot
      have heq : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      exact hy (by simp [_root_.gradient, heq.fderiv_eq])
  have hg_mem : MemLp g (ENNReal.ofReal (sobolevConjugate n p)) nu := by
    rw [hnu_eq]; exact hg_c1.continuous.memLp_of_hasCompactSupport hg_supp
  have hgrad_mem : MemLp (gradient g) (ENNReal.ofReal p) nu := by
    rw [hnu_eq]; exact hgrad_cont.memLp_of_hasCompactSupport hgrad_supp
  have hex (k : ℕ) := exists_testFunction_approx_of_contDiff_hasCompactSupport hp hpn hg_c1 hg_supp
    (ε := ENNReal.ofReal (1 / ((k : ℝ) + 1))) (ENNReal.ofReal_pos.mpr (by positivity))
  choose phi hphi_val hphi_grad using hex
  have hinv_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hval_lim : Tendsto (fun k ↦ eLpNorm ((phi k : E → ℝ) - g)
      (ENNReal.ofReal (sobolevConjugate n p)) nu) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun _ ↦ zero_le) fun k ↦ by rw [hnu_eq]; exact (hphi_val k).le
  have hgrad_lim : Tendsto (fun k ↦ eLpNorm (∇ (phi k : E → ℝ) - gradient g)
      (ENNReal.ofReal p) nu) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun _ ↦ zero_le) fun k ↦ by rw [hnu_eq]; exact (hphi_grad k).le
  obtain ⟨u, hu_val, hu_grad⟩ := D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
    ENNReal.ofReal_ne_top (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
    hg_mem hgrad_mem phi hval_lim hgrad_lim
  exact ⟨u,
    ae_restrict_iff' MeasurableSet.univ |>.mp hu_val |>.mono fun _ h ↦ h trivial,
    ae_restrict_iff' MeasurableSet.univ |>.mp hu_grad |>.mono fun _ h ↦ h trivial⟩

/-- Linear embedding of `flatOriginSubmodule n` into `D^{1,p}_0(ℝⁿ)` (`1 < p < n`). -/
def flatOriginToD1p0ₗ {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    flatOriginSubmodule n →ₗ[ℝ]
      D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) where
  toFun φ := (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ.property.1 φ.property.2.1).choose
  map_add' φ₁ φ₂ := by
    let E := EuclideanSpace ℝ (Fin n)
    let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
    have hnu_eq : nu = volume := Measure.restrict_univ
    let u₁ := (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ₁.property.1
        φ₁.property.2.1).choose
    let u₂ := (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ₂.property.1
        φ₂.property.2.1).choose
    let u₁₂ := (exists_d1p0_of_contDiff_hasCompactSupport hp hpn (φ₁ + φ₂).property.1
      (φ₁ + φ₂).property.2.1).choose
    have h₁ : (u₁ : Lp E (ENNReal.ofReal p) nu) =ᵐ[nu] gradient φ₁.val := by
      rw [hnu_eq]
      exact (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ₁.property.1
          φ₁.property.2.1).choose_spec.2
    have h₂ : (u₂ : Lp E (ENNReal.ofReal p) nu) =ᵐ[nu] gradient φ₂.val := by
      rw [hnu_eq]
      exact (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ₂.property.1
          φ₂.property.2.1).choose_spec.2
    have h₁₂ : (u₁₂ : Lp E (ENNReal.ofReal p) nu) =ᵐ[nu] gradient (φ₁ + φ₂).val := by
      rw [hnu_eq]
      exact (exists_d1p0_of_contDiff_hasCompactSupport hp hpn (φ₁ + φ₂).property.1
        (φ₁ + φ₂).property.2.1).choose_spec.2
    apply Subtype.ext; apply Lp.ext
    filter_upwards [h₁₂, Lp.coeFn_add (u₁ : Lp E (ENNReal.ofReal p) nu) u₂, h₁, h₂]
      with y hy12 hadd hy1 hy2
    change u₁₂.val y = (u₁.val + u₂.val : Lp E (ENNReal.ofReal p) nu) y
    rw [hy12, hadd, Pi.add_apply, hy1, hy2]
    apply (InnerProductSpace.toDual ℝ E).injective
    have hcoe : (φ₁ + φ₂).val = φ₁.val + φ₂.val := rfl
    rw [hcoe, toDual_gradient, fderiv_add (φ₁.property.1.differentiable one_ne_zero y)
      (φ₂.property.1.differentiable one_ne_zero y), map_add, toDual_gradient, toDual_gradient]
  map_smul' c φ := by
    let E := EuclideanSpace ℝ (Fin n)
    let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
    have hnu_eq : nu = volume := Measure.restrict_univ
    let u := (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ.property.1 φ.property.2.1).choose
    let uc := (exists_d1p0_of_contDiff_hasCompactSupport hp hpn (c • φ).property.1
        (c • φ).property.2.1).choose
    have hu : (u : Lp E (ENNReal.ofReal p) nu) =ᵐ[nu] gradient φ.val := by
      rw [hnu_eq]
      exact (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ.property.1
          φ.property.2.1).choose_spec.2
    have huc : (uc : Lp E (ENNReal.ofReal p) nu) =ᵐ[nu] gradient (c • φ).val := by
      rw [hnu_eq]
      exact (exists_d1p0_of_contDiff_hasCompactSupport hp hpn (c • φ).property.1
        (c • φ).property.2.1).choose_spec.2
    apply Subtype.ext; apply Lp.ext
    filter_upwards [huc, Lp.coeFn_smul c (u : Lp E (ENNReal.ofReal p) nu), hu] with y hyc hsm hy
    simp only [RingHom.id_apply]
    change uc.val y = (c • u.val : Lp E (ENNReal.ofReal p) nu) y
    rw [hyc, hsm, Pi.smul_apply, hy]
    apply (InnerProductSpace.toDual ℝ E).injective
    have hcoe : (c • φ).val = c • φ.val := rfl
    rw [hcoe, toDual_gradient, fderiv_const_smul (φ.property.1.differentiable one_ne_zero y),
      map_smul, toDual_gradient]

/-- Almost-everywhere value identification for `flatOriginToD1p0ₗ`. -/
theorem sobolevEmbeddingL_flatOriginToD1p0ₗ_ae {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (φ : flatOriginSubmodule n) :
    (D1p0.sobolevEmbeddingL (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
      (flatOriginToD1p0ₗ hp hpn φ) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] φ.val :=
  (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ.property.1 φ.property.2.1).choose_spec.1

/-- Almost-everywhere gradient identification for `flatOriginToD1p0ₗ`. -/
theorem coe_flatOriginToD1p0ₗ_ae {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (φ : flatOriginSubmodule n) :
    ((flatOriginToD1p0ₗ hp hpn φ :
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] gradient φ.val :=
  (exists_d1p0_of_contDiff_hasCompactSupport hp hpn φ.property.1 φ.property.2.1).choose_spec.2

/-- **Density of `flatOriginSubmodule n` in `D^{1,p}_0(ℝⁿ)` (`1 < p < n`)**:
every `u ∈ D^{1,p}_0(ℝⁿ)` can be approximated in norm by elements of `flatOriginSubmodule n`, by
puncturing smooth compactly supported test functions near `0` via `(1 - χ(y / δ)) * ψ(y)` and using
`∫_{ball 0 (2δ)} (|ψ| / δ)^p ≤ C * δ^{n - p} → 0` as `δ → 0+`. -/
theorem dense_range_flatOriginToD1p0ₗ {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    Dense (LinearMap.range (flatOriginToD1p0ₗ hp hpn) :
      Set (D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_eq : nu = volume := Measure.restrict_univ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by exact_mod_cast (hp0.trans hpn)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Metric.dense_iff]
  intro u ε hε
  obtain ⟨ψ, hψ_dist⟩ := Metric.denseRange_iff.mp
    (D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := ENNReal.ofReal p))
    u (ε / 2) (half_pos hε)
  rw [dist_comm, dist_eq_norm] at hψ_dist
  -- Approximate `D1p0.ofTestFunctionₗ ψ` by `(1 - χ_k) * ψ` where `χ_k(y) = χ(((k + 1) : ℝ) • y)`.
  obtain ⟨c_cut, hc_cut_nn, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_supp, hχ_grad, -⟩ :=
    hcut 0 zero_le_one one_lt_two
  obtain ⟨M_ψ, hMψ_nn, hψ_le, -⟩ :=
    (ψ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le ψ.hasCompactSupport
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  let χ_k : ℕ → E → ℝ := fun k y ↦ χ ((δ k)⁻¹ • y)
  let φ_fn : ℕ → E → ℝ := fun k y ↦ (1 - χ_k k y) * (ψ : E → ℝ) y
  have hχk_smooth (k : ℕ) : ContDiff ℝ ∞ (χ_k k) :=
    hχ_smooth.comp (contDiff_const_smul _)
  have hφ_smooth (k : ℕ) : ContDiff ℝ ∞ (φ_fn k) :=
    (contDiff_const.sub (hχk_smooth k)).mul ψ.contDiff
  have hφ_supp (k : ℕ) : HasCompactSupport (φ_fn k) := ψ.hasCompactSupport.mul_left
  have hφ_mem (k : ℕ) : φ_fn k ∈ flatOriginSubmodule n := by
    refine ⟨(hφ_smooth k).of_le (by simp), hφ_supp k, δ k, hδ_pos k, fun y hy ↦ ?_⟩
    have hzero_nhds : φ_fn k =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have hz_cb : (δ k)⁻¹ • z ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos k).le),
          inv_mul_le_iff₀ (hδ_pos k), mul_one]
        exact (mem_ball_zero_iff.mp hz).le
      have h1 : χ ((δ k)⁻¹ • z) = 1 := hχ_one hz_cb
      dsimp only [φ_fn, χ_k]
      rw [h1, sub_self, zero_mul]
    simp [_root_.gradient, hzero_nhds.fderiv_eq]
  let Φ : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
    ⟨φ_fn k, hφ_smooth k, hφ_supp k, subset_univ _⟩
  have hflat_eq_test (k : ℕ) :
      flatOriginToD1p0ₗ hp hpn ⟨φ_fn k, hφ_mem k⟩ =
        D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) (Φ k) := by
    apply Subtype.ext; apply Lp.ext
    have h1 : ((flatOriginToD1p0ₗ hp hpn ⟨φ_fn k, hφ_mem k⟩ : D1p0 volume ⊤ _) :
        Lp E (ENNReal.ofReal p) nu) =ᵐ[nu] gradient (φ_fn k) := by
      rw [hnu_eq]; exact coe_flatOriginToD1p0ₗ_ae hp hpn ⟨φ_fn k, hφ_mem k⟩
    have h2 : ((D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) (Φ k) : D1p0 volume ⊤ _) :
        Lp E (ENNReal.ofReal p) nu) =ᵐ[nu] gradient (Φ k : E → ℝ) := by
      rw [D1p0.coe_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (ENNReal.ofReal p) (Φ k)
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]; rfl
  -- Compute `∇(φ_fn k) - ∇ψ = -χ_k • ∇ψ - ψ • ∇χ_k` and show both terms tend to `0` in `L^p`.
  have hgrad_diff (k : ℕ) (y : E) :
      gradient (φ_fn k) y - gradient (ψ : E → ℝ) y =
        -(χ_k k y • gradient (ψ : E → ℝ) y) - (ψ : E → ℝ) y • gradient (χ_k k) y := by
    have hd1 : DifferentiableAt ℝ (fun z ↦ 1 - χ_k k z) y :=
      (contDiff_const.sub (hχk_smooth k)).differentiable (by simp) y
    have hd2 : DifferentiableAt ℝ (ψ : E → ℝ) y := ψ.contDiff.differentiable (by simp) y
    have hdχ : DifferentiableAt ℝ (χ_k k) y := (hχk_smooth k).differentiable (by simp) y
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_sub, map_sub, map_neg, map_smul, map_smul, toDual_gradient, toDual_gradient,
      toDual_gradient]
    have hmul := fderiv_fun_mul hd1 hd2
    have hsub : fderiv ℝ (fun z ↦ 1 - χ_k k z) y = -fderiv ℝ (χ_k k) y := by
      have := fderiv_sub (differentiableAt_const (1 : ℝ)) hdχ
      simpa only [Pi.sub_def, fderiv_const_apply, zero_sub] using this
    dsimp only [φ_fn]
    rw [hmul, hsub]
    ext v; simp [sub_smul]; ring
  have hterm1 : Tendsto (fun k ↦ eLpNorm (fun y : E ↦ -(χ_k k y • gradient (ψ : E → ℝ) y))
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    have hgradψ_mem : MemLp (gradient (ψ : E → ℝ)) (ENNReal.ofReal p) volume :=
      (ψ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
          by_contra hnot
          have heq : (ψ : E → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
              fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
          exact hy (by simp [_root_.gradient, heq.fderiv_eq]))
    have hae_ne0 : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have h := tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofReal_ne_top
      (f := fun k y ↦ -(χ_k k y • gradient (ψ : E → ℝ) y)) (g := 0)
      (Eventually.of_forall fun k ↦
        (((hχk_smooth k).continuous.smul
          (ψ.contDiff.continuous_gradient (by simp))).neg).aestronglyMeasurable)
      hgradψ_mem
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ by
        have hχ_mem : χ_k k y ∈ Icc (0 : ℝ) 1 := hχ_range (mem_range_self _)
        rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul, eNorm_neg]
        exact eNorm_le_iff_norm_le.mpr
          (by rw [norm_smul, Real.norm_of_nonneg hχ_mem.1]
              exact mul_le_of_le_one_left (norm_nonneg _) hχ_mem.2))
      (hae_ne0.mono fun y hy ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖y‖)
        filter_upwards [eventually_ge_atTop N] with k hk
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hgt : 2 < ‖(δ k)⁻¹ • y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos k).le)]
          dsimp [δ]; rw [one_div, inv_inv]
          have : 2 / ‖y‖ < (k : ℝ) + 1 :=
            hN.trans_le ((Nat.cast_le.mpr hk).trans (by linarith))
          rwa [div_lt_iff₀ hy_pos] at this
        have h0 : χ ((δ k)⁻¹ • y) = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ by
          have := mem_closedBall_zero_iff.mp (hχ_supp hts); linarith
        simp [χ_k, h0])
    simpa only [sub_zero] using h
  have hterm2 : Tendsto (fun k ↦ eLpNorm (fun y : E ↦ (ψ : E → ℝ) y • gradient (χ_k k) y)
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    let C₀ : ℝ := M_ψ * c_cut
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg hMψ_nn hc_cut_nn
    have hgrad_χk_le (k : ℕ) (y : E) : ‖gradient (χ_k k) y‖ ≤ c_cut * (δ k)⁻¹ := by
      have hcomp : fderiv ℝ (χ_k k) y = (δ k)⁻¹ • fderiv ℝ χ ((δ k)⁻¹ • y) := by
        change fderiv ℝ (fun z ↦ χ ((δ k)⁻¹ • z)) y = _
        rw [fderiv_comp_smul]
      rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient, hcomp, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos k).le),
        ← (InnerProductSpace.toDual ℝ E).symm.norm_map, ← _root_.gradient]
      have hb := hχ_grad ((δ k)⁻¹ • y)
      rw [show (2 : ℝ) - 1 = 1 by ring, div_one] at hb
      linarith [mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (hδ_pos k).le)]
    have hgrad_χk_zero (k : ℕ) {y : E} (hy : y ∉ closedBall (0 : E) (2 * δ k)) :
        gradient (χ_k k) y = 0 := by
      have hzero : χ_k k =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        dsimp only [χ_k]
        apply image_eq_zero_of_notMem_tsupport
        intro hts
        have h1 := mem_closedBall_zero_iff.mp (hχ_supp hts)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos k).le),
          inv_mul_le_iff₀ (hδ_pos k), mul_comm] at h1
        exact hz (mem_closedBall_zero_iff.mpr h1)
      simp [_root_.gradient, hzero.fderiv_eq]
    have hbound (k : ℕ) : eLpNorm (fun y : E ↦ (ψ : E → ℝ) y • gradient (χ_k k) y)
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C₀ * (2 ^ ((n : ℝ) / p) * (volume.real (ball (0 : E) 1)) ^ (1 / p)) *
          (δ k) ^ (((n : ℝ) - p) / p)) := by
      let B_k : Set E := closedBall (0 : E) (2 * δ k)
      have hBk_meas : MeasurableSet B_k := isClosed_closedBall.measurableSet
      have h1 : eLpNorm (fun y : E ↦ (ψ : E → ℝ) y • gradient (χ_k k) y)
          (ENNReal.ofReal p) volume =
          eLpNorm (B_k.indicator fun y : E ↦ (ψ : E → ℝ) y • gradient (χ_k k) y)
          (ENNReal.ofReal p) volume := by
        refine eLpNorm_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ B_k
        · simp [hy]
        · simp [hy, hgrad_χk_zero k hy]
      rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hBk_meas.nullMeasurableSet]
      have hpt : ∀ y : E, ‖(ψ : E → ℝ) y • gradient (χ_k k) y‖ ≤ C₀ * (δ k)⁻¹ := fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        calc |(ψ : E → ℝ) y| * ‖gradient (χ_k k) y‖
            ≤ M_ψ * (c_cut * (δ k)⁻¹) :=
              mul_le_mul (hψ_le y) (hgrad_χk_le k y) (norm_nonneg _) hMψ_nn
          _ = C₀ * (δ k)⁻¹ := by dsimp [C₀]; ring
      have hBk_pos : 0 < volume B_k :=
        (measure_ball_pos volume (0 : E) (mul_pos two_pos (hδ_pos k))).trans_le
          (measure_mono ball_subset_closedBall)
      have hres_ne : (volume : Measure E).restrict B_k ≠ 0 := by
        intro h0
        have := congrArg (fun m : Measure E ↦ m univ) h0
        rw [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
        exact hBk_pos.ne' this
      have hle_const : eLpNorm (fun y : E ↦ (ψ : E → ℝ) y • gradient (χ_k k) y)
          (ENNReal.ofReal p) (volume.restrict B_k) ≤
          eLpNorm (fun _ : E ↦ C₀ * (δ k)⁻¹) (ENNReal.ofReal p) (volume.restrict B_k) := by
        refine eLpNorm_mono_ae
          ((ψ.contDiff.continuous.smul
            ((hχk_smooth k).continuous_gradient (by simp))).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self)
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hC₀_nn (inv_nonneg.mpr (hδ_pos k).le))]
        exact hpt y
      rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hp0).ne' hres_ne,
        Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp0.le] at hle_const
      have hvol_Bk :
          volume B_k = ENNReal.ofReal ((2 * δ k) ^ n * volume.real (ball (0 : E) 1)) := by
        rw [Measure.addHaar_closedBall volume (0 : E) (by positivity : 0 ≤ 2 * δ k),
          finrank_euclideanSpace_fin, measureReal_def,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * δ k) ^ n),
          ENNReal.ofReal_toReal (isBounded_ball.measure_lt_top).ne]
      have hvol_pos_r : 0 ≤ (2 * δ k) ^ n * volume.real (ball (0 : E) 1) :=
        mul_nonneg (pow_nonneg (by positivity) n) measureReal_nonneg
      rw [hvol_Bk, Real.eNorm_eq_ofReal (mul_nonneg hC₀_nn (inv_nonneg.mpr (hδ_pos k).le)),
        ENNReal.ofReal_rpow_of_nonneg hvol_pos_r (one_div_nonneg.mpr hp0.le),
        ← ENNReal.ofReal_mul (mul_nonneg hC₀_nn (inv_nonneg.mpr (hδ_pos k).le))] at hle_const
      refine hle_const.trans_eq ?_
      congr 1
      rw [Real.mul_rpow (by positivity) measureReal_nonneg,
        ← Real.rpow_natCast (2 * δ k) n, ← Real.rpow_mul (by positivity),
        Real.mul_rpow zero_le_two (hδ_pos k).le]
      have hexp_δ : (δ k)⁻¹ * (δ k) ^ ((n : ℝ) * (1 / p)) = (δ k) ^ (((n : ℝ) - p) / p) := by
        rw [← Real.rpow_neg_one (δ k), ← Real.rpow_add (hδ_pos k)]
        congr 1; field_simp [hp0.ne']; ring
      have h2eq : (2 : ℝ) ^ ((n : ℝ) * (1 / p)) = (2 : ℝ) ^ ((n : ℝ) / p) := by
        congr 1; ring
      rw [h2eq]
      linear_combination C₀ * 2 ^ ((n : ℝ) / p) * volume.real (ball (0 : E) 1) ^ (1 / p) * hexp_δ
    have hrhs_lim : Tendsto (fun k ↦ ENNReal.ofReal
        (C₀ * (2 ^ ((n : ℝ) / p) * (volume.real (ball (0 : E) 1)) ^ (1 / p)) *
          (δ k) ^ (((n : ℝ) - p) / p))) atTop (𝓝 0) := by
      have hexp_pos : 0 < ((n : ℝ) - p) / p := div_pos (sub_pos.mpr hpn) hp0
      have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hrpow_lim : Tendsto (fun k ↦ (δ k) ^ (((n : ℝ) - p) / p)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using
          (Real.continuousAt_rpow_const 0 _ (Or.inr hexp_pos.le)).tendsto.comp hδ_lim
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (by simpa only [mul_zero] using hrpow_lim.const_mul _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
      (fun _ ↦ zero_le) hbound
  have hnorm_lim : Tendsto (fun k ↦
      ‖flatOriginToD1p0ₗ hp hpn ⟨φ_fn k, hφ_mem k⟩ -
        D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ‖) atTop (𝓝 0) := by
    have heLp_lim : Tendsto (fun k ↦ eLpNorm (gradient (φ_fn k) - gradient (ψ : E → ℝ))
        (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hterm1.add hterm2) (fun _ ↦ zero_le) fun k ↦ ?_
      have hrew : gradient (φ_fn k) - gradient (ψ : E → ℝ) =
          (fun y ↦ -(χ_k k y • gradient (ψ : E → ℝ) y)) +
            fun y ↦ -((ψ : E → ℝ) y • gradient (χ_k k) y) := by
        funext y
        simp only [Pi.sub_apply, Pi.add_apply, hgrad_diff k y, sub_eq_add_neg]
      rw [hrew]
      refine (eLpNorm_add_le Fact.out).trans ?_
      gcongr
      exact (eLpNorm_neg _ _ _).le
    have htoReal : Tendsto (fun k ↦ (eLpNorm (gradient (φ_fn k) - gradient (ψ : E → ℝ))
        (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp_lim
    refine htoReal.congr fun k ↦ ?_
    rw [hflat_eq_test k, ← map_sub, D1p0.norm_ofTestFunctionₗ]
    congr 1
    refine eLpNorm_congr_norm_ae
      ((((hφ_smooth k).continuous_gradient (by simp)).sub
        (ψ.contDiff.continuous_gradient (by simp))).aestronglyMeasurable)
      (((Φ k - ψ).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    have hcoe_sub : ((Φ k - ψ : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) = φ_fn k - (ψ : E → ℝ) := rfl
    rw [hcoe_sub, Pi.sub_apply,
      fderiv_sub (((hφ_mem k).1.differentiable one_ne_zero y))
        (ψ.contDiff.differentiable (by simp) y),
      ← toDual_gradient, ← toDual_gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  obtain ⟨k, hk⟩ := (hnorm_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨flatOriginToD1p0ₗ hp hpn ⟨φ_fn k, hφ_mem k⟩, ?_,
    ⟨⟨φ_fn k, hφ_mem k⟩, rfl⟩⟩
  rw [mem_ball, dist_comm, dist_eq_norm, norm_sub_rev]
  calc ‖flatOriginToD1p0ₗ hp hpn ⟨φ_fn k, hφ_mem k⟩ - u‖
      ≤ ‖flatOriginToD1p0ₗ hp hpn ⟨φ_fn k, hφ_mem k⟩ -
          D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ‖ +
          ‖D1p0.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) ψ - u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hk hψ_dist
    _ = ε := add_halves ε

/-- Continuity of `talentiLinMass` along `L^{p*}(ℝⁿ)`-convergent sequences (`2 < p*`). -/
theorem tendsto_talentiLinMass_of_tendsto_Lp {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p))]
    {f : ℕ → Lp ℝ (ENNReal.ofReal (sobolevConjugate n p))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {f₀ : Lp ℝ (ENNReal.ofReal (sobolevConjugate n p))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun k ↦ talentiLinMass n p (f k)) atTop (𝓝 (talentiLinMass n p f₀)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let q := sobolevConjugate n p
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := sub_pos.mpr hps2
  have hr_pos : 0 < q / (q - 2) := div_pos hq0 hq2
  have hs_pos : 0 < q / 2 := div_pos hq0 two_pos
  have hconj : (ENNReal.ofReal (q / (q - 2))).HolderConjugate (ENNReal.ofReal (q / 2)) := by
    refine ENNReal.holderConjugate_iff.mpr ?_
    rw [← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_inv_of_pos hs_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : (q / (q - 2))⁻¹ + (q / 2)⁻¹ = 1 := by field_simp [hq0.ne', hq2.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hr_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / (q - 2))) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hq2).mpr (by linarith))⟩
  have hs_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2)) :=
    ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ two_pos).mpr (by linarith))⟩
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal q)
      (ENNReal.ofReal (q / 2)) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hs_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp [hq0.ne']; ring
  have hV_mem : MemLp (fun y : E ↦ talentiProfile p y ^ (q - 2))
      (ENNReal.ofReal (q / (q - 2))) volume := by
    have hmeas : AEStronglyMeasurable (fun y : E ↦ talentiProfile p y ^ (q - 2)) volume :=
      ((contDiff_talentiProfile hp).continuous.rpow_const
        fun _ ↦ Or.inr hq2.le).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr_pos.le]
    refine (integrable_talentiProfile_rpow_sobolevConjugate hp hpn).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hV_nn := talentiProfile_nonneg hp hpn y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hV_nn _), ← Real.rpow_mul hV_nn,
      mul_div_cancel₀ _ hq2.ne']
  have hprod_mem (g₁ g₂ : Lp ℝ (ENNReal.ofReal q) volume) :
      MemLp (fun y : E ↦ g₁ y * g₂ y) (ENNReal.ofReal (q / 2)) volume ∧
        eLpNorm (fun y : E ↦ g₁ y * g₂ y) (ENNReal.ofReal (q / 2)) volume ≤
          ENNReal.ofReal (‖g₁‖ * ‖g₂‖) := by
    let B := ContinuousLinearMap.mul ℝ ℝ
    let H : Lp ℝ (ENNReal.ofReal (q / 2)) volume := B.holder (ENNReal.ofReal (q / 2)) g₁ g₂
    have hH_ae : (H : E → ℝ) =ᵐ[volume] fun y ↦ g₁ y * g₂ y := by
      filter_upwards [B.coeFn_holder (r := ENNReal.ofReal (q / 2)) g₁ g₂] with y hy
      rw [hy, ContinuousLinearMap.mul_apply']
    refine ⟨(Lp.memLp H).ae_eq hH_ae, ?_⟩
    rw [← eLpNorm_congr_ae hH_ae, ← Lp.eNorm_def]
    have hnorm := B.norm_holder_apply_apply_le (r := ENNReal.ofReal (q / 2)) g₁ g₂
    have hB1 : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    have hle : ‖H‖ ≤ ‖g₁‖ * ‖g₂‖ := by
      calc ‖H‖ ≤ ‖B‖ * ‖g₁‖ * ‖g₂‖ := hnorm
        _ ≤ 1 * ‖g₁‖ * ‖g₂‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB1 (norm_nonneg g₁))
            (norm_nonneg g₂)
        _ = ‖g₁‖ * ‖g₂‖ := by ring
    exact (ofReal_norm H).symm.trans_le (ENNReal.ofReal_le_ofReal hle)
  have hint_sq (g : Lp ℝ (ENNReal.ofReal q) volume) :
      Integrable (fun y : E ↦ talentiProfile p y ^ (q - 2) * g y ^ 2) volume := by
    obtain ⟨hm, -⟩ := hprod_mem g g
    let B := ContinuousLinearMap.mul ℝ ℝ
    have hh := L1.integrable_coeFn (B.holderL volume (ENNReal.ofReal (q / (q - 2)))
      (ENNReal.ofReal (q / 2)) 1 (hV_mem.toLp _) (hm.toLp _))
      |>.congr (B.coeFn_holder (hV_mem.toLp _) (hm.toLp _))
    refine hh.congr ?_
    filter_upwards [hV_mem.coeFn_toLp, hm.coeFn_toLp] with y hy1 hy2
    rw [ContinuousLinearMap.mul_apply', hy1, hy2, sq]
  have hdiff_le (k : ℕ) :
      |∫ y : E, (talentiProfile p y ^ (q - 2) * (f k y) ^ 2 -
        talentiProfile p y ^ (q - 2) * (f₀ y) ^ 2)| ≤
        (eLpNorm (fun y : E ↦ talentiProfile p y ^ (q - 2))
          (ENNReal.ofReal (q / (q - 2))) volume).toReal * (‖f k - f₀‖ * ‖f k + f₀‖) := by
    obtain ⟨_, hnorm_m⟩ := hprod_mem (f k - f₀) (f k + f₀)
    have hcongr : ∫ y : E, (talentiProfile p y ^ (q - 2) * (f k y) ^ 2 -
        talentiProfile p y ^ (q - 2) * (f₀ y) ^ 2) =
        ∫ y : E, (talentiProfile p y ^ (q - 2)) • ((f k - f₀) y * (f k + f₀) y) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (f k) f₀, Lp.coeFn_add (f k) f₀] with y hsub hadd
      rw [hsub, hadd, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [hcongr]
    have hen := enorm_integral_smul_le (𝕜 := ℝ) (F := ℝ) (μ := volume)
      (p := ENNReal.ofReal (q / (q - 2))) (q := ENNReal.ofReal (q / 2))
      (a := fun y : E ↦ talentiProfile p y ^ (q - 2))
      (f := fun y : E ↦ (f k - f₀) y * (f k + f₀) y)
    have hle_top : ‖∫ y : E, (talentiProfile p y ^ (q - 2)) •
        ((f k - f₀) y * (f k + f₀) y)‖ₑ ≤
        eLpNorm (fun y : E ↦ talentiProfile p y ^ (q - 2))
          (ENNReal.ofReal (q / (q - 2))) volume *
          ENNReal.ofReal (‖f k - f₀‖ * ‖f k + f₀‖) :=
      hen.trans (by gcongr)
    have hfin := ENNReal.mul_ne_top hV_mem.eLpNorm_ne_top
      (@ENNReal.ofReal_ne_top (‖f k - f₀‖ * ‖f k + f₀‖))
    have htoReal := ENNReal.toReal_mono hfin hle_top
    rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at htoReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_V := (eLpNorm (fun y : E ↦ talentiProfile p y ^ (q - 2))
    (ENNReal.ofReal (q / (q - 2))) volume).toReal
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  have hSp_pos : 0 < sharpSobolevConst n p ^ (-p) := Real.rpow_pos_of_pos hS_pos _
  have hlim0 : Tendsto (fun k ↦ sharpSobolevConst n p ^ (-p) *
      (C_V * (‖f k - f₀‖ * ‖f k + f₀‖))) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun k ↦ ‖f k - f₀‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hf
    have hadd_lim : Tendsto (fun k ↦ ‖f k + f₀‖) atTop (𝓝 ‖f₀ + f₀‖) :=
      (hf.add tendsto_const_nhds).norm
    simpa using ((hsub0.mul hadd_lim).const_mul C_V).const_mul (sharpSobolevConst n p ^ (-p))
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with k hk
  rw [Real.dist_eq, talentiLinMass_def, talentiLinMass_def, ← mul_sub,
    ← integral_sub (hint_sq (f k)) (hint_sq f₀), abs_mul, abs_of_pos hSp_pos]
  exact (mul_le_mul_of_nonneg_left (hdiff_le k) hSp_pos.le).trans_lt hk

private lemma volume_le_restrict_top {n : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

private lemma continuous_gradient_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) :
    Continuous (gradient (talentiProfile p) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    ((contDiff_talentiProfile (n := n) hp).continuous_fderiv one_ne_zero)

/-- Hölder integrability and norm bound for `∫ ‖∇V‖^{p-2} ‖∇v‖²` on `D^{1,p}_0(ℝⁿ)`
(`2 ≤ p < n`). -/
theorem integrable_and_integral_weighted_grad_sq_d1p0_of_two_le {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖v.val y‖ ^ 2) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n),
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖v.val y‖ ^ 2 ≤
        (sharpSobolevConst n p ^ (-p)) ^ ((p - 2) / p) * ‖v‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  let gv : E → E := v.val
  have hgv_mem : MemLp gv (ENNReal.ofReal p) volume :=
    (Lp.memLp v.val).mono_measure volume_le_restrict_top
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · simp only [sub_self, Real.rpow_zero, one_mul, zero_div]
    have hi := hgv_mem.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal zero_le_two] at hi
    have hi' : Integrable (fun y : E ↦ ‖gv y‖ ^ 2) volume :=
      hi.congr (ae_of_all _ fun y ↦ by dsimp only; exact Real.rpow_two _)
    refine ⟨hi', ?_⟩
    have hval := D1p0.integral_norm_rpow_eq_norm_rpow (by norm_num : (1 : ℝ) < 2) v
    have hval' : ∫ y : E, ‖gv y‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← Real.rpow_two ‖v‖, ← hval]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (Real.rpow_two _).symm)
    exact hval'.le
  · have hp_sub : 0 < p - 2 := sub_pos.mpr hp2_lt
    have hr_pos : 0 < p / (p - 2) := div_pos hp0 hp_sub
    have hs_pos : 0 < p / 2 := div_pos hp0 two_pos
    have hconj_r : (p / (p - 2)).HolderConjugate (p / 2) := by
      refine Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hp_sub]; linarith, ?_⟩
      field_simp [hp0.ne', hp_sub.ne']; ring
    let F : E → ℝ := fun y ↦ ‖gradient (talentiProfile p) y‖ ^ (p - 2)
    let G : E → ℝ := fun y ↦ ‖gv y‖ ^ 2
    have hF_mem : MemLp F (ENNReal.ofReal (p / (p - 2))) volume := by
      have hmeas : AEStronglyMeasurable F volume :=
        ((continuous_gradient_talentiProfile (n := n) hp).norm.rpow_const
          fun _ ↦ Or.inr hp_sub.le).aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr_pos.le]
      refine (integrable_norm_fderiv_talentiProfile_rpow hp hpn).congr (ae_of_all _ fun y ↦ ?_)
      change ‖fderiv ℝ (talentiProfile p) y‖ ^ p = ‖F y‖ ^ (p / (p - 2))
      dsimp only [F]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_sub.ne',
        norm_gradient_eq_norm_fderiv]
    have hG_mem : MemLp G (ENNReal.ofReal (p / 2)) volume := by
      have hmeas : AEStronglyMeasurable G volume := hgv_mem.norm.aestronglyMeasurable.pow 2
      rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hs_pos).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs_pos.le]
      have hi := hgv_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at hi
      refine hi.congr (ae_of_all _ fun y ↦ ?_)
      change ‖gv y‖ ^ p = ‖G y‖ ^ (p / 2)
      dsimp only [G]
      rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖gv y‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hr_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 2))) :=
      ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hp_sub).mpr (by linarith))⟩
    have hs_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2)) :=
      ⟨ENNReal.one_le_ofReal.mpr ((le_div_iff₀ two_pos).mpr (by linarith))⟩
    have hconj_e : (ENNReal.ofReal (p / (p - 2))).HolderConjugate (ENNReal.ofReal (p / 2)) := by
      refine ENNReal.holderConjugate_iff.mpr ?_
      rw [← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_inv_of_pos hs_pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : (p / (p - 2))⁻¹ + (p / 2)⁻¹ = 1 := by field_simp [hp0.ne', hp_sub.ne']; ring
      rw [hsum, ENNReal.ofReal_one]
    let B := ContinuousLinearMap.mul ℝ ℝ
    have hint : Integrable (fun y : E ↦ F y * G y) volume := by
      have hh := L1.integrable_coeFn (B.holderL volume (ENNReal.ofReal (p / (p - 2)))
        (ENNReal.ofReal (p / 2)) 1 (hF_mem.toLp _) (hG_mem.toLp _))
        |>.congr (B.coeFn_holder (hF_mem.toLp _) (hG_mem.toLp _))
      refine hh.congr ?_
      filter_upwards [hF_mem.coeFn_toLp, hG_mem.coeFn_toLp] with y hy1 hy2
      rw [ContinuousLinearMap.mul_apply', hy1, hy2]
    have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hconj_r hF_mem hG_mem
    refine ⟨hint, ?_⟩
    have hlhs_eq : ∫ y : E, F y * G y = ∫ y : E, ‖F y‖ * ‖G y‖ :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        change F y * G y = ‖F y‖ * ‖G y‖
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity),
          Real.norm_of_nonneg (by dsimp [G]; positivity)])
    have hr1 : (∫ y : E, ‖F y‖ ^ (p / (p - 2))) ^ (1 / (p / (p - 2))) =
        (sharpSobolevConst n p ^ (-p)) ^ ((p - 2) / p) := by
      rw [one_div_div, ← integral_norm_fderiv_talentiProfile_rpow hp hpn]
      congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change ‖F y‖ ^ (p / (p - 2)) = ‖fderiv ℝ (talentiProfile p) y‖ ^ p
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
      dsimp only [F]
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_sub.ne',
        norm_gradient_eq_norm_fderiv]
    have hr2 : (∫ y : E, ‖G y‖ ^ (p / 2)) ^ (1 / (p / 2)) = ‖v‖ ^ 2 := by
      rw [one_div_div]
      have hv_pow : ‖v‖ ^ 2 = (‖v‖ ^ p) ^ (2 / p) := by
        rw [← Real.rpow_mul (norm_nonneg v), show p * (2 / p) = (2 : ℝ) by field_simp [hp0.ne'],
          Real.rpow_two]
      rw [hv_pow, ← D1p0.integral_norm_rpow_eq_norm_rpow hp v]
      congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change ‖G y‖ ^ (p / 2) = ‖gv y‖ ^ p
      rw [Real.norm_of_nonneg (by dsimp [G]; positivity)]
      dsimp only [G]
      rw [← Real.rpow_natCast ‖gv y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [hlhs_eq]
    exact hhold.trans_eq (by rw [hr1, hr2])

private lemma abs_pLaplaceSecondVar_sub_le_of_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp2 : 2 ≤ p) (a ξ ζ : E) :
    |PDE.pLaplaceSecondVar p a ξ - PDE.pLaplaceSecondVar p a ζ| ≤
      (p / 2) * max 1 (p - 1) * ‖a‖ ^ (p - 2) * (‖ξ - ζ‖ * ‖ξ + ζ‖) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [PDE.pLaplaceSecondVar_zero_left, sub_self, abs_zero, norm_zero, ge_iff_le]
    have : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
    have : 0 ≤ (0 : ℝ) ^ (p - 2) := Real.rpow_nonneg le_rfl _
    positivity
  · rw [PDE.pLaplaceSecondVar_of_ne p ha, PDE.pLaplaceSecondVar_of_ne p ha, ← mul_sub]
    have h1 : ‖ξ‖ ^ 2 - ‖ζ‖ ^ 2 = ⟪ξ - ζ, ξ + ζ⟫ := by
      rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm ζ ξ,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    have h2 : ⟪a, ξ⟫ ^ 2 / ‖a‖ ^ 2 - ⟪a, ζ⟫ ^ 2 / ‖a‖ ^ 2 =
        (⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2 := by
      rw [inner_sub_right, inner_add_right, ← sub_div]; congr 1; ring
    have hsub_rew : (‖ξ‖ ^ 2 + (p - 2) * (⟪a, ξ⟫ ^ 2 / ‖a‖ ^ 2)) -
        (‖ζ‖ ^ 2 + (p - 2) * (⟪a, ζ⟫ ^ 2 / ‖a‖ ^ 2)) =
        (‖ξ‖ ^ 2 - ‖ζ‖ ^ 2) + (p - 2) * (⟪a, ξ⟫ ^ 2 / ‖a‖ ^ 2 - ⟪a, ζ⟫ ^ 2 / ‖a‖ ^ 2) := by ring
    rw [hsub_rew, h1, h2, abs_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg a) _))]
    have hcs1 : |⟪ξ - ζ, ξ + ζ⟫| ≤ ‖ξ - ζ‖ * ‖ξ + ζ‖ := abs_real_inner_le_norm _ _
    have hcs2 : |(⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2| ≤ ‖ξ - ζ‖ * ‖ξ + ζ‖ := by
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos ha_pos), div_le_iff₀ (sq_pos_of_pos ha_pos)]
      calc |⟪a, ξ - ζ⟫| * |⟪a, ξ + ζ⟫|
          ≤ (‖a‖ * ‖ξ - ζ‖) * (‖a‖ * ‖ξ + ζ‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (by positivity)
        _ = ‖ξ - ζ‖ * ‖ξ + ζ‖ * ‖a‖ ^ 2 := by ring
    have hmax : p - 1 = max 1 (p - 1) := (max_eq_right (by linarith)).symm
    have habs_sum : |⟪ξ - ζ, ξ + ζ⟫ + (p - 2) * ((⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2)| ≤
        max 1 (p - 1) * (‖ξ - ζ‖ * ‖ξ + ζ‖) := by
      rw [← hmax]
      calc |⟪ξ - ζ, ξ + ζ⟫ + (p - 2) * ((⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2)|
          ≤ |⟪ξ - ζ, ξ + ζ⟫| + |(p - 2) * ((⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2)| :=
            abs_add_le _ _
        _ = |⟪ξ - ζ, ξ + ζ⟫| + (p - 2) * |(⟪a, ξ - ζ⟫ * ⟪a, ξ + ζ⟫) / ‖a‖ ^ 2| := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp2)]
        _ ≤ ‖ξ - ζ‖ * ‖ξ + ζ‖ + (p - 2) * (‖ξ - ζ‖ * ‖ξ + ζ‖) :=
            add_le_add hcs1 (mul_le_mul_of_nonneg_left hcs2 (sub_nonneg.mpr hp2))
        _ = (p - 1) * (‖ξ - ζ‖ * ‖ξ + ζ‖) := by ring
    have := mul_le_mul_of_nonneg_left habs_sum
      (mul_nonneg (by positivity : 0 ≤ p / 2) (Real.rpow_nonneg (norm_nonneg a) (p - 2)))
    linarith

/-- Integrability of `PDE.pLaplaceSecondVar p (∇V) (∇v)` for `v ∈ D^{1,p}_0(ℝⁿ)` (`2 ≤ p < n`). -/
theorem integrable_pLaplaceSecondVar_d1p0_of_two_le {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (v.val y)) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hint_w, -⟩ := integrable_and_integral_weighted_grad_sq_d1p0_of_two_le hp2 hpn v
  have hmeas : AEStronglyMeasurable (fun y : E ↦ PDE.pLaplaceSecondVar p
      (gradient (talentiProfile p) y) (v.val y)) volume := by
    have hae_ne : ∀ᵐ y : E ∂volume, y ≠ 0 := by
      have hn1 : 1 ≤ n := by exact_mod_cast (hp0.trans hpn)
      have : Nontrivial E :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
      rw [ae_iff]; simp
    have hgv_meas : AEStronglyMeasurable (v.val : E → E) volume :=
      (Lp.aestronglyMeasurable v.val).mono_measure volume_le_restrict_top
    have hexpr_meas : AEStronglyMeasurable (fun y : E ↦
        (p / 2) * ‖gradient (talentiProfile p) y‖ ^ (p - 2) *
          ((p - 1) * ⟪(v.val : E → E) y, ‖y‖⁻¹ • y⟫ ^ 2 +
            (‖(v.val : E → E) y‖ ^ 2 - ⟪(v.val : E → E) y, ‖y‖⁻¹ • y⟫ ^ 2))) volume := by
      have hV_meas : Continuous (fun y : E ↦ ‖gradient (talentiProfile p) y‖ ^ (p - 2)) :=
        (continuous_gradient_talentiProfile (n := n) hp).norm.rpow_const
          fun _ ↦ Or.inr (sub_nonneg.mpr hp2)
      have her_meas : Measurable (fun y : E ↦ ‖y‖⁻¹ • y) :=
        (measurable_norm.inv).smul measurable_id
      have hinn : AEStronglyMeasurable (fun y : E ↦ ⟪(v.val : E → E) y, ‖y‖⁻¹ • y⟫) volume :=
        hgv_meas.inner her_meas.aestronglyMeasurable
      exact (continuous_const.mul hV_meas).aestronglyMeasurable.mul
        (((hinn.pow 2).const_mul (p - 1)).add ((hgv_meas.norm.pow 2).sub (hinn.pow 2)))
    refine hexpr_meas.congr (hae_ne.mono fun y hy ↦ ?_)
    dsimp only
    rw [pLaplaceSecondVar_gradient_talentiProfile_of_ne hp hpn hy,
      norm_gradient_talentiProfile hp hpn y]
  refine (hint_w.const_mul (max 1 (p - 1) * (p / 2))).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (PDE.pLaplaceSecondVar_nonneg hp _ _)]
  have hb := PDE.pLaplaceSecondVar_le_mul_norm_rpow_mul_norm_sq hp
    (gradient (talentiProfile p) y) (v.val y)
  linarith

/-- Continuity of `v ↦ ∫ PDE.pLaplaceSecondVar p (∇V) (∇v)` on `D^{1,p}_0(ℝⁿ)` (`2 ≤ p < n`). -/
theorem tendsto_integral_pLaplaceSecondVar_of_two_le {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {u_k : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    {w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hu_k_lim : Tendsto u_k atTop (𝓝 w)) :
    Tendsto (fun k ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((u_k k).val y)) atTop
      (𝓝 (∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (w.val y))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp : 1 < p := by linarith
  have hV_half_cont : Continuous (fun y : E ↦ ‖gradient (talentiProfile p) y‖ ^ ((p - 2) / 2)) :=
    (continuous_gradient_talentiProfile (n := n) hp).norm.rpow_const fun _ ↦ Or.inr (by linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_S : ℝ := (sharpSobolevConst n p ^ (-p)) ^ ((p - 2) / p)
  have hlim0 : Tendsto (fun k ↦ (p / 2) * max 1 (p - 1) * C_S *
      (‖u_k k - w‖ * ‖u_k k + w‖)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖u_k k - w‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_k_lim
    have h2 : Tendsto (fun k ↦ ‖u_k k + w‖) atTop (𝓝 ‖w + w‖) :=
      (hu_k_lim.add tendsto_const_nhds).norm
    simpa using (h1.mul h2).const_mul _
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with k hk
  rw [Real.dist_eq, ← integral_sub (integrable_pLaplaceSecondVar_d1p0_of_two_le hp2 hpn (u_k k))
    (integrable_pLaplaceSecondVar_d1p0_of_two_le hp2 hpn w)]
  obtain ⟨hint_sub, hbound_sub⟩ :=
    integrable_and_integral_weighted_grad_sq_d1p0_of_two_le hp2 hpn (u_k k - w)
  obtain ⟨hint_add, hbound_add⟩ :=
    integrable_and_integral_weighted_grad_sq_d1p0_of_two_le hp2 hpn (u_k k + w)
  let g_sub : E → E := (u_k k - w).val
  let g_add : E → E := (u_k k + w).val
  let f₁ : E → ℝ := fun y ↦ ‖gradient (talentiProfile p) y‖ ^ ((p - 2) / 2) * ‖g_sub y‖
  let f₂ : E → ℝ := fun y ↦ ‖gradient (talentiProfile p) y‖ ^ ((p - 2) / 2) * ‖g_add y‖
  have hf₁_sq : (fun y ↦ f₁ y ^ 2) = fun y ↦
      ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖g_sub y‖ ^ 2 := by
    ext y; dsimp only [f₁]; rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2,
      ← Real.rpow_mul (norm_nonneg _), show (p - 2) / 2 * (2 : ℕ) = p - 2 by push_cast; ring]
  have hf₂_sq : (fun y ↦ f₂ y ^ 2) = fun y ↦
      ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖g_add y‖ ^ 2 := by
    ext y; dsimp only [f₂]; rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2,
      ← Real.rpow_mul (norm_nonneg _), show (p - 2) / 2 * (2 : ℕ) = p - 2 by push_cast; ring]
  have hf₁_mem : MemLp f₁ 2 volume := by
    have hg : AEStronglyMeasurable g_sub volume :=
      (Lp.aestronglyMeasurable (u_k k - w).val).mono_measure volume_le_restrict_top
    have hmeas : AEStronglyMeasurable f₁ volume := hV_half_cont.aestronglyMeasurable.mul hg.norm
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    exact hf₁_sq.symm ▸ hint_sub
  have hf₂_mem : MemLp f₂ 2 volume := by
    have hg : AEStronglyMeasurable g_add volume :=
      (Lp.aestronglyMeasurable (u_k k + w).val).mono_measure volume_le_restrict_top
    have hmeas : AEStronglyMeasurable f₂ volume := hV_half_cont.aestronglyMeasurable.mul hg.norm
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    exact hf₂_sq.symm ▸ hint_add
  have hCS_nn : 0 ≤ C_S :=
    Real.rpow_nonneg (Real.rpow_nonneg (sharpSobolevConst_pos hp hpn).le _) _
  have hcs_int : ∫ y : E, f₁ y * f₂ y ≤ C_S * (‖u_k k - w‖ * ‖u_k k + w‖) := by
    have hf₁_r : MemLp f₁ (ENNReal.ofReal 2) volume := by simpa using hf₁_mem
    have hf₂_r : MemLp f₂ (ENNReal.ofReal 2) volume := by simpa using hf₂_mem
    have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      hf₁_r hf₂_r
    have hlhs : ∫ y : E, f₁ y * f₂ y = ∫ y : E, ‖f₁ y‖ * ‖f₂ y‖ :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (by dsimp [f₁]; positivity),
          Real.norm_of_nonneg (by dsimp [f₂]; positivity)])
    have hr1 : (∫ y : E, ‖f₁ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Real.sqrt C_S * ‖u_k k - w‖ := by
      have heq : ∫ y : E, ‖f₁ y‖ ^ (2 : ℝ) =
          ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖g_sub y‖ ^ 2 := by
        rw [← hf₁_sq]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
      rw [heq, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hbound_sub).trans_eq
        (by rw [Real.sqrt_mul hCS_nn, Real.sqrt_sq (norm_nonneg _)])
    have hr2 : (∫ y : E, ‖f₂ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Real.sqrt C_S * ‖u_k k + w‖ := by
      have heq : ∫ y : E, ‖f₂ y‖ ^ (2 : ℝ) =
          ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖g_add y‖ ^ 2 := by
        rw [← hf₂_sq]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
      rw [heq, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hbound_add).trans_eq
        (by rw [Real.sqrt_mul hCS_nn, Real.sqrt_sq (norm_nonneg _)])
    rw [hlhs]
    calc ∫ y : E, ‖f₁ y‖ * ‖f₂ y‖
        ≤ (∫ y : E, ‖f₁ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫ y : E, ‖f₂ y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hhold
      _ ≤ (Real.sqrt C_S * ‖u_k k - w‖) * (Real.sqrt C_S * ‖u_k k + w‖) :=
          mul_le_mul hr1 hr2 (Real.rpow_nonneg (integral_nonneg fun _ ↦ by
            dsimp only; exact Real.rpow_nonneg (norm_nonneg _) _) _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = C_S * (‖u_k k - w‖ * ‖u_k k + w‖) := by
          have hsq : Real.sqrt C_S * Real.sqrt C_S = C_S := Real.mul_self_sqrt hCS_nn
          linear_combination ‖u_k k - w‖ * ‖u_k k + w‖ * hsq
  have hpt_ae : ∀ᵐ y : E ∂volume,
      |PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((u_k k).val y) -
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (w.val y)| ≤
      (p / 2) * max 1 (p - 1) * (f₁ y * f₂ y) := by
    have hsub_ae : g_sub =ᵐ[volume] fun y ↦ (u_k k).val y - w.val y := by
      have h := Lp.coeFn_sub (u_k k).val w.val
      exact ae_restrict_iff' MeasurableSet.univ |>.mp h |>.mono fun _ hx ↦ hx trivial
    have hadd_ae : g_add =ᵐ[volume] fun y ↦ (u_k k).val y + w.val y := by
      have h := Lp.coeFn_add (u_k k).val w.val
      exact ae_restrict_iff' MeasurableSet.univ |>.mp h |>.mono fun _ hx ↦ hx trivial
    filter_upwards [hsub_ae, hadd_ae] with y hy_sub hy_add
    refine (abs_pLaplaceSecondVar_sub_le_of_two_le hp2 (gradient (talentiProfile p) y) _ _).trans_eq
      ?_
    dsimp only [f₁, f₂]
    rw [hy_sub, hy_add]
    have hr : ‖gradient (talentiProfile p) y‖ ^ ((p - 2) / 2) *
        ‖gradient (talentiProfile p) y‖ ^ ((p - 2) / 2) =
        ‖gradient (talentiProfile p) y‖ ^ (p - 2) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by linarith)]
      congr 1; ring
    linear_combination (p / 2) * max 1 (p - 1) *
      ‖(u_k k).val y - w.val y‖ * ‖(u_k k).val y + w.val y‖ * hr.symm
  have hint_f12 := (hf₁_mem.integrable_mul hf₂_mem).const_mul ((p / 2) * max 1 (p - 1))
  calc |∫ y : E, (PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((u_k k).val y) -
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (w.val y))|
      ≤ ∫ y : E, |PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ((u_k k).val y) -
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (w.val y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : E, (p / 2) * max 1 (p - 1) * (f₁ y * f₂ y) :=
        integral_mono_ae
          ((integrable_pLaplaceSecondVar_d1p0_of_two_le hp2 hpn (u_k k)).sub
            (integrable_pLaplaceSecondVar_d1p0_of_two_le hp2 hpn w)).abs
          hint_f12 hpt_ae
    _ = (p / 2) * max 1 (p - 1) * ∫ y : E, f₁ y * f₂ y := integral_const_mul _ _
    _ ≤ (p / 2) * max 1 (p - 1) * (C_S * (‖u_k k - w‖ * ‖u_k k + w‖)) :=
        mul_le_mul_of_nonneg_left hcs_int
          (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _)))
    _ < ε := by simpa [mul_assoc] using hk

/-- **Superquadratic `D^{1,p}_0` spectral gap (`2 ≤ p < n`)**:
approximates `w ∈ D^{1,p}_0(ℝⁿ) ∩ ker L` in `D^{1,p}_0` by `φ_k ∈ flatOriginSubmodule n ∩ ker L`
using `exists_mem_inf_ker_norm_sub_lt_of_dense` and `dense_range_flatOriginToD1p0ₗ`, and passes to
the limit via Hölder's inequality (`(p - 2) / p + 2 / p = 1`). -/
theorem talenti_secondVar_spectral_gap_d1p0_of_two_le {n : ℕ} {p : ℝ}
    (hp2 : 2 ≤ p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
    (horth :
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (by linarith) hpn) w :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) ∧
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0) ∧
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0)) :
    (p / 2) * talentiSpectralGap n p *
        talentiLinMass n p (D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (by linarith) hpn) w) ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
          ((w : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
              (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hps2 : 2 < sobolevConjugate n p := by
    rw [sobolevConjugate_def, lt_div_iff₀ (sub_pos.mpr hpn)]
    have hn2 : (2 : ℝ) < n := hp2.trans_lt hpn
    nlinarith
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_eq : nu = volume := Measure.restrict_univ
  have hvol_le_nu : (volume : Measure E) ≤ nu := by rw [hnu_eq]
  have hnu_one : (volume : Measure E) ≤ (1 : ℝ≥0∞) • nu := by rw [one_smul]; exact hvol_le_nu
  let isoLp : Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) nu →L[ℝ]
      Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one
  let embVol : D1p0 volume ⊤ (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    isoLp.comp (D1p0.sobolevEmbeddingL hexp)
  let L_d1p0 := (talentiOrthogonalityLpCLM n p hp hpn hps2).comp embVol
  have hembVol_ae (u : D1p0 volume ⊤ (ENNReal.ofReal p)) :
      (embVol u : E → ℝ) =ᵐ[volume] (D1p0.sobolevEmbeddingL hexp u : E → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hnu_one (D1p0.sobolevEmbeddingL hexp u)
  have hLw : L_d1p0 w = 0 := by
    dsimp [L_d1p0]
    rw [talentiOrthogonalityLpCLM_apply_eq_zero_iff]
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · refine (integral_congr_ae ((hembVol_ae w).mono fun y hy ↦ by rw [hy])).trans horth.1
    · refine (integral_congr_ae ((hembVol_ae w).mono fun y hy ↦ by rw [hy])).trans horth.2.1
    · exact (integral_congr_ae ((hembVol_ae w).mono fun y hy ↦ by rw [hy])).trans (horth.2.2 i)
  have hex_approx (k : ℕ) := exists_mem_inf_ker_norm_sub_lt_of_dense
    (dense_range_flatOriginToD1p0ₗ hp hpn) L_d1p0 hLw
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  choose u_k hu_k_mem hLu_k hu_k_dist using hex_approx
  have hφ_ex (k : ℕ) : ∃ φ : flatOriginSubmodule n, flatOriginToD1p0ₗ hp hpn φ = u_k k :=
    hu_k_mem k
  choose φ_k hφ_k using hφ_ex
  have hu_k_lim : Tendsto u_k atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hu_k_dist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hgap_k (k : ℕ) :
      (p / 2) * talentiSpectralGap n p * talentiLinMass n p (embVol (u_k k)) ≤
        ∫ y : E, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
          ((u_k k).val y) := by
    have hval_ae : (embVol (u_k k) : E → ℝ) =ᵐ[volume] (φ_k k).val := by
      have h1 : (embVol (flatOriginToD1p0ₗ hp hpn (φ_k k)) : E → ℝ) =ᵐ[volume] (φ_k k).val :=
        (hembVol_ae _).trans (sobolevEmbeddingL_flatOriginToD1p0ₗ_ae hp hpn (φ_k k))
      rwa [hφ_k k] at h1
    have hgrad_ae : ((u_k k).val : E → E) =ᵐ[volume] gradient (φ_k k).val := by
      have h1 := coe_flatOriginToD1p0ₗ_ae hp hpn (φ_k k)
      rwa [hφ_k k] at h1
    have horth_φ := (talentiOrthogonalityLpCLM_apply_eq_zero_iff hp hpn hps2 (embVol (u_k k))).mp
      (hLu_k k)
    have hamp : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiAmpMode p y * (φ_k k).val y = 0 :=
      (integral_congr_ae (hval_ae.mono fun y hy ↦ by rw [hy])).symm.trans horth_φ.1
    have hdil : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiDilMode p y * (φ_k k).val y = 0 :=
      (integral_congr_ae (hval_ae.mono fun y hy ↦ by rw [hy])).symm.trans horth_φ.2.1
    have htrans (i : Fin n) : ∫ y : E, talentiProfile p y ^ (sobolevConjugate n p - 2) *
        talentiTransMode p i y * (φ_k k).val y = 0 :=
      (integral_congr_ae (hval_ae.mono fun y hy ↦ by rw [hy])).symm.trans (horth_φ.2.2 i)
    have hmass_eq : talentiLinMass n p (embVol (u_k k)) = talentiLinMass n p (φ_k k).val := by
      rw [talentiLinMass_def, talentiLinMass_def]
      congr 1; exact integral_congr_ae (hval_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have hstiff_eq : ∫ y : E, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
          ((u_k k).val y) =
        ∫ y : E, PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y)
          (gradient (φ_k k).val y) :=
      integral_congr_ae (hgrad_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hmass_eq, hstiff_eq]
    exact talenti_secondVar_spectral_gap_of_compactSupport_contDiff_of_two_le hp2 hpn
      (φ_k k).property.1 (φ_k k).property.2.1 hamp hdil htrans
  have hlhs_lim : Tendsto (fun k ↦ (p / 2) * talentiSpectralGap n p *
      talentiLinMass n p (embVol (u_k k))) atTop
      (𝓝 ((p / 2) * talentiSpectralGap n p *
        talentiLinMass n p (D1p0.sobolevEmbeddingL hexp w))) := by
    have h1 := tendsto_talentiLinMass_of_tendsto_Lp hp hpn hps2 (embVol.continuous.tendsto w
      |>.comp hu_k_lim)
    have hmass_w : talentiLinMass n p (embVol w) =
        talentiLinMass n p (D1p0.sobolevEmbeddingL hexp w) := by
      rw [talentiLinMass_def, talentiLinMass_def]
      congr 1; exact integral_congr_ae ((hembVol_ae w).mono fun y hy ↦ by dsimp only; rw [hy])
    rw [← hmass_w]
    exact h1.const_mul _
  exact le_of_tendsto_of_tendsto' hlhs_lim
    (tendsto_integral_pLaplaceSecondVar_of_two_le hp2 hpn hu_k_lim) hgap_k

end DensitySpectralGap

end TauCeti
