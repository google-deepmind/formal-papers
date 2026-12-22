/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.FugledeExtension
public import PaperLib.Analysis.Fourier.SpectralMeasure.MomentumBochner
public import PaperLib.Analysis.Fourier.SpectralMeasure.MomentumSpectralPair
public import PaperLib.Analysis.Fourier.SpectralMeasure.PairMeasure

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.PartitionOfUnity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Pedersen's Spectral Pair Theorem on Connected Open Sets

Proves the converse direction and equivalence in Pedersen's 1987 characterization of strongly
commuting self-adjoint momentum extensions on arbitrary (possibly infinite-measure) connected open
subsets $\Omega \subseteq \mathbb{R}^d$:

1. **Converse direction (`hasSpectralPairMeasure_of_isCommutingMomentumExtension_of_isConnected`)**:
   on any connected open set $\Omega \subseteq \mathbb{R}^d$ (with no finite-measure assumption),
   combining the local Bochner spectral measure construction
   (`local_repBochnerMeasure_construct_complex`) with a clopenness propagation argument and the
   Fourier uniqueness and approximation theorems from `MomentumSpectralPair` constructs a locally
   finite Borel measure $\mu$ such that `HasSpectralPairMeasure Ω μ`.
2. **Pedersen's equivalence and infinite-measure witnesses**:
   `hasMomentumExtensionProperty_iff_isUnboundedSpectralSet_of_isConnected`,
   `hasMomentumExtensionProperty_univ`, and `not_isUnboundedSpectralSet_halfLineSet`.

## Main declarations

* `MeasureTheory.hasSpectralPairMeasure_of_isCommutingMomentumExtension_of_isConnected`
* `MeasureTheory.hasMomentumExtensionProperty_iff_isUnboundedSpectralSet_of_isConnected`
* `MeasureTheory.hasMomentumExtensionProperty_univ`
* `MeasureTheory.not_isUnboundedSpectralSet_halfLineSet`

## References

* Piyali Chakraborty, Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of
  $\mathbb R$ in duality*, arXiv:2510.23754 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal FourierTransform InnerProductSpace
  LinearPMap Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

section Helpers

variable {d : ℕ}

private lemma fourier_eq_integral_expChar (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 f ξ = ∫ x, expChar ξ x * f x ∂volume := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, expChar_def]; congr 2; rw [real_inner_comm]; push_cast; ring

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : Lp ℂ 2 ν) : ‖f‖ ^ 2 = ∫ x, ‖(f : _ → ℂ) x‖ ^ 2 ∂ν := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def]
  change Complex.reCLM (∫ x, ⟪(f : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ ∂ν) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦
    inner_self_eq_norm_sq (𝕜 := ℂ) ((f : _ → ℂ) x)

private lemma memLp_toLp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [l2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private lemma fourier_const_mul_fn (c : ℂ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ c * f x) ξ = c * 𝓕 f ξ := by
  rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; ring

private lemma fourier_add_fn {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar, fourier_eq_integral_expChar]
  have hint1 : Integrable (fun x ↦ expChar ξ x * f x) volume :=
    hf.bdd_mul (continuous_expChar ξ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_expChar (ξ := ξ) (x := x)).le)
  have hint2 : Integrable (fun x ↦ expChar ξ x * g x) volume :=
    hg.bdd_mul (continuous_expChar ξ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_expChar (ξ := ξ) (x := x)).le)
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; ring

private lemma fourier_sub_fn {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  have h : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℂ) * g x := funext fun x ↦ by ring
  rw [h, fourier_add_fn hf (hg.const_mul _), fourier_const_mul_fn]
  ring

end Helpers

/-! ### 1. Converse direction: gluing local Bochner measures on connected open sets -/

section ConversePedersen

variable {d : ℕ}

private def negHomeomorph (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

private def negMeasurableEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  (negHomeomorph d).toMeasurableEquiv

private lemma fourier_translate_add (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (a ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ φ (x + a)) ξ = posExpChar a ξ * 𝓕 φ ξ := by
  rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar, ← integral_const_mul,
    ← integral_add_right_eq_self (fun x ↦ expChar ξ x * φ (x + a)) (-a)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [neg_add_cancel_right, expChar_def, expChar_def, posExpChar_eq_exp, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  simp only [inner_add_right, inner_neg_right, real_inner_comm ξ a]
  push_cast
  ring

private lemma inner_unitary_eq_integral_posExpChar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)}
    (hU : IsEuclideanUnitaryRep U) (u : E) (s t : EuclideanSpace ℝ (Fin d)) :
    ⟪U s u, U t u⟫_ℂ =
      ∫ ξ, star (posExpChar s ξ) * posExpChar t ξ
        ∂((momentumRepBochnerMeasure U u).map (negMeasurableEquiv d)) := by
  rw [inner_unitary_eq_integral_momentumRepBochnerMeasure hU u s t,
    integral_map_equiv (negMeasurableEquiv d) (fun ξ ↦ star (posExpChar s ξ) * posExpChar t ξ)]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  change expChar η t * star (expChar η s) = star (posExpChar s (-η)) * posExpChar t (-η)
  rw [posExpChar_def, posExpChar_def, expChar_neg_right, expChar_neg_right,
    expChar_neg_left, expChar_neg_left, star_star, star_star, expChar_comm η t,
    expChar_comm η s, mul_comm]

private lemma local_spectralMeasure_construct_pos {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
      IsLocallyFiniteMeasure μ ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, Continuous φ → tsupport φ ⊆ ball x₀ r →
        ∀ hφ_mem : MemLp φ 2 (volume.restrict Ω),
        (momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH) (hφ_mem.toLp φ)).map
            (negMeasurableEquiv d) =
          μ.withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 φ ξ‖ ^ 2)) := by
  obtain ⟨ν₀, _, hmain⟩ := local_repBochnerMeasure_construct_complex hopen hH hr hball3
  have hlf : IsLocallyFiniteMeasure (ν₀.map (negMeasurableEquiv d)) :=
    ⟨fun x ↦ ⟨((negHomeomorph d) ⁻¹' (ball (-x) 1)),
      ((negHomeomorph d).isOpen_preimage.mpr isOpen_ball).mem_nhds
        (by change -x ∈ ball (-x) 1; exact mem_ball_self zero_lt_one), ?_⟩⟩
  · refine ⟨ν₀.map (negMeasurableEquiv d), hlf, fun φ hφ_cont hφ_supp hφ_mem ↦ ?_⟩
    rw [hmain φ hφ_cont hφ_supp hφ_mem,
      MeasurableEquiv.map_withDensity (negMeasurableEquiv d) ν₀
        (fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2))]
    congr 1; funext ξ
    change ENNReal.ofReal (‖𝓕 φ (-(-ξ))‖ ^ 2) = ENNReal.ofReal (‖𝓕 φ ξ‖ ^ 2)
    rw [neg_neg]
  · rw [Measure.map_apply (negMeasurableEquiv d).measurable
      ((negHomeomorph d).isOpen_preimage.mpr isOpen_ball).measurableSet]
    have hpre : ((negMeasurableEquiv d : _) ⁻¹' ((negHomeomorph d) ⁻¹' ball (-x) 1)) =
        ball (-x) 1 := by
      ext y; change -(-y) ∈ ball (-x) 1 ↔ y ∈ ball (-x) 1; rw [neg_neg]
    rw [hpre]
    exact (isCompact_closedBall (-x) 1).measure_lt_top.trans_le'
      (measure_mono ball_subset_closedBall)

private lemma memLp_fourier_of_ball {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin d) → (Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ ball x₀ r)
    (hφ_mem : MemLp φ 2 (volume.restrict Ω))
    (hmeas : (momentumRepBochnerMeasure U (hφ_mem.toLp φ)).map (negMeasurableEquiv d) =
      μ.withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 φ ξ‖ ^ 2))) :
    MemLp (𝓕 φ) 2 μ := by
  have hφ_comp : HasCompactSupport φ :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport φ)
      (hφ_supp.trans ball_subset_closedBall)
  have hF_cont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hφ_cont.integrable_of_hasCompactSupport hφ_comp)
  refine (memLp_two_iff_integrable_sq_norm hF_cont.aestronglyMeasurable).mpr
    ⟨(hF_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hfn : (fun ξ ↦ ‖‖𝓕 φ ξ‖ ^ 2‖ₑ) = fun ξ ↦ ENNReal.ofReal (‖𝓕 φ ξ‖ ^ 2) :=
    funext fun ξ ↦ Real.eNorm_of_nonneg (sq_nonneg _)
  have : IsFiniteMeasure
      ((momentumRepBochnerMeasure U (hφ_mem.toLp φ)).map (negMeasurableEquiv d)) :=
    Measure.isFiniteMeasure_map _ _
  rw [hfn, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmeas]
  exact measure_lt_top _ _

private lemma memLp_posExpChar_mul {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (t : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 ν) :
    MemLp (fun ξ ↦ posExpChar t ξ * f ξ) 2 ν :=
  hf.mono ((measurable_posExpChar t).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ by rw [norm_mul, norm_posExpChar, one_mul])

private def multPosExpChar (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_posExpChar_mul t (Lp.memLp g)).toLp
        (fun ξ ↦ posExpChar t ξ * (g : _ → ℂ) ξ)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_posExpChar_mul t (Lp.memLp (g₁ + g₂))).coeFn_toLp,
          Lp.coeFn_add ((memLp_posExpChar_mul t (Lp.memLp g₁)).toLp _)
            ((memLp_posExpChar_mul t (Lp.memLp g₂)).toLp _),
          (memLp_posExpChar_mul t (Lp.memLp g₁)).coeFn_toLp,
          (memLp_posExpChar_mul t (Lp.memLp g₂)).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        rw [RingHom.id_apply]
        filter_upwards [(memLp_posExpChar_mul t (Lp.memLp (c • g))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_posExpChar_mul t (Lp.memLp g)).toLp _),
          (memLp_posExpChar_mul t (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_smul c g] with ξ h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]
        ring }
    1 fun g ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(memLp_posExpChar_mul t (Lp.memLp g)).toLp
          (fun ξ ↦ posExpChar t ξ * (g : _ → ℂ) ξ)‖ ^ 2 = ‖g‖ ^ 2 := by
        rw [memLp_toLp_norm_sq_eq_integral, l2_norm_sq_eq_integral]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only; rw [norm_mul, norm_posExpChar, one_mul]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

private lemma multPosExpChar_coeFn (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) (g : Lp ℂ 2 μ) :
    (multPosExpChar μ t g : _ → ℂ) =ᵐ[μ] fun ξ ↦ posExpChar t ξ * (g : _ → ℂ) ξ :=
  (memLp_posExpChar_mul t (Lp.memLp g)).coeFn_toLp

private lemma multPosExpChar_zero (μ : Measure (EuclideanSpace ℝ (Fin d))) (g : Lp ℂ 2 μ) :
    multPosExpChar μ 0 g = g := by
  apply Lp.ext
  filter_upwards [multPosExpChar_coeFn μ 0 g] with ξ hξ
  rw [hξ, posExpChar_zero_left, one_mul]

private lemma multPosExpChar_add (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (t₁ t₂ : EuclideanSpace ℝ (Fin d)) (g : Lp ℂ 2 μ) :
    multPosExpChar μ (t₁ + t₂) g = multPosExpChar μ t₁ (multPosExpChar μ t₂ g) := by
  apply Lp.ext
  filter_upwards [multPosExpChar_coeFn μ (t₁ + t₂) g,
    multPosExpChar_coeFn μ t₁ (multPosExpChar μ t₂ g),
    multPosExpChar_coeFn μ t₂ g] with ξ h1 h2 h3
  rw [h1, h2, h3, posExpChar_add_left, mul_assoc]

private lemma inner_unitary_eq_integral_ball {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hconstruct : ∀ χ : EuclideanSpace ℝ (Fin d) → ℂ, Continuous χ → tsupport χ ⊆ ball x₀ r →
      ∀ hχ_mem : MemLp χ 2 (volume.restrict Ω),
      (momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH) (hχ_mem.toLp χ)).map
          (negMeasurableEquiv d) =
        μ.withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 χ ξ‖ ^ 2)))
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ ball x₀ r)
    (hφ_mem : MemLp φ 2 (volume.restrict Ω))
    (hψ_cont : Continuous ψ) (hψ_supp : tsupport ψ ⊆ ball x₀ r)
    (hψ_mem : MemLp ψ 2 (volume.restrict Ω))
    (s t : EuclideanSpace ℝ (Fin d)) :
    ⟪unitaryRepOfMomentumExtension hH s (hφ_mem.toLp φ),
        unitaryRepOfMomentumExtension hH t (hψ_mem.toLp ψ)⟫_ℂ =
      ∫ ξ, star (posExpChar s ξ * 𝓕 φ ξ) * (posExpChar t ξ * 𝓕 ψ ξ) ∂μ := by
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  let δ := t - s
  have hshift : ⟪U s (hφ_mem.toLp φ), U t (hψ_mem.toLp ψ)⟫_ℂ =
      ⟪hφ_mem.toLp φ, U δ (hψ_mem.toLp ψ)⟫_ℂ := by
    rw [← hU.inner_map_map s (hφ_mem.toLp φ) (U δ (hψ_mem.toLp ψ)),
      ← mul_apply_eq_comp, ← hU.map_add, add_sub_cancel]
  have hφ_comp : HasCompactSupport φ := (isCompact_closedBall x₀ r).of_isClosed_subset
    (isClosed_tsupport φ) (hφ_supp.trans ball_subset_closedBall)
  have hψ_comp : HasCompactSupport ψ := (isCompact_closedBall x₀ r).of_isClosed_subset
    (isClosed_tsupport ψ) (hψ_supp.trans ball_subset_closedBall)
  have hFφ_mem := memLp_fourier_of_ball hφ_cont hφ_supp hφ_mem (hconstruct φ hφ_cont hφ_supp hφ_mem)
  have hFψ_mem := memLp_fourier_of_ball hψ_cont hψ_supp hψ_mem (hconstruct ψ hψ_cont hψ_supp hψ_mem)
  let u := hφ_mem.toLp φ
  let w := hψ_mem.toLp ψ
  let p₁ := hFφ_mem.toLp (𝓕 φ)
  let p₂ := hFψ_mem.toLp (𝓕 ψ)
  have hdiag (c : ℂ) : ⟪u + c • w, U δ (u + c • w)⟫_ℂ =
      ⟪p₁ + c • p₂, multPosExpChar μ δ (p₁ + c • p₂)⟫_ℂ := by
    let χ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ φ x + c * ψ x
    have hχ_cont : Continuous χ := hφ_cont.add (continuous_const.mul hψ_cont)
    have hχ_supp : tsupport χ ⊆ ball x₀ r := (tsupport_add φ (fun x ↦ c * ψ x)).trans
      (union_subset hφ_supp (tsupport_mul_subset_right.trans hψ_supp))
    have hχ_mem : MemLp χ 2 (volume.restrict Ω) := hφ_mem.add (hψ_mem.const_mul c)
    have hχ_comp : HasCompactSupport χ := (isCompact_closedBall x₀ r).of_isClosed_subset
      (isClosed_tsupport χ) (hχ_supp.trans ball_subset_closedBall)
    have hFχ_cont : Continuous (𝓕 χ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (hχ_cont.integrable_of_hasCompactSupport hχ_comp)
    have hFχ_eq : 𝓕 χ = fun ξ ↦ 𝓕 φ ξ + c * 𝓕 ψ ξ := funext fun ξ ↦ by
      rw [fourier_add_fn (hφ_cont.integrable_of_hasCompactSupport hφ_comp)
        ((hψ_cont.integrable_of_hasCompactSupport hψ_comp).const_mul c) ξ, fourier_const_mul_fn]
    have hFχ_mem := memLp_fourier_of_ball hχ_cont hχ_supp hχ_mem
      (hconstruct χ hχ_cont hχ_supp hχ_mem)
    have hχ_lp : hχ_mem.toLp χ = u + c • w := by
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]; rfl
    have hFχ_lp : hFχ_mem.toLp (𝓕 χ) = p₁ + c • p₂ := by
      apply Lp.ext
      filter_upwards [hFχ_mem.coeFn_toLp, Lp.coeFn_add p₁ (c • p₂), hFφ_mem.coeFn_toLp,
        Lp.coeFn_smul c p₂, hFψ_mem.coeFn_toLp] with ξ h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, smul_eq_mul, h5, hFχ_eq]
    have h0 : hχ_mem.toLp χ = U 0 (hχ_mem.toLp χ) := by
      change hχ_mem.toLp χ = unitaryRepOfMomentumExtension hH 0 (hχ_mem.toLp χ)
      rw [hU.map_zero, one_apply_eq_self]
    have hL : ⟪hχ_mem.toLp χ, U δ (hχ_mem.toLp χ)⟫_ℂ =
        ∫ ξ, star (𝓕 χ ξ) * (posExpChar δ ξ * 𝓕 χ ξ) ∂μ := by
      conv_lhs => rw [h0]
      rw [← mul_apply_eq_comp, ← hU.map_add, add_zero,
        inner_unitary_eq_integral_posExpChar hU (hχ_mem.toLp χ) 0 δ,
        hconstruct χ hχ_cont hχ_supp hχ_mem,
        show (fun ξ ↦ star (posExpChar 0 ξ) * posExpChar δ ξ) = posExpChar δ from
          funext fun ξ ↦ by simp,
        integral_withDensity_eq_integral_toReal_smul
          (hFχ_cont.measurable.norm.pow_const 2).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (g := posExpChar δ)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
      push_cast
      rw [← Complex.conj_mul', ← Complex.star_def]
      ring
    rw [hχ_lp] at hL
    refine hL.trans ?_
    rw [← hFχ_lp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFχ_mem.coeFn_toLp, multPosExpChar_coeFn μ δ (hFχ_mem.toLp (𝓕 χ))] with ξ h1 h2
    rw [h2, h1, RCLike.inner_apply, mul_comm, Complex.star_def]
  have hpol_U := inner_map_polarization (U δ).toLinearMap u w
  have hpol_M := inner_map_polarization (multPosExpChar μ δ).toLinearMap p₁ p₂
  change ⟪(U δ) w, u⟫_ℂ = _ at hpol_U
  change ⟪(multPosExpChar μ δ) p₂, p₁⟫_ℂ = _ at hpol_M
  simp only [ContinuousLinearMap.coe_coe] at hpol_U hpol_M
  have hadd_u_w : ⟪U δ (u + w), u + w⟫_ℂ =
      ⟪multPosExpChar μ δ (p₁ + p₂), p₁ + p₂⟫_ℂ := by
    simpa [inner_conj_symm] using congrArg star (hdiag 1)
  have hsub_u_w : ⟪U δ (u - w), u - w⟫_ℂ =
      ⟪multPosExpChar μ δ (p₁ - p₂), p₁ - p₂⟫_ℂ := by
    simpa [sub_eq_add_neg, inner_conj_symm] using congrArg star (hdiag (-1))
  have hadd_I : ⟪U δ (u + Complex.I • w), u + Complex.I • w⟫_ℂ =
      ⟪multPosExpChar μ δ (p₁ + Complex.I • p₂), p₁ + Complex.I • p₂⟫_ℂ := by
    simpa [inner_conj_symm] using congrArg star (hdiag Complex.I)
  have hsub_I : ⟪U δ (u - Complex.I • w), u - Complex.I • w⟫_ℂ =
      ⟪multPosExpChar μ δ (p₁ - Complex.I • p₂), p₁ - Complex.I • p₂⟫_ℂ := by
    simpa [sub_eq_add_neg, ← neg_smul, inner_conj_symm] using congrArg star (hdiag (-Complex.I))
  have hwu : ⟪U δ w, u⟫_ℂ = ⟪multPosExpChar μ δ p₂, p₁⟫_ℂ := by
    rw [hpol_U, hpol_M, hadd_u_w, hsub_u_w, hadd_I, hsub_I]
  have hinner_eq : ⟪u, U δ w⟫_ℂ = ⟪p₁, multPosExpChar μ δ p₂⟫_ℂ := by
    simpa [inner_conj_symm] using congrArg star hwu
  rw [hshift, hinner_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hFφ_mem.coeFn_toLp, multPosExpChar_coeFn μ δ p₂,
    hFψ_mem.coeFn_toLp] with ξ h1 h2 h3
  have hpos_sub : posExpChar δ ξ = star (posExpChar s ξ) * posExpChar t ξ := by
    dsimp only [δ]
    rw [sub_eq_add_neg, add_comm, posExpChar_add_left, star_posExpChar, posExpChar_neg_left]
  rw [h2, h1, h3, RCLike.inner_apply, hpos_sub, star_mul']
  simp only [Complex.star_def]
  ring

private lemma local_translate_toLp {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {y z : EuclideanSpace ℝ (Fin d)} {r ρ : ℝ}
    (hball4 : ball y (4 * r) ⊆ Ω) (hz : z ∈ ball y r) (hρr : ρ ≤ r)
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ ball y ρ)
    (hφ_mem : MemLp φ 2 (volume.restrict Ω)) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ φ (x + (y - z))
    ∃ hψ_mem : MemLp ψ 2 (volume.restrict Ω),
      Continuous ψ ∧ tsupport ψ ⊆ ball z ρ ∧
      unitaryRepOfMomentumExtension hH (z - y) (hψ_mem.toLp ψ) = hφ_mem.toLp φ := by
  intro ψ
  have hdist_zy : dist z y < r := mem_ball.mp hz
  have hr : 0 < r := dist_nonneg.trans_lt hdist_zy
  have hball3_z : closedBall z (3 * r) ⊆ Ω := fun w hw ↦ hball4 (mem_ball.mpr <| by
    calc dist w y ≤ dist w z + dist z y := dist_triangle w z y
      _ < 3 * r + r := add_lt_add_of_le_of_lt (mem_closedBall.mp hw) hdist_zy
      _ = 4 * r := by ring)
  have hψ_cont : Continuous ψ := hφ_cont.comp (continuous_id.add continuous_const)
  have hψ_supp : tsupport ψ ⊆ ball z ρ := by
    have hsub : tsupport ψ ⊆ {x | x + (y - z) ∈ tsupport φ} :=
      closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ hx (by simp [ψ, h0]))
        ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const))
    intro x hx
    have hmem := hφ_supp (hsub hx)
    rw [mem_ball, dist_eq_norm, show x + (y - z) - y = x - z by abel] at hmem
    simpa [mem_ball, dist_eq_norm] using hmem
  have hψ_comp : HasCompactSupport ψ := (isCompact_closedBall z ρ).of_isClosed_subset
    (isClosed_tsupport ψ) (hψ_supp.trans ball_subset_closedBall)
  have hψ_mem : MemLp ψ 2 (volume.restrict Ω) :=
    (hψ_cont.memLp_of_hasCompactSupport hψ_comp).mono_measure Measure.restrict_le_self
  have hψ_supp_r : tsupport ψ ⊆ ball z r := hψ_supp.trans (ball_subset_ball hρr)
  have hu_supp : ∀ᵐ x ∂volume.restrict Ω, x ∉ ball z r → (hψ_mem.toLp ψ : _ → ℂ) x = 0 := by
    filter_upwards [hψ_mem.coeFn_toLp] with x hx hxB
    rw [hx, image_eq_zero_of_notMem_tsupport fun hc ↦ hxB (hψ_supp_r hc)]
  have htrans := unitaryRep_ae_eq_indicator_translate hopen hH hr hball3_z (hψ_mem.toLp ψ) hu_supp
    (by simpa [mem_ball_zero_iff, dist_eq_norm] using hdist_zy)
  have hshift_coe : ∀ᵐ x ∂volume, x + (z - y) ∈ Ω →
      (hψ_mem.toLp ψ : _ → ℂ) (x + (z - y)) = ψ (x + (z - y)) :=
    (measurePreserving_add_right volume (z - y)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hopen.measurableSet).mp hψ_mem.coeFn_toLp)
  refine ⟨hψ_mem, hψ_cont, hψ_supp, Lp.ext ?_⟩
  filter_upwards [htrans, ae_restrict_of_ae hshift_coe, hφ_mem.coeFn_toLp] with x hx1 hx2 hx3
  rw [hx1, hx3]
  by_cases hxt : x + (z - y) ∈ Ω
  · rw [indicator_of_mem hxt, hx2 hxt]
    dsimp only [ψ]; rw [show x + (z - y) + (y - z) = x by abel]
  · rw [indicator_of_notMem hxt]
    symm
    refine image_eq_zero_of_notMem_tsupport fun hc ↦ hxt (hball3_z <| mem_closedBall.mpr ?_)
    have hxz : x + (z - y) ∈ ball z r := by
      rw [mem_ball, dist_eq_norm, show x + (z - y) - z = x - y by abel]
      exact (mem_ball.mp (hφ_supp hc)).trans_le hρr
    exact (mem_ball.mp hxz).le.trans (by linarith)

private def ccSubmodule (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict Ω)) where
  carrier := {u | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℂ) (_ : Continuous φ)
    (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω)
    (hφ : MemLp φ 2 (volume.restrict Ω)), u = hφ.toLp φ}
  zero_mem' := ⟨0, continuous_zero, HasCompactSupport.zero, by simp, MemLp.zero,
    Lp.ext ((Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).trans
      (MemLp.zero (p := 2) (μ := volume.restrict Ω)).coeFn_toLp.symm)⟩
  add_mem' := by
    rintro u₁ u₂ ⟨φ₁, hφ₁c, hφ₁k, hφ₁s, hφ₁m, rfl⟩ ⟨φ₂, hφ₂c, hφ₂k, hφ₂s, hφ₂m, rfl⟩
    refine ⟨φ₁ + φ₂, hφ₁c.add hφ₂c, hφ₁k.add hφ₂k,
      (tsupport_add φ₁ φ₂).trans (union_subset hφ₁s hφ₂s), hφ₁m.add hφ₂m,
      (hφ₁m.toLp_add hφ₂m).symm⟩
  smul_mem' := by
    rintro c u ⟨φ, hφc, hφk, hφs, hφm, rfl⟩
    refine ⟨c • φ, continuous_const.mul hφc, hφk.smul_left,
      (tsupport_smul_subset_right (fun _ ↦ c) φ).trans hφs, hφm.const_smul c,
      (hφm.toLp_const_smul c).symm⟩

private lemma ccSubmodule_topologicalClosure_eq_top {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) : (ccSubmodule Ω).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have hloc : LocallyIntegrableOn (f : EuclideanSpace ℝ (Fin d) → ℂ) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (Lp.memLp f |>.locallyIntegrable one_le_two)
  have hae : ∀ᵐ x ∂volume, x ∈ Ω → (f : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
    refine hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun g hg_diff hg_comp hg_supp ↦ ?_
    let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
    have hφ_cont : Continuous φ := Complex.ofRealCLM.continuous.comp hg_diff.continuous
    have hφ_comp : HasCompactSupport φ := hg_comp.comp_left Complex.ofReal_zero
    have hφ_supp : tsupport φ ⊆ Ω := (tsupport_comp_subset Complex.ofReal_zero g).trans hg_supp
    have hφ_mem : MemLp φ 2 (volume.restrict Ω) :=
      (hφ_cont.memLp_of_hasCompactSupport hφ_comp).mono_measure Measure.restrict_le_self
    have hinner0 : ⟪hφ_mem.toLp φ, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ ⟨φ, hφ_cont, hφ_comp, hφ_supp, hφ_mem, rfl⟩
    rw [L2.inner_def] at hinner0
    have hrestr : ∫ x in Ω, ⟪(hφ_mem.toLp φ : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ ∂volume =
        ∫ x in Ω, g x • (f : _ → ℂ) x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
      change starRingEnd ℂ (g x : ℂ) * (f : _ → ℂ) x = g x • (f : _ → ℂ) x
      rw [Complex.conj_ofReal, Complex.real_smul]
    rw [hrestr, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxΩ (hg_supp hc), zero_smul]] at hinner0
    exact hinner0
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' hopen.measurableSet).mpr hae,
    Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx h0
  rw [hx, h0, Pi.zero_apply]

private abbrev CcBall (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ) :=
  {φ : EuclideanSpace ℝ (Fin d) → ℂ // Continuous φ ∧ tsupport φ ⊆ ball x₀ r₀}

private theorem memLp_ccBall {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    {r₀ : ℝ} (φ : CcBall x₀ r₀) : MemLp φ.val 2 (volume.restrict Ω) :=
  (φ.property.1.memLp_of_hasCompactSupport ((isCompact_closedBall x₀ r₀).of_isClosed_subset
    (isClosed_tsupport _) (φ.property.2.trans ball_subset_closedBall))).mono_measure
    Measure.restrict_le_self

private lemma subset_local_ball_of_isConnected {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω)
    (hconn : IsConnected Ω) {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hx₀ : x₀ ∈ Ω) (hball₀ : ball x₀ r₀ ⊆ Ω)
    (Q : (EuclideanSpace ℝ (Fin d) → ℂ) → Prop)
    (hQ_base : ∀ φ, Continuous φ → tsupport φ ⊆ ball x₀ r₀ → Q φ)
    (hQ_shift : ∀ (y z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ),
      ball y (4 * r) ⊆ Ω → z ∈ ball y r → 0 < ρ → ρ ≤ r →
      (∀ ψ, Continuous ψ → tsupport ψ ⊆ ball z ρ → Q ψ) →
      ∀ φ, Continuous φ → tsupport φ ⊆ ball y ρ → Q φ) :
    ∀ x ∈ Ω, ∃ ε > 0, ball x ε ⊆ Ω ∧ ∀ φ, Continuous φ → tsupport φ ⊆ ball x ε → Q φ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ Ω | ∃ ε > 0, ball x ε ⊆ Ω ∧ ∀ φ, Continuous φ → tsupport φ ⊆ ball x ε → Q φ}
  have hx₀S : x₀ ∈ S := ⟨hx₀, r₀, hr₀, hball₀, hQ_base⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨_, ε, hε, hεΩ, hεQ⟩
    refine ⟨ε, hε, fun y hy ↦ ⟨hεΩ hy, ε - dist y x, sub_pos.mpr (mem_ball.mp hy),
      fun w hw ↦ hεΩ (mem_ball.mpr ((dist_triangle w y x).trans_lt (by
        linarith [mem_ball.mp hw]))),
      fun φ hφc hφs ↦ hεQ φ hφc (hφs.trans (ball_subset_ball' (by
        linarith [mem_ball.mp hy])))⟩⟩
  have hΩS_open : IsOpen (Ω \ S) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyΩ, hyS⟩
    obtain ⟨R, _, hballR⟩ := Metric.isOpen_iff.mp hopen y hyΩ
    let r := R / 4
    have hr : 0 < r := by positivity
    have hball4 : ball y (4 * r) ⊆ Ω := by
      simpa [r, show 4 * (R / 4) = R by ring] using hballR
    refine ⟨r, hr, fun z hz ↦ ⟨hball4 (mem_ball.mpr ((mem_ball.mp hz).trans (by linarith))),
      fun ⟨_, ε, hε, _, hεQ⟩ ↦ hyS ⟨hyΩ, min ε r, lt_min hε hr, fun q hq ↦
        hball4 (mem_ball.mpr ((mem_ball.mp hq).trans_le ((min_le_right ε r).trans (by linarith)))),
        hQ_shift y z r (min ε r) hball4 hz (lt_min hε hr) (min_le_right ε r)
          (fun ψ hψc hψs ↦ hεQ ψ hψc (hψs.trans (ball_subset_ball (min_le_left ε r))))⟩⟩⟩
  have hΩ_sub_S : Ω ⊆ S := by
    rcases hconn.isPreconnected.subset_or_subset hS_open hΩS_open disjoint_sdiff_self_right
      fun x hx ↦ by by_cases hxS : x ∈ S <;> [exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩]
      with h1 | h2
    · exact h1
    · exact absurd (h2 hx₀) (fun h ↦ h.2 hx₀S)
  exact fun x hx ↦ (hΩ_sub_S hx).2

private lemma forall_cc_of_local_ball {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    (hconn : IsConnected Ω) {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hx₀ : x₀ ∈ Ω) (hball₀ : ball x₀ r₀ ⊆ Ω)
    (Q : (EuclideanSpace ℝ (Fin d) → ℂ) → Prop)
    (hQ_zero : Q 0)
    (hQ_add : ∀ φ₁ φ₂, Continuous φ₁ → HasCompactSupport φ₁ → tsupport φ₁ ⊆ Ω →
      Continuous φ₂ → HasCompactSupport φ₂ → tsupport φ₂ ⊆ Ω → Q φ₁ → Q φ₂ → Q (φ₁ + φ₂))
    (hQ_base : ∀ φ, Continuous φ → tsupport φ ⊆ ball x₀ r₀ → Q φ)
    (hQ_shift : ∀ (y z : EuclideanSpace ℝ (Fin d)) (r ρ : ℝ),
      ball y (4 * r) ⊆ Ω → z ∈ ball y r → 0 < ρ → ρ ≤ r →
      (∀ ψ, Continuous ψ → tsupport ψ ⊆ ball z ρ → Q ψ) →
      ∀ φ, Continuous φ → tsupport φ ⊆ ball y ρ → Q φ) :
    ∀ φ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω → Q φ := by
  have hloc := subset_local_ball_of_isConnected hopen hconn hr₀ hx₀ hball₀ Q hQ_base hQ_shift
  intro φ hφc hφk hφs
  have hcov : ∀ x : tsupport φ, ∃ ε > 0, ball x.val ε ⊆ Ω ∧
      ∀ ψ, Continuous ψ → tsupport ψ ⊆ ball x.val ε → Q ψ := fun x ↦ hloc x.val (hφs x.property)
  choose ε hε_pos hε_Ω hε_Q using hcov
  obtain ⟨fin, hfin⟩ := hφk.isCompact.elim_finite_subcover (fun x : tsupport φ ↦ ball x.val (ε x))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hε_pos _)⟩)
  let e : Fin fin.card ≃ fin := fin.equivFin.symm
  let Ucov : Fin fin.card → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ ball (e i).val.val (ε (e i).val)
  have hUcov_sub : tsupport φ ⊆ ⋃ i, Ucov i := fun x hx ↦ by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hfin hx)
    refine mem_iUnion.mpr ⟨fin.equivFin ⟨a, ha⟩, ?_⟩
    change x ∈ ball (e (fin.equivFin ⟨a, ha⟩)).val.val (ε (e (fin.equivFin ⟨a, ha⟩)).val)
    have heq : e (fin.equivFin ⟨a, ha⟩) = ⟨a, ha⟩ := fin.equivFin.symm_apply_apply _
    rw [heq]; exact hxa
  obtain ⟨χ, hχ_supp, hχ_sum, _, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun _ ↦ isOpen_ball) hφk.isCompact hUcov_sub
  let piece : Fin fin.card → EuclideanSpace ℝ (Fin d) → ℂ := fun i x ↦ (χ i x : ℂ) * φ x
  have hpiece (i : Fin fin.card) : Continuous (piece i) ∧ HasCompactSupport (piece i) ∧
      tsupport (piece i) ⊆ Ω ∧ Q (piece i) := by
    have hs : tsupport (piece i) ⊆ ball (e i).val.val (ε (e i).val) :=
      tsupport_mul_subset_left.trans ((tsupport_comp_subset Complex.ofReal_zero (χ i)).trans
        (hχ_supp i))
    have hc : Continuous (piece i) := (Complex.ofRealCLM.continuous.comp (χ i).continuous).mul hφc
    exact ⟨hc, hφk.mul_left, hs.trans (hε_Ω (e i).val), hε_Q (e i).val (piece i) hc hs⟩
  have hsum_eq : φ = fun x ↦ ∑ i : Fin fin.card, piece i x := funext fun x ↦ by
    dsimp only [piece]; rw [← Finset.sum_mul]
    by_cases hxT : x ∈ tsupport φ
    · have h1R : ∑ i : Fin fin.card, χ i x = 1 := by simpa [Finset.sum_apply] using hχ_sum hxT
      rw [show (∑ i : Fin fin.card, (χ i x : ℂ)) = 1 from by exact_mod_cast h1R, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxT, mul_zero]
  rw [hsum_eq]
  have hfinset : ∀ S : Finset (Fin fin.card),
      Continuous (fun x ↦ ∑ i ∈ S, piece i x) ∧
      HasCompactSupport (fun x ↦ ∑ i ∈ S, piece i x) ∧
      tsupport (fun x ↦ ∑ i ∈ S, piece i x) ⊆ Ω ∧
      Q (fun x ↦ ∑ i ∈ S, piece i x) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨continuous_zero, HasCompactSupport.zero, by simp, ?_⟩
      simpa [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) = 0 from rfl] using hQ_zero
    | @insert i S hi ih =>
      have hfn : (fun x ↦ ∑ j ∈ insert i S, piece j x) =
          piece i + fun x ↦ ∑ j ∈ S, piece j x := funext fun x ↦ by simp [Finset.sum_insert hi]
      rw [hfn]
      exact ⟨(hpiece i).1.add ih.1, (hpiece i).2.1.add ih.2.1,
        (tsupport_add _ _).trans (union_subset (hpiece i).2.2.1 ih.2.2.1),
        hQ_add _ _ (hpiece i).1 (hpiece i).2.1 (hpiece i).2.2.1 ih.1 ih.2.1 ih.2.2.1
          (hpiece i).2.2.2 ih.2.2.2⟩
  exact (hfinset Finset.univ).2.2.2

private lemma denseRange_unitaryBall_linearCombination {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hx₀ : x₀ ∈ Ω) (hball₀ : ball x₀ r₀ ⊆ Ω) :
    DenseRange (Finsupp.linearCombination ℂ (fun p : EuclideanSpace ℝ (Fin d) × CcBall x₀ r₀ ↦
      unitaryRepOfMomentumExtension hH p.1 ((memLp_ccBall p.2).toLp p.2.val))) := by
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  let v : EuclideanSpace ℝ (Fin d) × CcBall x₀ r₀ → Lp ℂ 2 (volume.restrict Ω) :=
    fun p ↦ U p.1 ((memLp_ccBall p.2).toLp p.2.val)
  let K : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 (volume.restrict Ω))) :=
    Submodule.isClosed_topologicalClosure _
  have hK_U (t : EuclideanSpace ℝ (Fin d)) {u : Lp ℂ 2 (volume.restrict Ω)} (hu : u ∈ K) :
      U t u ∈ K := by
    refine (closure_minimal (fun w hw ↦ ?_) (hK_closed.preimage (U t).continuous)) hu
    change U t w ∈ K
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨⟨s, φ⟩, rfl⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(t + s, φ), ?_⟩)
      dsimp only [v, U]; rw [hU.map_add, mul_apply_eq_comp]
    | zero => rw [map_zero]; exact K.zero_mem
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact K.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact K.smul_mem c ih
  have hQ_all : ∀ φ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ hφ : MemLp φ 2 (volume.restrict Ω), hφ.toLp φ ∈ K := by
    refine forall_cc_of_local_ball hopen hconn hr₀ hx₀ hball₀ _ ?_ ?_ ?_ ?_
    · intro h0
      rw [show h0.toLp 0 = 0 from Lp.ext (h0.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 _).symm)]
      exact K.zero_mem
    · intro φ₁ φ₂ h1c h1k _ h2c h2k _ h1 h2 h12
      have hφ₁ : MemLp φ₁ 2 (volume.restrict Ω) :=
        (h1c.memLp_of_hasCompactSupport h1k).mono_measure Measure.restrict_le_self
      have hφ₂ : MemLp φ₂ 2 (volume.restrict Ω) :=
        (h2c.memLp_of_hasCompactSupport h2k).mono_measure Measure.restrict_le_self
      rw [hφ₁.toLp_add hφ₂]
      exact K.add_mem (h1 hφ₁) (h2 hφ₂)
    · intro φ hφc hφs hφm
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(0, ⟨φ, hφc, hφs⟩), ?_⟩)
      change unitaryRepOfMomentumExtension hH 0 _ = hφm.toLp φ
      rw [hU.map_zero, one_apply_eq_self]
    · intro y z r ρ hball4 hz _ hρr hψQ φ hφc hφs hφm
      obtain ⟨hψ_mem, hψc, hψs, htrans⟩ :=
        local_translate_toLp hopen hH hball4 hz hρr hφc hφs hφm
      rw [← htrans]
      exact hK_U (z - y) (hψQ _ hψc hψs hψ_mem)
  have hcc_le : ccSubmodule Ω ≤ K := by
    rintro u ⟨φ, hφc, hφk, hφs, hφm, hu_eq⟩
    rw [hu_eq]
    exact hQ_all φ hφc hφk hφs hφm
  have hK_top : K = ⊤ := top_unique <| by
    rw [← ccSubmodule_topologicalClosure_eq_top hopen]
    exact Submodule.topologicalClosure_minimal _ hcc_le hK_closed
  rw [denseRange_iff_closure_range, ← LinearMap.coe_range, Finsupp.range_linearCombination,
    ← Submodule.topologicalClosure_coe]
  exact Set.eq_univ_iff_forall.mpr fun u ↦ by change u ∈ K; rw [hK_top]; trivial

/-- **Pedersen's theorem (converse direction, 1987)**: every strongly commuting self-adjoint
momentum extension on a connected open subset $\Omega \subseteq \mathbb{R}^d$ (with no
finite-measure assumption on $\Omega$) admits a locally finite spectral pair measure $\mu$ on
$\mathbb{R}^d$ (`HasSpectralPairMeasure Ω μ`). -/
theorem hasSpectralPairMeasure_of_isCommutingMomentumExtension_of_isConnected
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), HasSpectralPairMeasure Ω μ := by
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨R₀, _, hballR₀⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  let r₀ : ℝ := R₀ / 4
  have hr₀ : 0 < r₀ := by positivity
  have hball3 : closedBall x₀ (3 * r₀) ⊆ Ω := fun x hx ↦
    hballR₀ (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp only [r₀]; linarith)))
  have hball₀ : ball x₀ r₀ ⊆ Ω := fun x hx ↦
    hball3 (mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by linarith)))
  obtain ⟨μ, hμ_loc, hconstruct⟩ := local_spectralMeasure_construct_pos hopen hH hr₀ hball3
  have hF_mem (φ : CcBall x₀ r₀) : MemLp (𝓕 φ.val) 2 μ :=
    memLp_fourier_of_ball φ.property.1 φ.property.2 (memLp_ccBall φ)
      (hconstruct φ.val φ.property.1 φ.property.2 (memLp_ccBall φ))
  let v : EuclideanSpace ℝ (Fin d) × CcBall x₀ r₀ → Lp ℂ 2 (volume.restrict Ω) :=
    fun p ↦ U p.1 ((memLp_ccBall p.2).toLp p.2.val)
  let w : EuclideanSpace ℝ (Fin d) × CcBall x₀ r₀ → Lp ℂ 2 μ :=
    fun p ↦ multPosExpChar μ p.1 ((hF_mem p.2).toLp (𝓕 p.2.val))
  let e := Finsupp.linearCombination ℂ v
  let f := Finsupp.linearCombination ℂ w
  have h_dense : DenseRange e :=
    denseRange_unitaryBall_linearCombination hopen hconn hH hr₀ hx₀ hball₀
  have hinner_vw (p₁ p₂ : EuclideanSpace ℝ (Fin d) × CcBall x₀ r₀) :
      ⟪v p₁, v p₂⟫_ℂ = ⟪w p₁, w p₂⟫_ℂ := by
    rw [inner_unitary_eq_integral_ball hH hconstruct p₁.2.property.1 p₁.2.property.2
      (memLp_ccBall p₁.2) p₂.2.property.1 p₂.2.property.2 (memLp_ccBall p₂.2) p₁.1 p₂.1,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [multPosExpChar_coeFn μ p₁.1 ((hF_mem p₁.2).toLp (𝓕 p₁.2.val)),
      multPosExpChar_coeFn μ p₂.1 ((hF_mem p₂.2).toLp (𝓕 p₂.2.val)),
      (hF_mem p₁.2).coeFn_toLp, (hF_mem p₂.2).coeFn_toLp] with ξ h1 h2 h3 h4
    rw [RCLike.inner_apply, h1, h2, h3, h4, mul_comm, Complex.star_def]
  have h_norm (c : (EuclideanSpace ℝ (Fin d) × CcBall x₀ r₀) →₀ ℂ) : ‖f c‖ = ‖e c‖ := by
    have hinner_eq : ⟪f c, f c⟫_ℂ = ⟪e c, e c⟫_ℂ := by
      simp only [f, e, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner_vw]
    have hsq : ‖f c‖ ^ 2 = ‖e c‖ ^ 2 := by
      have hre := congrArg RCLike.re hinner_eq
      rwa [inner_self_eq_norm_sq (𝕜 := ℂ) (f c), inner_self_eq_norm_sq (𝕜 := ℂ) (e c)] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let W : Lp ℂ 2 (volume.restrict Ω) →ₗᵢ[ℂ] Lp ℂ 2 μ := f.extendOfIsometry h_dense h_norm
  have hW_v (p : EuclideanSpace ℝ (Fin d) × CcBall x₀ r₀) : W (v p) = w p := by
    rw [show v p = e (Finsupp.single p 1) from by simp [e, Finsupp.linearCombination_single],
      show w p = f (Finsupp.single p 1) from by simp [f, Finsupp.linearCombination_single]]
    exact f.extendOfIsometry_eq h_dense h_norm _
  have hW_ball (φ : CcBall x₀ r₀) :
      W ((memLp_ccBall φ).toLp φ.val) = (hF_mem φ).toLp (𝓕 φ.val) := by
    have hv0 : v (0, φ) = (memLp_ccBall φ).toLp φ.val := by
      change unitaryRepOfMomentumExtension hH 0 _ = _
      rw [hU.map_zero, one_apply_eq_self]
    rw [← hv0, hW_v (0, φ)]; dsimp only [w]; rw [multPosExpChar_zero]
  have hW_U (t : EuclideanSpace ℝ (Fin d)) (u : Lp ℂ 2 (volume.restrict Ω)) :
      W (U t u) = multPosExpChar μ t (W u) := by
    refine h_dense.induction_on u (isClosed_eq (W.continuous.comp (U t).continuous)
      ((multPosExpChar μ t).continuous.comp W.continuous)) fun c ↦ ?_
    simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg (c p • ·) ?_
    have h1 : U t (v p) = v (t + p.1, p.2) := by
      change unitaryRepOfMomentumExtension hH t (unitaryRepOfMomentumExtension hH p.1 _) =
        unitaryRepOfMomentumExtension hH (t + p.1) _
      rw [hU.map_add, mul_apply_eq_comp]
    rw [h1, hW_v, hW_v]; dsimp only [w]; rw [← multPosExpChar_add]
  have hW_surj : Function.Surjective W := by
    let M : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range W.toLinearMap
    have hM_closed : IsClosed (M : Set (Lp ℂ 2 μ)) :=
      W.isometry.isUniformInducing.isComplete_range.isClosed
    have hM_orth : Mᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro g hg
      obtain ⟨φ₀, hφ₀_cont, _, hφ₀_supp, _, δ, hδ, c₀, hc₀, hφ₀_low⟩ :=
        exists_bump_ball_strict_pos_fourier x₀ hr₀
      let ξSeq := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d))
      let η : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n x ↦ posExpChar (ξSeq n) x * (φ₀ x : ℂ)
      have hη_cont (n : ℕ) : Continuous (η n) :=
        (continuous_posExpChar (ξSeq n)).mul (Complex.ofRealCLM.continuous.comp hφ₀_cont)
      have hη_supp (n : ℕ) : tsupport (η n) ⊆ ball x₀ r₀ :=
        tsupport_mul_subset_right.trans
          ((tsupport_comp_subset Complex.ofReal_zero φ₀).trans hφ₀_supp)
      have hη_four (n : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
          𝓕 (η n) ξ = 𝓕 (fun x ↦ (φ₀ x : ℂ)) (ξ - ξSeq n) := by
        rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [η]; rw [← mul_assoc, posExpChar_eq_exp, expChar_def, expChar_def,
          ← Complex.exp_add]
        congr 2; simp only [inner_sub_left]; push_cast; ring
      have hprod_ae (n : ℕ) : (fun ξ ↦ star (𝓕 (η n) ξ) * (g : _ → ℂ) ξ) =ᵐ[μ] 0 := by
        let φn : CcBall x₀ r₀ := ⟨η n, hη_cont n, hη_supp n⟩
        have : ENNReal.HolderTriple 2 2 1 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
        have hint : Integrable (fun ξ ↦ star (𝓕 (η n) ξ) * (g : _ → ℂ) ξ) μ :=
          ((hF_mem φn).congr_norm (hF_mem φn).aestronglyMeasurable.star
            (Eventually.of_forall fun ξ ↦ (norm_star (𝓕 (η n) ξ)).symm)).integrable_mul
            (Lp.memLp g)
        refine ae_eq_zero_of_forall_integral_expChar_mul_eq_zero hint fun t ↦ ?_
        have h0 : ⟪W (U t ((memLp_ccBall φn).toLp (η n))), g⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hg _ ⟨U t ((memLp_ccBall φn).toLp (η n)), rfl⟩
        rw [hW_U, hW_ball φn, L2.inner_def] at h0
        have heq : (fun ξ ↦ ⟪(multPosExpChar μ t ((hF_mem φn).toLp (𝓕 φn.val)) : _ → ℂ) ξ,
            (g : _ → ℂ) ξ⟫_ℂ) =ᵐ[μ]
            fun ξ ↦ expChar t ξ * (star (𝓕 (η n) ξ) * (g : _ → ℂ) ξ) := by
          filter_upwards [multPosExpChar_coeFn μ t ((hF_mem φn).toLp (𝓕 φn.val)),
            (hF_mem φn).coeFn_toLp] with ξ h1 h2
          rw [h1, h2, RCLike.inner_apply, map_mul, ← Complex.star_def, star_posExpChar]
          ring
        rwa [integral_congr_ae heq] at h0
      apply Lp.ext
      filter_upwards [ae_all_iff.mpr hprod_ae, Lp.coeFn_zero ℂ 2 μ] with ξ hξ h0
      rw [h0, Pi.zero_apply]
      obtain ⟨n, hn⟩ :=
        (TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin d))).exists_dist_lt ξ hδ
      have hlow : c₀ ≤ ‖𝓕 (η n) ξ‖ := by
        rw [hη_four n ξ]
        exact hφ₀_low (ξ - ξSeq n) (by rwa [mem_ball_zero_iff, ← dist_eq_norm])
      have hne0 : star (𝓕 (η n) ξ) ≠ 0 := by
        rw [ne_eq, star_eq_zero, ← norm_eq_zero]; exact (hc₀.trans_le hlow).ne'
      exact (mul_eq_zero.mp (hξ n)).resolve_left hne0
    intro y
    have hy : y ∈ M := by
      rw [← hM_closed.submodule_topologicalClosure_eq,
        Submodule.topologicalClosure_eq_top_iff.mpr hM_orth]
      trivial
    exact hy
  have hW_cc : ∀ φ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ hφ : MemLp φ 2 (volume.restrict Ω), (W (hφ.toLp φ) : _ → ℂ) =ᵐ[μ] 𝓕 φ := by
    refine forall_cc_of_local_ball hopen hconn hr₀ hx₀ hball₀ _ ?_ ?_ ?_ ?_
    · intro h0
      rw [show h0.toLp 0 = 0 from Lp.ext (h0.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 _).symm), map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with ξ hξ
      rw [hξ]; simp [Real.fourier_eq]
    · intro φ₁ φ₂ h1c h1k _ h2c h2k _ h1Q h2Q h12
      have hφ₁ : MemLp φ₁ 2 (volume.restrict Ω) :=
        (h1c.memLp_of_hasCompactSupport h1k).mono_measure Measure.restrict_le_self
      have hφ₂ : MemLp φ₂ 2 (volume.restrict Ω) :=
        (h2c.memLp_of_hasCompactSupport h2k).mono_measure Measure.restrict_le_self
      rw [hφ₁.toLp_add hφ₂, map_add]
      filter_upwards [Lp.coeFn_add (W (hφ₁.toLp φ₁)) (W (hφ₂.toLp φ₂)), h1Q hφ₁, h2Q hφ₂]
        with ξ hadd ha hb
      rw [hadd, Pi.add_apply, ha, hb,
        ← fourier_add_fn (h1c.integrable_of_hasCompactSupport h1k)
          (h2c.integrable_of_hasCompactSupport h2k) ξ]
      rfl
    · intro φ hφc hφs hφm
      let φc : CcBall x₀ r₀ := ⟨φ, hφc, hφs⟩
      change (W ((memLp_ccBall φc).toLp φc.val) : _ → ℂ) =ᵐ[μ] 𝓕 φ
      rw [hW_ball φc]; exact (hF_mem φc).coeFn_toLp
    · intro y z r ρ hball4 hz _ hρr hψQ φ hφc hφs hφm
      obtain ⟨hψ_mem, hψc, hψs, htrans⟩ := local_translate_toLp hopen hH hball4 hz hρr hφc hφs hφm
      have hW_eq : W (hφm.toLp φ) =
          multPosExpChar μ (z - y) (W (hψ_mem.toLp fun x ↦ φ (x + (y - z)))) := by
        rw [← htrans, hW_U]
      have hfour_tr (ξ : EuclideanSpace ℝ (Fin d)) :
          posExpChar (z - y) ξ * 𝓕 (fun x ↦ φ (x + (y - z))) ξ = 𝓕 φ ξ := by
        rw [← fourier_translate_add (fun x ↦ φ (x + (y - z))) (z - y) ξ]
        exact congrArg (fun g : EuclideanSpace ℝ (Fin d) → ℂ ↦ 𝓕 g ξ)
          (funext fun x ↦ congrArg φ (by abel))
      rw [hW_eq]
      filter_upwards [multPosExpChar_coeFn μ (z - y)
          (W (hψ_mem.toLp fun x ↦ φ (x + (y - z)))), hψQ _ hψc hψs hψ_mem] with ξ h1 h2
      rw [h1, h2, hfour_tr ξ]
  have hW_l1l2 (g : EuclideanSpace ℝ (Fin d) → ℂ) (hg₁ : IntegrableOn g Ω volume)
      (hg₂ : MemLp g 2 (volume.restrict Ω)) :
      (W (hg₂.toLp g) : _ → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator g) := by
    obtain ⟨φ, hφ_prop, hl1, hl2⟩ := exists_cc_approx_l1_l2 hopen hg₁ hg₂
    let u := hg₂.toLp g
    let un : ℕ → Lp ℂ 2 (volume.restrict Ω) := fun n ↦ (hφ_prop n).2.2.2.2.toLp (φ n)
    have htend_u : Tendsto un atTop (𝓝 u) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN⟩ :=
        ((tendsto_order.mp hl2).2 (ε ^ 2) (sq_pos_of_pos hε)).exists_forall_of_atTop
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hdist_sq : dist (un n) u ^ 2 = ∫ x, ‖φ n x - Ω.indicator g x‖ ^ 2 ∂volume := by
        rw [dist_eq_norm, show un n - u = ((hφ_prop n).2.2.2.2.sub hg₂).toLp (φ n - g) from
          ((hφ_prop n).2.2.2.2.toLp_sub hg₂).symm,
          memLp_toLp_norm_sq_eq_integral, ← integral_indicator hopen.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ Ω
        · simp [indicator_of_mem hxΩ]
        · simp [indicator_of_notMem hxΩ,
            image_eq_zero_of_notMem_tsupport fun hc ↦ hxΩ ((hφ_prop n).2.2.1 hc)]
      have hlt : dist (un n) u ^ 2 < ε ^ 2 := hdist_sq ▸ hN n hn
      nlinarith [dist_nonneg (x := un n) (y := u)]
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((W.continuous.tendsto u).comp htend_u)).exists_seq_tendsto_ae
    have htend_F (ξ : EuclideanSpace ℝ (Fin d)) :
        Tendsto (fun i ↦ 𝓕 (φ (ns i)) ξ) atTop (𝓝 (𝓕 (Ω.indicator g) ξ)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN⟩ := ((tendsto_order.mp hl1).2 ε hε).exists_forall_of_atTop
      refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
      have hle : dist (𝓕 (φ (ns i)) ξ) (𝓕 (Ω.indicator g) ξ) ≤
          ∫ x, ‖φ (ns i) x - Ω.indicator g x‖ ∂volume := by
        rw [dist_eq_norm, ← fourier_sub_fn
          ((hφ_prop (ns i)).1.integrable_of_hasCompactSupport (hφ_prop (ns i)).2.1)
          ((integrable_indicator_iff hopen.measurableSet).mpr hg₁) ξ]
        exact Real.norm_fourier_le_integral_norm _ ξ
      exact hle.trans_lt (hN (ns i) (hi.trans (hns_mono.id_le i)))
    have hW_ae (n : ℕ) : (W (un n) : _ → ℂ) =ᵐ[μ] 𝓕 (φ n) :=
      hW_cc (φ n) (hφ_prop n).1 (hφ_prop n).2.1 (hφ_prop n).2.2.1 (hφ_prop n).2.2.2.2
    filter_upwards [hns_ae, ae_all_iff.mpr fun i ↦ hW_ae (ns i)] with ξ h1 h2
    exact tendsto_nhds_unique (h1.congr fun i ↦ h2 i) (htend_F ξ)
  refine ⟨μ, hopen.measurableSet, hμ_loc, fun g hg₁ hg₂ ↦ ?_, ?_⟩
  · have hae := hW_l1l2 g hg₁ hg₂
    refine ⟨(Lp.memLp (W (hg₂.toLp g))).ae_eq hae, ?_⟩
    calc ∫ t, ‖𝓕 (Ω.indicator g) t‖ ^ 2 ∂μ
        = ∫ t, ‖(W (hg₂.toLp g) : _ → ℂ) t‖ ^ 2 ∂μ :=
          integral_congr_ae (hae.symm.mono fun t ht ↦ by dsimp only; rw [ht])
      _ = ‖W (hg₂.toLp g)‖ ^ 2 := (l2_norm_sq_eq_integral _).symm
      _ = ‖hg₂.toLp g‖ ^ 2 := by rw [W.norm_map]
      _ = ∫ x in Ω, ‖g x‖ ^ 2 ∂volume := memLp_toLp_norm_sq_eq_integral hg₂
  · rw [Metric.dense_iff]; intro y ε hε
    obtain ⟨u, rfl⟩ := hW_surj y
    have hu_cl : u ∈ closure (ccSubmodule Ω : Set (Lp ℂ 2 (volume.restrict Ω))) := by
      rw [← Submodule.topologicalClosure_coe, ccSubmodule_topologicalClosure_eq_top hopen]; trivial
    obtain ⟨_, ⟨φ, hφc, hφk, hφs, hφm, rfl⟩, hv₀_dist⟩ := Metric.mem_closure_iff.mp hu_cl ε hε
    refine ⟨W (hφm.toLp φ), ?_, ⟨φ, (hφc.integrable_of_hasCompactSupport hφk).integrableOn, hφm,
      ?_⟩⟩
    · rwa [Metric.mem_ball, dist_comm, W.dist_map]
    · rw [indicator_eq_self.mpr fun x hx ↦ hφs (subset_tsupport φ hx)]
      exact hW_cc φ hφc hφk hφs hφm

end ConversePedersen

/-! ### 2. Pedersen's equivalence and infinite-measure witnesses -/

section PedersenEquivalence

variable {d : ℕ}

/-- **Pedersen's Theorem (1987)**: a connected open subset $\Omega \subseteq \mathbb{R}^d$ admits
a family of strongly commuting self-adjoint extensions of the directional momentum operators
$\frac{1}{2\pi i}\frac{\partial}{\partial x_j}$ if and only if $\Omega$ is an unbounded spectral
set (`IsUnboundedSpectralSet Ω`, i.e. admits a spectral pair measure $\mu$ on $\mathbb{R}^d$). -/
theorem hasMomentumExtensionProperty_iff_isUnboundedSpectralSet_of_isConnected
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω) (hconn : IsConnected Ω) :
    HasMomentumExtensionProperty Ω ↔ IsUnboundedSpectralSet Ω :=
  ⟨fun h ↦ let ⟨_, hH⟩ := (hasMomentumExtensionProperty_def Ω).mp h
      hasSpectralPairMeasure_of_isCommutingMomentumExtension_of_isConnected hopen hconn hH,
   fun ⟨_, hμ⟩ ↦ isCommutingMomentumExtension_of_hasSpectralPairMeasure hopen hμ⟩

/-- The full Euclidean space $\mathbb{R}^d$ satisfies the momentum extension property. -/
theorem hasMomentumExtensionProperty_univ :
    HasMomentumExtensionProperty (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
  isCommutingMomentumExtension_of_hasSpectralPairMeasure isOpen_univ hasSpectralPairMeasure_univ

/-- The open positive half-line $(0, \infty) \subset \mathbb{R}^1$ fails to be an unbounded
spectral set (it admits no spectral pair measure). -/
theorem not_isUnboundedSpectralSet_halfLineSet :
    ¬ IsUnboundedSpectralSet halfLineSet := fun ⟨_, hμ⟩ ↦
  not_hasMomentumExtensionProperty_halfLineSet
    (isCommutingMomentumExtension_of_hasSpectralPairMeasure isOpen_halfLineSet hμ)

end PedersenEquivalence

end MeasureTheory
