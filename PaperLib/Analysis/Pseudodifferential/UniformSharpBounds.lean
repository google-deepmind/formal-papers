module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformSharp

import PaperLib.Analysis.Pseudodifferential.UniformSharpSlice
import PaperLib.Analysis.PseudodifferentialHyperbolic.LatticeSymbol
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Quantitative Seminorm Estimates and Continuity for Uniform Composition Calculus

This module establishes quantitative bilinear uniform-seminorm estimates, algebraic subtractivity,
and continuity on `C(S, S^m_{\mathrm{unif}})` for the global uniform Kohn–Nirenberg composition
symbol `TauCeti.Symbol.uniformSharp` and its asymptotic remainders
`TauCeti.Symbol.uniformSharpRemainder`:

1. **Quantitative bilinear seminorm bounds**:
   `PaperLib.PseudodifferentialHyperbolic.exists_uniformSeminorm_uniformSharpRemainder_le` and
   `PaperLib.PseudodifferentialHyperbolic.exists_uniformSeminorm_uniformSharp_le` bound every
   global uniform seminorm of `a #_u b` and its `N`-th remainder by `C * Ma * Mb` with constant
   `C` and derivative orders `K₁, K₂, L₁, L₂` depending only on `n, m', m, N, α, β`.
2. **Bilinear subtractivity**:
   `PaperLib.PseudodifferentialHyperbolic.uniformSharpRemainder_sub_left` and
   `PaperLib.PseudodifferentialHyperbolic.uniformSharpRemainder_sub_right` show that
   `uniformSharpRemainder` is subtractive in each symbol argument.
3. **Time-dependent uniform continuity and compact-interval bounds**:
   `PaperLib.PseudodifferentialHyperbolic.ContinuousOnUniform.exists_uniformSeminorm_bound_on_Icc`,
   `PaperLib.PseudodifferentialHyperbolic.ContinuousOnUniform.uniformSharpRemainder`, and
   `PaperLib.PseudodifferentialHyperbolic.ContinuousOnUniform.uniformSharp` yield finite-order
   uniform seminorm bounds on `[0, T]` and closure of `ContinuousOnUniform` under global uniform
   composition and remainders.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Finset Metric Topology Set
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace PaperLib.PseudodifferentialHyperbolic

open TauCeti _root_.PseudodifferentialHyperbolic

section QuantitativeHelpers

variable {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- The interpolating family `(a #_t b)(x, ξ)` between `a ∘ b` (`t = 0`) and `a # b` (`t = 1`). -/
private def scaledSharp {m' m : ℝ} (a : Symbol n W U m') (b : Symbol n V W m)
    (t : ℝ) (x ξ : CoordinateSpace n) : V →L[ℂ] U :=
  ∫ η, Symbol.sharpIntegrand a b (t * (2 * π)) (x, ξ) η

private lemma abs_mul_two_pi_le {t : ℝ} (ht : |t| ≤ 2) : |t * (2 * π)| ≤ 4 * π := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos]

private lemma scaledSharp_one {m' m : ℝ} {a : Symbol n W U m'} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    scaledSharp a b 1 x ξ = (a.sharp b hb).coefficient (x, ξ) := by
  simp only [scaledSharp, Symbol.sharpIntegrand_apply, one_mul, Symbol.coefficient_sharp]

private lemma scaledSharp_zero [CompleteSpace W] [CompleteSpace U] {m' m : ℝ}
    {a : Symbol n W U m'} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (x ξ : CoordinateSpace n) :
    scaledSharp a b 0 x ξ = (a.coefficient (x, ξ)).comp (b.coefficient (x, ξ)) := by
  set f : CoordinateSpace n → V →L[ℂ] W := fun y ↦ b.coefficient (y, ξ)
  set ψ : 𝓢(CoordinateSpace n, V →L[ℂ] W) := hb.sliceSchwartz ξ
  have hfS : ⇑ψ = f := hb.coe_sliceSchwartz ξ
  have hFS : 𝓕 f = ⇑(𝓕 ψ : 𝓢(CoordinateSpace n, V →L[ℂ] W)) := by
    rw [SchwartzMap.fourier_coe, hfS]
  have hint : Integrable (𝓕 f) := hb.integrable_fourier_slice ξ
  have hinv : 𝓕⁻ (𝓕 f) = f := hb.fourierInv_fourier_slice ξ
  have hint' : Integrable fun η : CoordinateSpace n ↦ (𝐞 ⟪η, x⟫ : ℂ) • 𝓕 f η :=
    hint.norm.mono' ((by fun_prop : Continuous fun η : CoordinateSpace n ↦ (𝐞 ⟪η, x⟫ : ℂ)).smul
      (hFS ▸ (𝓕 ψ : 𝓢(CoordinateSpace n, V →L[ℂ] W)).continuous)).aestronglyMeasurable
      (.of_forall fun η ↦ by rw [norm_smul, Circle.norm_coe, one_mul])
  calc scaledSharp a b 0 x ξ
      = ∫ η, ContinuousLinearMap.compL ℂ V W U (a.coefficient (x, ξ))
          ((𝐞 ⟪η, x⟫ : ℂ) • 𝓕 f η) := by
        simp only [scaledSharp, Symbol.sharpIntegrand_apply, zero_mul, zero_smul, add_zero,
          map_smul, ContinuousLinearMap.compL_apply, f]
    _ = (a.coefficient (x, ξ)).comp (𝓕⁻ (𝓕 f) x) := by
        rw [ContinuousLinearMap.integral_comp_comm _ hint', Real.fourierInv_eq,
          ContinuousLinearMap.compL_apply]
        simp only [Circle.smul_def]
    _ = _ := by rw [hinv]

private lemma scaledSharp_add_right {m' m : ℝ} {a : Symbol n W U m'} {b₁ b₂ : Symbol n V W m}
    (hb₁ : b₁.HasCompactSpatialSupport) (hb₂ : b₂.HasCompactSpatialSupport)
    (t : ℝ) (x ξ : CoordinateSpace n) :
    scaledSharp a (b₁ + b₂) t x ξ = scaledSharp a b₁ t x ξ + scaledSharp a b₂ t x ξ := by
  rw [scaledSharp, scaledSharp, scaledSharp,
    ← integral_add (hb₁.integrable_sharpIntegrand _ _) (hb₂.integrable_sharpIntegrand _ _)]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  simp only [Symbol.sharpIntegrand_apply, hb₁.fourier_slice_add hb₂, ContinuousLinearMap.comp_add,
    smul_add]

private lemma exists_decay_scaledSharp_cutoffSymbol_quant
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (m' m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
        ∀ {Ma Mb : ℝ}, 0 ≤ Ma → 0 ≤ Mb →
        (∀ δ : List (Fin n), δ.length ≤ 2 * n → uniformSeminorm [] δ a ≤ Ma) →
        (∀ γ : List (Fin n), γ.length ≤ baseSpatialOrder n m' → uniformSeminorm γ [] b ≤ Mb) →
        ∀ (c : CoordinateSpace n) (t : ℝ), |t| ≤ 2 →
          ∀ (x ξ : CoordinateSpace n),
            (1 + ‖x - c‖) ^ (2 * n) *
              ‖scaledSharp a (Symbol.cutoffSymbol φ hφ hφs c b) t x ξ‖ ≤
              C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
  choose D hD0 hD using fun (w : List (Fin n)) ↦
    exists_norm_coordinateDeriv_compSlice_le (V := V) (W := W) (U := U) w m m' φ hφ hφs
      (R := 4 * π) (r := (n : ℝ) + 1) (by linarith [Real.two_le_pi]) (by positivity)
  set I : ℝ := ∫ η : CoordinateSpace n, (1 + ‖η‖) ^ (-((n : ℝ) + 1))
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  let M : ℕ → ℝ := fun p ↦ ∑ w : Fin p → Fin n, D (List.ofFn w)
  have hM0 (p : ℕ) : 0 ≤ M p := Finset.sum_nonneg fun _ _ ↦ hD0 _
  let C₀ : ℝ := ∑ p ∈ range (2 * n + 1), M p
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ ↦ hM0 p
  refine ⟨2 ^ (2 * n) * (C₀ * I), by positivity,
    fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c t ht x ξ ↦ ?_⟩
  set f := compSlice φ c a b (t * (2 * π)) x ξ
  have hf_cd : ContDiff ℝ (2 * n : ℕ) f :=
    (contDiff_compSlice φ hφ hφs c a b (t * (2 * π)) x ξ).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hpt (p : ℕ) (hp : p ≤ 2 * n) (η : CoordinateSpace n) :
      ‖iteratedFDeriv ℝ p f η‖ ≤
        (C₀ * Ma * Mb) * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-((n : ℝ) + 1)) := by
    have h1 : ‖iteratedFDeriv ℝ p f η‖ ≤
        (M p * Ma * Mb) * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) * (1 + ‖η‖) ^ (-((n : ℝ) + 1)) := by
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hf_cd.of_le (by exact_mod_cast hp)) η).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hMa' : ∀ δ : List (Fin n), δ.length ≤ (List.ofFn w).length →
          uniformSeminorm [] δ a ≤ Ma := fun δ hδ ↦ by
        rw [List.length_ofFn] at hδ
        exact hMa δ (hδ.trans hp)
      have hMb' : ∀ γ : List (Fin n), γ.length ≤ ⌈(n : ℝ) + 1 + |m'|⌉₊ + (List.ofFn w).length →
          uniformSeminorm γ [] b ≤ Mb := fun γ hγ ↦ by
        rw [List.length_ofFn] at hγ
        exact hMb γ (by simp only [baseSpatialOrder_def]; omega)
      exact hD (List.ofFn w) ha hb hMa0 hMb0 hMa' hMb' c _ (abs_mul_two_pi_le ht) x ξ η
    refine h1.trans ?_
    gcongr
    exact Finset.single_le_sum (fun q _ ↦ hM0 q) (Finset.mem_range_succ_iff.2 hp)
  have hint (p : ℕ) (hp : p ≤ 2 * n) : Integrable (iteratedFDeriv ℝ p f) := by
    have hcont : Continuous (iteratedFDeriv ℝ p f) :=
      hf_cd.continuous_iteratedFDeriv (by exact_mod_cast hp)
    refine (integrable_one_add_norm_rpow_neg_add_one.const_mul
      ((C₀ * Ma * Mb) * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))).mono' hcont.aestronglyMeasurable
      (.of_forall fun η ↦ hpt p hp η)
  have hB (p : ℕ) (hp : p ≤ 2 * n) :
      ∫ η, ‖iteratedFDeriv ℝ p f η‖ ≤ (C₀ * Ma * Mb) * I * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2) := by
    refine (integral_mono (hint p hp).norm
      (integrable_one_add_norm_rpow_neg_add_one.const_mul _) (hpt p hp)).trans_eq ?_
    rw [integral_const_mul]
    ring
  have hdec := one_add_norm_pow_mul_norm_fourier_le_of_integral_iteratedFDeriv hf_cd hint hB (c - x)
  rw [norm_sub_rev, ← integral_sharpIntegrand_cutoffSymbol_eq_fourier_compSlice] at hdec
  exact hdec.trans_eq (by ring)

private lemma hasDerivAt_sharpIntegrand {m' m : ℝ} {a : Symbol n W U m'} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (t : ℝ) (x ξ η : CoordinateSpace n) :
    HasDerivAt (fun t ↦ Symbol.sharpIntegrand a b (t * (2 * π)) (x, ξ) η)
      (∑ j, (-Complex.I) •
        Symbol.sharpIntegrand (Symbol.frequencyDeriv j a) (Symbol.spatialDeriv j b)
          (t * (2 * π)) (x, ξ) η) t := by
  set c : CoordinateSpace n := (2 * π) • η
  set B := 𝓕 (fun y ↦ b.coefficient (y, ξ)) η
  set Φ : (W →L[ℂ] U) →L[ℝ] (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] U) :=
    (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  set g : CoordinateSpace n → W →L[ℂ] U := fun ζ ↦ a.coefficient (x, ζ)
  have hg : HasFDerivAt g (fderiv ℝ g (ξ + (t * (2 * π)) • η)) (ξ + (t * (2 * π)) • η) :=
    ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).differentiable (by simp)
      _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ ↦ ξ + (t * (2 * π)) • η) c t := by
    simpa using (((hasDerivAt_id t).mul_const (2 * π)).smul_const η).const_add ξ
  have h := ((Φ.flip B).hasFDerivAt.comp_hasDerivAt t (hg.comp_hasDerivAt t hl)).const_smul
    (𝐞 ⟪η, x⟫ : ℂ)
  have hgj (j : Fin n) (ζ : CoordinateSpace n) : fderiv ℝ g ζ (EuclideanSpace.single j 1) =
      (Symbol.frequencyDeriv j a).coefficient (x, ζ) := by
    rw [Symbol.coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
  refine (h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Symbol.sharpIntegrand_apply, Pi.smul_apply, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.compL_apply, Φ, g, B]
  rw [ContinuousLinearMap.apply_eq_sum_single (fderiv ℝ g (ξ + (t * (2 * π)) • η)) c, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Symbol.sharpIntegrand_apply, hb.fourier_spatialDeriv_slice, hgj, map_smul, Φ, c, B,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_smul, PiLp.smul_apply,
    smul_smul, EuclideanSpace.inner_single_right, ← Complex.coe_smul]
  rw [smul_apply, ContinuousLinearMap.compL_apply, smul_smul]
  congr 1
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial, one_mul]
  push_cast
  linear_combination (↑(𝐞 ⟪η, x⟫) * 2 * ↑π * ↑(η.ofLp j) : ℂ) * Complex.I_sq

private lemma hasDerivAt_scaledSharp {m' m : ℝ} {a : Symbol n W U m'} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) {t₀ : ℝ} (ht₀ : |t₀| ≤ 1) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ scaledSharp a b t x ξ)
      (∑ j, (-Complex.I) •
        scaledSharp (Symbol.frequencyDeriv j a) (Symbol.spatialDeriv j b) t₀ x ξ) t₀ := by
  choose C hC0 hC using fun j ↦ (hb.spatialDeriv j).exists_norm_sharpIntegrand_le
    ((Symbol.frequencyDeriv j a).exists_bound_coefficient {x} isCompact_singleton)
    ((n : ℝ) + 1) (R := 4 * π) (by linarith [Real.two_le_pi])
  have hball : ∀ t ∈ Metric.ball t₀ 1, |t * (2 * π)| ≤ 4 * π := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t t₀
    exact abs_mul_two_pi_le (by linarith)
  set F' : ℝ → CoordinateSpace n → V →L[ℂ] U := fun t η ↦
    ∑ j, (-Complex.I) •
      Symbol.sharpIntegrand (Symbol.frequencyDeriv j a) (Symbol.spatialDeriv j b)
        (t * (2 * π)) (x, ξ) η
  set bound : CoordinateSpace n → ℝ := fun η ↦
    (∑ j, C j * (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m) / 2)) * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have hint (j : Fin n) : Integrable fun η ↦ (-Complex.I) •
      Symbol.sharpIntegrand (Symbol.frequencyDeriv j a) (Symbol.spatialDeriv j b)
        (t₀ * (2 * π)) (x, ξ) η :=
    ((hb.spatialDeriv j).integrable_sharpIntegrand _ _).fun_smul _
  have hcont {m₁ m₂ : ℝ} (a' : Symbol n W U m₁) {b' : Symbol n V W m₂}
      (hb' : b'.HasCompactSpatialSupport) (s : ℝ) :
      Continuous (Symbol.sharpIntegrand a' b' s (x, ξ)) :=
    Continuous.comp (g := fun q : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n ↦
      Symbol.sharpIntegrand a' b' s q.1 q.2) (f := fun η ↦ ((x, ξ), η))
      (hb'.continuous_sharpIntegrand s) (continuous_const.prodMk continuous_id)
  have hmeas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable
      (Symbol.sharpIntegrand a b (t * (2 * π)) (x, ξ)) (volume : Measure (CoordinateSpace n)) :=
    .of_forall fun t ↦ (hcont a hb _).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' t₀) (volume : Measure (CoordinateSpace n)) :=
    (continuous_finsetSum _ fun j _ ↦
      (hcont _ (hb.spatialDeriv j) _).const_smul (-Complex.I)).aestronglyMeasurable
  have hbound : ∀ᵐ η ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t η‖ ≤ bound η := .of_forall fun η t ht ↦ by
    simp only [F', bound, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hC j _ (hball t ht) x rfl ξ η
  have hdiff : ∀ᵐ η ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun t ↦ Symbol.sharpIntegrand a b (t * (2 * π)) (x, ξ) η) (F' t η) t :=
    .of_forall fun η t _ ↦ hasDerivAt_sharpIntegrand hb t x ξ η
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ one_pos) hmeas (hb.integrable_sharpIntegrand _ _) hF'meas
    hbound (integrable_one_add_norm_sq_rpow_neg_succ_div_two.const_mul _) hdiff
  refine h.congr_deriv ?_
  simp only [F']
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  simp only [integral_smul, scaledSharp]

private def remainderAt {m' m : ℝ} (a : Symbol n W U m') (b : Symbol n V W m)
    (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) : V →L[ℂ] U :=
  scaledSharp a b t x ξ - ∑ k ∈ range N, t ^ k • (a.sharpTerm b k).coefficient (x, ξ)

private lemma remainderAt_add_right {m' m : ℝ} {a : Symbol n W U m'} {b₁ b₂ : Symbol n V W m}
    (hb₁ : b₁.HasCompactSpatialSupport) (hb₂ : b₂.HasCompactSpatialSupport)
    (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) :
    remainderAt a (b₁ + b₂) N t x ξ = remainderAt a b₁ N t x ξ + remainderAt a b₂ N t x ξ := by
  simp only [remainderAt, scaledSharp_add_right hb₁ hb₂]
  have hsum : ∑ k ∈ range N, t ^ k • (a.sharpTerm (b₁ + b₂) k).coefficient (x, ξ) =
      (∑ k ∈ range N, t ^ k • (a.sharpTerm b₁ k).coefficient (x, ξ)) +
        ∑ k ∈ range N, t ^ k • (a.sharpTerm b₂ k).coefficient (x, ξ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff := congrFun (Symbol.coefficient_sharpTerm_eq_add_right (b₀ := b₁ + b₂) rfl a k)
      (x, ξ)
    simp only [Pi.add_apply] at hcoeff
    rw [hcoeff, smul_add]
  rw [hsum]
  abel

private lemma hasDerivAt_sum_pow_smul_sharpTerm {m' m : ℝ} (N : ℕ) (a : Symbol n W U m')
    (b : Symbol n V W m) (x ξ : CoordinateSpace n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ range (N + 1), t ^ k • (a.sharpTerm b k).coefficient (x, ξ))
      (∑ k ∈ range N, t ^ k • ((-Complex.I) •
        ∑ j, ((Symbol.frequencyDeriv j a).sharpTerm (Symbol.spatialDeriv j b) k).coefficient
          (x, ξ))) t := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) fun k _ ↦
    (hasDerivAt_pow k t).smul_const ((a.sharpTerm b k).coefficient (x, ξ))
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Symbol.coefficient_sharpTerm_succ, Nat.add_sub_cancel, mul_comm, mul_smul]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

private lemma hasDerivAt_remainderAt {m' m : ℝ} {a : Symbol n W U m'} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (N : ℕ) {t : ℝ} (ht : |t| ≤ 1)
    (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ remainderAt a b (N + 1) t x ξ)
      ((-Complex.I) • ∑ j, remainderAt (Symbol.frequencyDeriv j a)
        (Symbol.spatialDeriv j b) N t x ξ) t := by
  refine ((hasDerivAt_scaledSharp (a := a) hb ht x ξ).fun_sub
    (hasDerivAt_sum_pow_smul_sharpTerm N a b x ξ t)).congr_deriv ?_
  simp only [remainderAt, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (t ^ _)]
  rw [Finset.sum_comm]

private lemma remainderAt_zero [CompleteSpace W] [CompleteSpace U] {m' m : ℝ}
    {a : Symbol n W U m'} {b : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (N : ℕ) (x ξ : CoordinateSpace n) :
    remainderAt a b (N + 1) 0 x ξ = 0 := by
  rw [remainderAt, scaledSharp_zero hb, Finset.sum_range_succ']
  simp

private lemma exists_decay_remainderAt_cutoffSymbol_quant [CompleteSpace W] [CompleteSpace U]
    (N : ℕ) :
    ∀ (m m' : ℝ) (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
          ∀ {Ma Mb : ℝ}, 0 ≤ Ma → 0 ≤ Mb →
          (∀ δ : List (Fin n), δ.length ≤ 2 * n + N → uniformSeminorm [] δ a ≤ Ma) →
          (∀ γ : List (Fin n), γ.length ≤ baseSpatialOrder n m' + 2 * N →
            uniformSeminorm γ [] b ≤ Mb) →
          ∀ (c : CoordinateSpace n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
            ∀ x ξ, (1 + ‖x - c‖) ^ (2 * n) *
              ‖remainderAt a (Symbol.cutoffSymbol φ hφ hφs c b) N t x ξ‖ ≤
              C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N) / 2) := by
  induction N with
  | zero =>
    intro m m' φ hφ hφs
    obtain ⟨C, hC0, hC⟩ :=
      exists_decay_scaledSharp_cutoffSymbol_quant (V := V) (W := W) (U := U) φ hφ hφs m' m
    refine ⟨C, hC0, fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c t ht x ξ ↦ ?_⟩
    have ht2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [remainderAt] using hC ha hb hMa0 hMb0 (by simpa using hMa) (by simpa using hMb) c t ht2
      x ξ
  | succ N ih =>
    intro m m' φ hφ hφs
    choose C₁ hC₁0 hC₁ using fun j ↦ ih m (m' - 1) (coordinateDeriv [j] φ)
      (hφ.coordinateDeriv [j]) (hasCompactSupport_coordinateDeriv hφs [j])
    choose C₂ hC₂0 hC₂ using fun j ↦ ih m (m' - 1) φ hφ hφs
    refine ⟨∑ j, (C₁ j + C₂ j), Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j),
      fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c t ht x ξ ↦ ?_⟩
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m' - 1 + m - N) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) := by
      congr 1; push_cast; ring
    have hpos : 0 < (1 + ‖x - c‖) ^ (2 * n) := by positivity
    let B : ℝ := (∑ j, (C₁ j + C₂ j)) * Ma * Mb *
      (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) * ((1 + ‖x - c‖) ^ (2 * n))⁻¹
    have hB0 : 0 ≤ B := by
      have hS0 : 0 ≤ ∑ j, (C₁ j + C₂ j) :=
        Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j)
      positivity
    have hMa_f (j : Fin n) : ∀ δ : List (Fin n), δ.length ≤ 2 * n + N →
        uniformSeminorm [] δ (Symbol.frequencyDeriv j a) ≤ Ma := fun δ hδ ↦ by
      rw [uniformSeminorm_frequencyDeriv]
      exact hMa (δ ++ [j]) (by simp only [List.length_append, List.length_singleton]; omega)
    have hMb_1 : ∀ γ : List (Fin n), γ.length ≤ baseSpatialOrder n (m' - 1) + 2 * N →
        uniformSeminorm γ [] b ≤ Mb := fun γ hγ ↦ by
      have := baseSpatialOrder_sub_one_le n m'
      exact hMb γ (by omega)
    have hMb_2 (j : Fin n) : ∀ γ : List (Fin n), γ.length ≤ baseSpatialOrder n (m' - 1) + 2 * N →
        uniformSeminorm γ [] (Symbol.spatialDeriv j b) ≤ Mb := fun γ hγ ↦ by
      rw [uniformSeminorm_spatialDeriv]
      have := baseSpatialOrder_sub_one_le n m'
      exact hMb (γ ++ [j]) (by simp only [List.length_append, List.length_singleton]; omega)
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖(-Complex.I) • ∑ j, remainderAt (Symbol.frequencyDeriv j a)
            (Symbol.spatialDeriv j (Symbol.cutoffSymbol φ hφ hφs c b)) N s x ξ‖ ≤ B := by
      intro s hs
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans ?_
      have hBsplit : B = ∑ j, ((C₁ j + C₂ j) * Ma * Mb *
          (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) *
            ((1 + ‖x - c‖) ^ (2 * n))⁻¹) := by
        simp only [B, Finset.sum_mul]
      rw [hBsplit]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Symbol.spatialDeriv_cutoffSymbol, remainderAt_add_right
        (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)
        (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)]
      have h1 : ‖remainderAt (Symbol.frequencyDeriv j a)
          (Symbol.cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
            (hasCompactSupport_coordinateDeriv hφs [j]) c b) N s x ξ‖ ≤
          C₁ j * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) *
            ((1 + ‖x - c‖) ^ (2 * n))⁻¹ := by
        rw [le_mul_inv_iff₀ hpos, mul_comm, ← hw]
        exact hC₁ j (ha.frequencyDeriv j) hb hMa0 hMb0 (hMa_f j) hMb_1 c s
          (Set.Ico_subset_Icc_self hs) x ξ
      have h2 : ‖remainderAt (Symbol.frequencyDeriv j a)
          (Symbol.cutoffSymbol φ hφ hφs c (Symbol.spatialDeriv j b)) N s x ξ‖ ≤
          C₂ j * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - ((N + 1 : ℕ) : ℝ)) / 2) *
            ((1 + ‖x - c‖) ^ (2 * n))⁻¹ := by
        rw [le_mul_inv_iff₀ hpos, mul_comm, ← hw]
        exact hC₂ j (ha.frequencyDeriv j) (hb.spatialDeriv j) hMa0 hMb0 (hMa_f j) (hMb_2 j) c s
          (Set.Ico_subset_Icc_self hs) x ξ
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hbc := Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hasDerivAt_remainderAt hbc N (abs_le.2 ⟨by linarith [hs.1], hs.2⟩) x
        ξ).hasDerivWithinAt) hbound t ht
    rw [remainderAt_zero hbc, sub_zero, sub_zero] at hmv
    have hle := hmv.trans (mul_le_of_le_one_right hB0 ht.2)
    rw [le_mul_inv_iff₀ hpos, mul_comm] at hle
    exact hle

/-- Quantitative spatial decay for mixed derivatives of `a.sharpRemainder (cutoffSymbol φ c b) N`,
with constant independent of `a, b, Ma, Mb`. -/
private lemma exists_decay_mixedDeriv_sharpRemainder_cutoffSymbol_quant
    [CompleteSpace W] [CompleteSpace U] (N : ℕ) (α β : List (Fin n)) :
    ∀ (m m' : ℝ) (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
          ∀ {Ma Mb : ℝ}, 0 ≤ Ma → 0 ≤ Mb →
          (∀ γ δ : List (Fin n), γ.length ≤ α.length → δ.length ≤ 2 * n + N + β.length →
            uniformSeminorm γ δ a ≤ Ma) →
          (∀ γ δ : List (Fin n),
            γ.length ≤ baseSpatialOrder n m' + 2 * N + α.length + β.length →
            δ.length ≤ β.length → uniformSeminorm γ δ b ≤ Mb) →
          ∀ (c x ξ : CoordinateSpace n),
            (1 + ‖x - c‖) ^ (2 * n) *
              ‖mixedDeriv α β (a.sharpRemainder (Symbol.cutoffSymbol φ hφ hφs c b)
                (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N).coefficient x ξ‖ ≤
              C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing α β with
  | zero =>
    intro m m' φ hφ hφs
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by
      simpa [List.length_eq_zero_iff] using hD
    obtain ⟨C, hC0, hC⟩ :=
      exists_decay_remainderAt_cutoffSymbol_quant (V := V) (W := W) (U := U) N m m' φ hφ hφs
    refine ⟨C, hC0, fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c x ξ ↦ ?_⟩
    have hcoeff : (a.sharpRemainder (Symbol.cutoffSymbol φ hφ hφs c b)
        (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N).coefficient (x, ξ) =
        remainderAt a (Symbol.cutoffSymbol φ hφ hφs c b) N 1 x ξ := by
      simp [Symbol.coefficient_sharpRemainder, remainderAt,
        scaledSharp_one (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b)]
    rw [mixedDeriv_nil_nil, hcoeff]
    simpa only [List.length_nil, CharP.cast_eq_zero, sub_zero] using
      hC ha hb hMa0 hMb0 (fun δ hδ ↦ hMa [] δ le_rfl (by simpa using hδ))
        (fun γ hγ ↦ hMb γ [] (by simpa using hγ) le_rfl) c 1 ⟨zero_le_one, le_rfl⟩ x ξ
  | succ D ih =>
    intro m m' φ hφ hφs
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · have hlen : α'.length + ([] : List (Fin n)).length = D := by simpa using hD
        obtain ⟨C₁, hC₁0, hC₁⟩ := ih α' [] hlen m m' φ hφ hφs
        obtain ⟨C₂, hC₂0, hC₂⟩ := ih α' [] hlen m m' (coordinateDeriv [j] φ)
          (hφ.coordinateDeriv [j]) (hasCompactSupport_coordinateDeriv hφs [j])
        obtain ⟨C₃, hC₃0, hC₃⟩ := ih α' [] hlen m m' φ hφ hφs
        refine ⟨C₁ + (C₂ + C₃), add_nonneg hC₁0 (add_nonneg hC₂0 hC₃0),
          fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c x ξ ↦ ?_⟩
        set s0 := a.sharpRemainder (Symbol.cutoffSymbol φ hφ hφs c b)
          (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N
        set s1 := (Symbol.spatialDeriv j a).sharpRemainder (Symbol.cutoffSymbol φ hφ hφs c b)
          (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N
        set s2 := a.sharpRemainder (Symbol.cutoffSymbol (coordinateDeriv [j] φ)
          (hφ.coordinateDeriv [j]) (hasCompactSupport_coordinateDeriv hφs [j]) c b)
          (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
        set s3 := a.sharpRemainder (Symbol.cutoffSymbol φ hφ hφs c (Symbol.spatialDeriv j b))
          (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
        have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
            coordinateDeriv [j] (fun y ↦ s0.coefficient (y, q.2)) q.1) =
            s1.coefficient + (s2.coefficient + s3.coefficient) := by
          funext ⟨y, η⟩
          have hsp : coordinateDeriv [j] (fun z ↦ s0.coefficient (z, η)) y =
              (Symbol.spatialDeriv j s0).coefficient (y, η) := by
            rw [Symbol.coefficient_spatialDeriv]
          rw [hsp, Pi.add_apply, Pi.add_apply]
          have hsub : (Symbol.spatialDeriv j s0).coefficient (y, η) =
              (Symbol.spatialDeriv j (a.sharp (Symbol.cutoffSymbol φ hφ hφs c b)
                (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b))).coefficient (y, η) -
              ∑ k ∈ range N, (Symbol.spatialDeriv j
                (a.sharpTerm (Symbol.cutoffSymbol φ hφ hφs c b) k)).coefficient (y, η) := by
            have hcoef : s0.coefficient =
                (a.sharp (Symbol.cutoffSymbol φ hφ hφs c b)
                  (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) -
                ∑ k ∈ range N, Symbol.inclusion (sub_le_self _ (Nat.cast_nonneg k))
                  (a.sharpTerm (Symbol.cutoffSymbol φ hφ hφs c b) k)).coefficient := by
              funext p
              simp [s0, Symbol.coefficient_sharpRemainder]
            rw [Symbol.coefficient_spatialDeriv, hcoef, ← Symbol.coefficient_spatialDeriv]
            simp [map_sub, map_sum, Symbol.spatialDeriv_inclusion]
          have hsharp_split :
              (a.sharp (Symbol.spatialDeriv j (Symbol.cutoffSymbol φ hφ hφs c b))
                ((Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b).spatialDeriv
                  j)).coefficient (y, η) =
              (a.sharp (Symbol.cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                (hasCompactSupport_coordinateDeriv hφs [j]) c b)
                (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)).coefficient (y, η) +
              (a.sharp (Symbol.cutoffSymbol φ hφ hφs c (Symbol.spatialDeriv j b))
                (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)).coefficient (y, η) := by
            have h1 :
                (a.sharp (Symbol.spatialDeriv j (Symbol.cutoffSymbol φ hφ hφs c b))
                  ((Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b).spatialDeriv
                    j)).coefficient (y, η) =
                (a.sharp (Symbol.cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                    (hasCompactSupport_coordinateDeriv hφs [j]) c b +
                  Symbol.cutoffSymbol φ hφ hφs c (Symbol.spatialDeriv j b))
                  ((Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _).add
                    (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _))).coefficient
                    (y, η) := by
              simp only [Symbol.coefficient_sharp, Symbol.spatialDeriv_cutoffSymbol]
            rw [h1, Symbol.sharp_add]
            rfl
          rw [hsub, Symbol.spatialDeriv_sharp]
          simp only [Symbol.coefficient_add, Pi.add_apply]
          rw [hsharp_split]
          simp only [s1, s2, s3, Symbol.coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply,
            Symbol.spatialDeriv_sharpTerm, Symbol.coefficient_add, Pi.add_apply]
          have hsum : ∑ k ∈ range N, (((Symbol.spatialDeriv j a).sharpTerm
                (Symbol.cutoffSymbol φ hφ hφs c b) k).coefficient (y, η) +
                (a.sharpTerm (Symbol.spatialDeriv j (Symbol.cutoffSymbol φ hφ hφs c b))
                  k).coefficient (y, η)) =
              (∑ k ∈ range N, ((Symbol.spatialDeriv j a).sharpTerm
                (Symbol.cutoffSymbol φ hφ hφs c b) k).coefficient (y, η)) +
              ((∑ k ∈ range N, (a.sharpTerm (Symbol.cutoffSymbol (coordinateDeriv [j] φ)
                (hφ.coordinateDeriv [j]) (hasCompactSupport_coordinateDeriv hφs [j]) c b)
                k).coefficient (y, η)) +
              ∑ k ∈ range N, (a.sharpTerm (Symbol.cutoffSymbol φ hφ hφs c
                (Symbol.spatialDeriv j b)) k).coefficient (y, η)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk := congrFun (Symbol.coefficient_sharpTerm_eq_add_right
              (b₀ := Symbol.spatialDeriv j (Symbol.cutoffSymbol φ hφ hφs c b))
              (b₁ := Symbol.cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                (hasCompactSupport_coordinateDeriv hφs [j]) c b)
              (b₂ := Symbol.cutoffSymbol φ hφ hφs c (Symbol.spatialDeriv j b))
              (by rw [Symbol.spatialDeriv_cutoffSymbol]; rfl) a k) (y, η)
            simpa using hk
          rw [hsum]
          abel
        rw [← mixedDeriv_coordinateDeriv_fst s0.contDiff_coefficient, hfun]
        have hle : ‖mixedDeriv α' [] (s1.coefficient + (s2.coefficient + s3.coefficient)) x ξ‖ ≤
            ‖mixedDeriv α' [] s1.coefficient x ξ‖ +
              (‖mixedDeriv α' [] s2.coefficient x ξ‖ + ‖mixedDeriv α' [] s3.coefficient x ξ‖) := by
          have hs23 : ContDiff ℝ ∞ (s2.coefficient + s3.coefficient) :=
            s2.contDiff_coefficient.add s3.contDiff_coefficient
          rw [mixedDeriv_add s1.contDiff_coefficient hs23,
            mixedDeriv_add s2.contDiff_coefficient s3.contDiff_coefficient]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        have hMa_s1 : ∀ γ δ : List (Fin n), γ.length ≤ α'.length →
            δ.length ≤ 2 * n + N + ([] : List (Fin n)).length →
            uniformSeminorm γ δ (Symbol.spatialDeriv j a) ≤ Ma := fun γ δ hγ hδ ↦ by
          rw [uniformSeminorm_spatialDeriv]
          exact hMa (γ ++ [j]) δ
            (by simp only [List.length_append, List.length_singleton]; omega) hδ
        have hMa_sub : ∀ γ δ : List (Fin n), γ.length ≤ α'.length →
            δ.length ≤ 2 * n + N + ([] : List (Fin n)).length →
            uniformSeminorm γ δ a ≤ Ma := fun γ δ hγ hδ ↦
          hMa γ δ (by simp only [List.length_append, List.length_singleton]; omega) hδ
        have hMb_sub : ∀ γ δ : List (Fin n),
            γ.length ≤ baseSpatialOrder n m' + 2 * N + α'.length + ([] : List (Fin n)).length →
            δ.length ≤ ([] : List (Fin n)).length → uniformSeminorm γ δ b ≤ Mb := fun γ δ hγ hδ ↦
          hMb γ δ (by simp only [List.length_append, List.length_singleton]; omega) hδ
        have hMb_s3 : ∀ γ δ : List (Fin n),
            γ.length ≤ baseSpatialOrder n m' + 2 * N + α'.length + ([] : List (Fin n)).length →
            δ.length ≤ ([] : List (Fin n)).length →
            uniformSeminorm γ δ (Symbol.spatialDeriv j b) ≤ Mb := fun γ δ hγ hδ ↦ by
          rw [uniformSeminorm_spatialDeriv]
          exact hMb (γ ++ [j]) δ
            (by simp only [List.length_append, List.length_singleton]; omega) hδ
        have hb1 := hC₁ (ha.spatialDeriv j) hb hMa0 hMb0 hMa_s1 hMb_sub c x ξ
        have hb2 := hC₂ ha hb hMa0 hMb0 hMa_sub hMb_sub c x ξ
        have hb3 := hC₃ ha (hb.spatialDeriv j) hMa0 hMb0 hMa_sub hMb_s3 c x ξ
        have hpos : (0 : ℝ) ≤ (1 + ‖x - c‖) ^ (2 * n) := by positivity
        calc (1 + ‖x - c‖) ^ (2 * n) *
              ‖mixedDeriv α' [] (s1.coefficient + (s2.coefficient + s3.coefficient)) x ξ‖
            ≤ (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s1.coefficient x ξ‖ +
              ((1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s2.coefficient x ξ‖ +
                (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s3.coefficient x ξ‖) := by
              nlinarith [hle]
          _ ≤ C₁ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - ([] : List (Fin n)).length) / 2) +
              (C₂ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - ([] : List (Fin n)).length) / 2) +
                C₃ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - ([] : List (Fin n)).length) / 2)) :=
              add_le_add hb1 (add_le_add hb2 hb3)
          _ = (C₁ + (C₂ + C₃)) * Ma * Mb *
                (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - ([] : List (Fin n)).length) / 2) := by ring
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih α β' hlen m (m' - 1) φ hφ hφs
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih α β' hlen (m - 1) m' φ hφ hφs
      refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0,
        fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb c x ξ ↦ ?_⟩
      set s0 := a.sharpRemainder (Symbol.cutoffSymbol φ hφ hφs c b)
        (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N
      set s1 := (Symbol.frequencyDeriv j a).sharpRemainder (Symbol.cutoffSymbol φ hφ hφs c b)
        (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) N
      set s2 := a.sharpRemainder (Symbol.cutoffSymbol φ hφ hφs c (Symbol.frequencyDeriv j b))
        (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c (Symbol.frequencyDeriv j b)) N
      have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
          coordinateDeriv [j] (fun η ↦ s0.coefficient (q.1, η)) q.2) =
          s1.coefficient + s2.coefficient := by
        funext ⟨y, η⟩
        have hfr : coordinateDeriv [j] (fun ζ ↦ s0.coefficient (y, ζ)) η =
            (Symbol.frequencyDeriv j s0).coefficient (y, η) := by
          rw [Symbol.coefficient_frequencyDeriv]
        rw [hfr, Pi.add_apply]
        have hcoef : s0.coefficient =
            (a.sharp (Symbol.cutoffSymbol φ hφ hφs c b)
              (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c b) -
            ∑ k ∈ range N, Symbol.inclusion (sub_le_self _ (Nat.cast_nonneg k))
              (a.sharpTerm (Symbol.cutoffSymbol φ hφ hφs c b) k)).coefficient := by
          funext p
          simp [s0, Symbol.coefficient_sharpRemainder]
        rw [Symbol.coefficient_frequencyDeriv, hcoef, ← Symbol.coefficient_frequencyDeriv]
        simp only [map_sub, map_sum, Symbol.coefficient_sub, Symbol.coefficient_sum, Pi.sub_apply,
          Finset.sum_apply, Symbol.frequencyDeriv_inclusion, Symbol.coefficient_inclusion,
          Symbol.coefficient_frequencyDeriv_sharp, Symbol.coefficient_frequencyDeriv_sharpTerm,
          Symbol.frequencyDeriv_cutoffSymbol, s1, s2, Symbol.coefficient_sharpRemainder,
          Finset.sum_add_distrib]
        abel
      have e₁ : (m' - 1 + m - N - β'.length) / 2 =
          (m' + m - N - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have e₂ : (m' + (m - 1) - N - β'.length) / 2 =
          (m' + m - N - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have hMa_1 : ∀ γ δ : List (Fin n), γ.length ≤ α.length →
          δ.length ≤ 2 * n + N + β'.length →
          uniformSeminorm γ δ (Symbol.frequencyDeriv j a) ≤ Ma := fun γ δ hγ hδ ↦ by
        rw [uniformSeminorm_frequencyDeriv]
        exact hMa γ (δ ++ [j]) hγ
          (by simp only [List.length_append, List.length_singleton]; omega)
      have hMb_1 : ∀ γ δ : List (Fin n),
          γ.length ≤ baseSpatialOrder n (m' - 1) + 2 * N + α.length + β'.length →
          δ.length ≤ β'.length → uniformSeminorm γ δ b ≤ Mb := fun γ δ hγ hδ ↦ by
        have := baseSpatialOrder_sub_one_le n m'
        exact hMb γ δ (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
      have hMa_2 : ∀ γ δ : List (Fin n), γ.length ≤ α.length →
          δ.length ≤ 2 * n + N + β'.length → uniformSeminorm γ δ a ≤ Ma := fun γ δ hγ hδ ↦
        hMa γ δ hγ (by simp only [List.length_append, List.length_singleton]; omega)
      have hMb_2 : ∀ γ δ : List (Fin n),
          γ.length ≤ baseSpatialOrder n m' + 2 * N + α.length + β'.length →
          δ.length ≤ β'.length →
          uniformSeminorm γ δ (Symbol.frequencyDeriv j b) ≤ Mb := fun γ δ hγ hδ ↦ by
        rw [uniformSeminorm_frequencyDeriv]
        exact hMb γ (δ ++ [j])
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
      have h1 := hC₁ (ha.frequencyDeriv j) hb hMa0 hMb0 hMa_1 hMb_1 c x ξ
      have h2 := hC₂ ha (hb.frequencyDeriv j) hMa0 hMb0 hMa_2 hMb_2 c x ξ
      rw [e₁] at h1
      rw [e₂] at h2
      rw [← mixedDeriv_coordinateDeriv_snd, hfun]
      have htri : ‖mixedDeriv α β' (s1.coefficient + s2.coefficient) x ξ‖ ≤
          ‖mixedDeriv α β' s1.coefficient x ξ‖ + ‖mixedDeriv α β' s2.coefficient x ξ‖ := by
        rw [mixedDeriv_add s1.contDiff_coefficient s2.contDiff_coefficient]
        exact norm_add_le _ _
      have hpos : (0 : ℝ) ≤ (1 + ‖x - c‖) ^ (2 * n) := by positivity
      calc (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α β' (s1.coefficient + s2.coefficient) x ξ‖
          ≤ (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α β' s1.coefficient x ξ‖ +
              (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α β' s2.coefficient x ξ‖ := by
            nlinarith [htri]
        _ ≤ C₁ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - (β' ++ [j]).length) / 2) +
              C₂ * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - (β' ++ [j]).length) / 2) :=
            add_le_add h1 h2
        _ = (C₁ + C₂) * Ma * Mb *
              (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - (β' ++ [j]).length) / 2) := by ring

private lemma latticePiece_eq_cutoffSymbol_aux {m : ℝ} (k : Fin n → ℤ) (b : Symbol n V W m) :
    b.latticePiece k = Symbol.cutoffSymbol (latticeBump n) contDiff_latticeBump
      hasCompactSupport_latticeBump (latticePoint k) b := by
  ext1
  funext p
  rw [Symbol.coefficient_latticePiece, Symbol.coefficient_cutoffSymbol]

private lemma exists_decay_mixedDeriv_sharpRemainder_latticePiece_quant
    [CompleteSpace W] [CompleteSpace U] (m' m : ℝ) (N : ℕ) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Symbol n W U m'}, a.IsUniform → ∀ {b : Symbol n V W m}, b.IsUniform →
        ∀ {Ma Mb : ℝ}, 0 ≤ Ma → 0 ≤ Mb →
        (∀ γ δ : List (Fin n), γ.length ≤ α.length → δ.length ≤ 2 * n + N + β.length →
          uniformSeminorm γ δ a ≤ Ma) →
        (∀ γ δ : List (Fin n),
          γ.length ≤ baseSpatialOrder n m' + 2 * N + α.length + β.length →
          δ.length ≤ β.length → uniformSeminorm γ δ b ≤ Mb) →
        ∀ (k : Fin n → ℤ) (x ξ : CoordinateSpace n),
          (1 + ‖x - latticePoint k‖) ^ (2 * n) *
            ‖mixedDeriv α β (a.sharpRemainder (b.latticePiece k)
              (b.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ ≤
            C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_decay_mixedDeriv_sharpRemainder_cutoffSymbol_quant (V := V) (W := W) (U := U)
      N α β m m' (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump
  refine ⟨C, hC0, fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb k x ξ ↦ ?_⟩
  have hcoef : (a.sharpRemainder (b.latticePiece k)
      (b.hasCompactSpatialSupport_latticePiece k) N).coefficient =
      (a.sharpRemainder (Symbol.cutoffSymbol (latticeBump n) contDiff_latticeBump
        hasCompactSupport_latticeBump (latticePoint k) b)
        (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N).coefficient := by
    simp only [Symbol.coefficient_sharpRemainder, latticePiece_eq_cutoffSymbol_aux]
  rw [hcoef]
  exact hC ha hb hMa0 hMb0 hMa hMb (latticePoint k) x ξ

private lemma summable_coefficient_sharp_latticePiece [CompleteSpace W] [CompleteSpace U]
    {m' m : ℝ} {a : Symbol n W U m'} (ha : a.IsUniform)
    {b : Symbol n V W m} (hb : b.IsUniform) (p : CoordinateSpace n × CoordinateSpace n) :
    Summable fun k : Fin n → ℤ ↦
      (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  obtain ⟨C, hC0, hC⟩ := exists_decay_mixedDeriv_sharpRemainder_latticePiece_quant
    (V := V) (W := W) (U := U) m' m 0 [] []
  let Ma := uniformSeminormSum 0 (2 * n) a
  let Mb := uniformSeminormSum (baseSpatialOrder n m') 0 b
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_inv_one_add_norm_pow x).mul_left
      (C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m) / 2))))
  have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
  rw [le_mul_inv_iff₀ hpos, mul_comm]
  have hbound := hC ha hb (uniformSeminormSum_nonneg _ _ ha) (uniformSeminormSum_nonneg _ _ hb)
    (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum _ _ ha hγ (by simpa using hδ))
    (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum _ _ hb (by simpa using hγ) hδ) k x ξ
  simpa only [mixedDeriv_nil_nil, Symbol.coefficient_sharpRemainder, Finset.range_zero,
    Finset.sum_empty, sub_zero, List.length_nil, CharP.cast_eq_zero, Nat.cast_zero] using hbound

private lemma mixedDeriv_uniformSharpRemainder [CompleteSpace W] [CompleteSpace U]
    {m' m : ℝ} {a : Symbol n W U m'} (ha : a.IsUniform)
    {b : Symbol n V W m} (hb : b.IsUniform) (N : ℕ)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (Symbol.uniformSharpRemainder a ha b hb N).coefficient x ξ =
      ∑' k : Fin n → ℤ,
        mixedDeriv α β (a.sharpRemainder (b.latticePiece k)
          (b.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ := by
  have hs : ∀ α' β' : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k x' ξ',
      (1 + ‖x' - latticePoint k‖) ^ (2 * n) *
        ‖mixedDeriv α' β' (a.sharpRemainder (b.latticePiece k)
          (b.hasCompactSpatialSupport_latticePiece k) N).coefficient x' ξ'‖ ≤
        C * (1 + ‖ξ'‖ ^ 2) ^ ((m' + m - N - β'.length) / 2) := by
    intro α' β'
    obtain ⟨C, hC0, hC⟩ := exists_decay_mixedDeriv_sharpRemainder_latticePiece_quant
      (V := V) (W := W) (U := U) m' m N α' β'
    let Ma := uniformSeminormSum α'.length (2 * n + N + β'.length) a
    let Mb := uniformSeminormSum (baseSpatialOrder n m' + 2 * N + α'.length + β'.length)
      β'.length b
    have hMa0 : 0 ≤ Ma := uniformSeminormSum_nonneg _ _ ha
    have hMb0 : 0 ≤ Mb := uniformSeminormSum_nonneg _ _ hb
    exact ⟨C * Ma * Mb, by positivity, fun k x' ξ' ↦
      hC ha hb hMa0 hMb0
        (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum _ _ ha hγ hδ)
        (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum _ _ hb hγ hδ) k x' ξ'⟩
  let S : Symbol n V U (m' + m - N) := Symbol.symbolTsum
    (fun k ↦ a.sharpRemainder (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k) N) hs
  have hcoef : (Symbol.uniformSharpRemainder a ha b hb N).coefficient = S.coefficient := by
    funext ⟨x', ξ'⟩
    rw [Symbol.coefficient_uniformSharpRemainder,
      Symbol.coefficient_uniformSharp_eq_tsum_latticePiece a ha b hb,
      Symbol.coefficient_symbolTsum]
    have hsum_sharp := summable_coefficient_sharp_latticePiece ha hb (x', ξ')
    have hterm_zero (j : ℕ) {k : Fin n → ℤ} (hk : k ∉ localLatticeFinset x') :
        (a.sharpTerm (b.latticePiece k) j).coefficient (x', ξ') = 0 := by
      rw [Symbol.coefficient_sharpTerm]
      simp [Symbol.mixedDeriv_latticePiece_eq_zero b hk]
    have hsum_poly : Summable fun k : Fin n → ℤ ↦
        ∑ j ∈ range N, (a.sharpTerm (b.latticePiece k) j).coefficient (x', ξ') :=
      summable_of_ne_finset_zero (s := localLatticeFinset x') fun k hk ↦
        Finset.sum_eq_zero fun j _ ↦ hterm_zero j hk
    have htsum_poly :
        (∑' k : Fin n → ℤ, ∑ j ∈ range N, (a.sharpTerm (b.latticePiece k) j).coefficient (x', ξ')) =
          ∑ j ∈ range N, (a.sharpTerm b j).coefficient (x', ξ') := by
      rw [tsum_eq_sum (s := localLatticeFinset x') fun k hk ↦
        Finset.sum_eq_zero fun j _ ↦ hterm_zero j hk, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Symbol.coefficient_sharpTerm, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← ContinuousLinearMap.comp_finsetSum]
      congr 1
      have hts := Symbol.tsum_mixedDeriv_latticePiece b (List.ofFn w) [] x' ξ'
      rw [tsum_eq_sum (s := localLatticeFinset x') fun k hk ↦
        Symbol.mixedDeriv_latticePiece_eq_zero b hk (List.ofFn w) [] ξ'] at hts
      exact hts
    have hpoint (k : Fin n → ℤ) :
        (a.sharpRemainder (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)
            N).coefficient (x', ξ') =
          (a.sharp (b.latticePiece k) (b.hasCompactSpatialSupport_latticePiece k)).coefficient
              (x', ξ') -
            ∑ j ∈ range N, (a.sharpTerm (b.latticePiece k) j).coefficient (x', ξ') := by
      have h := congrFun (Symbol.coefficient_sharpRemainder (a := a)
        (b.hasCompactSpatialSupport_latticePiece k) N) (x', ξ')
      simpa only [Pi.sub_apply, Finset.sum_apply] using h
    simp_rw [hpoint]
    rw [hsum_sharp.tsum_sub hsum_poly, htsum_poly]
  rw [hcoef]
  exact Symbol.mixedDeriv_symbolTsum _ hs α β x ξ

private lemma uniformSharp_eq_inclusion_remainder_zero [CompleteSpace W] [CompleteSpace U]
    {m' m : ℝ} {a : Symbol n W U m'} (ha : a.IsUniform)
    {b : Symbol n V W m} (hb : b.IsUniform) :
    Symbol.uniformSharp a b hb =
      Symbol.inclusion (by simp) (Symbol.uniformSharpRemainder a ha b hb 0) := by
  ext1
  funext p
  rw [Symbol.coefficient_inclusion, Symbol.coefficient_uniformSharpRemainder]
  simp

end QuantitativeHelpers

/-! ### Quantitative bilinear seminorm estimates -/

section BilinearBounds

/-- **Quantitative bilinear seminorm bound for `Symbol.uniformSharpRemainder`**: for fixed orders
`m', m`, remainder index `N`, and multi-indices `α, β`, there exist a constant `C ≥ 0` and finite
derivative orders `K₁, K₂, L₁, L₂` (independent of `a, b, Ma, Mb`) such that
`uniformSeminorm α β (a #_u b - ∑_{j < N} sharpTerm a b j) ≤ C * Ma * Mb` whenever `a` and `b`
have uniform seminorms bounded by `Ma` and `Mb` up to orders `(K₁, K₂)` and `(L₁, L₂)`. -/
theorem exists_uniformSeminorm_uniformSharpRemainder_le
    {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (m' m : ℝ) (N : ℕ) (α β : List (Fin n)) :
    ∃ (C : ℝ) (K₁ K₂ L₁ L₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n W U m'} (ha : a.IsUniform)
        {b : Symbol n V W m} (hb : b.IsUniform)
        {Ma Mb : ℝ}, 0 ≤ Ma → 0 ≤ Mb →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        (∀ γ δ : List (Fin n), γ.length ≤ L₁ → δ.length ≤ L₂ →
          uniformSeminorm γ δ b ≤ Mb) →
        uniformSeminorm α β (Symbol.uniformSharpRemainder a ha b hb N) ≤ C * Ma * Mb := by
  obtain ⟨C, hC0, hC⟩ := exists_decay_mixedDeriv_sharpRemainder_latticePiece_quant
    (V := V) (W := W) (U := U) m' m N α β
  refine ⟨C * latticeSumConst n, α.length, 2 * n + N + β.length,
    baseSpatialOrder n m' + 2 * N + α.length + β.length, β.length,
    mul_nonneg hC0 (latticeSumConst_nonneg n),
    fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb ↦ ?_⟩
  refine uniformSeminorm_le_bound α β _
    (mul_nonneg (mul_nonneg (mul_nonneg hC0 (latticeSumConst_nonneg n)) hMa0) hMb0) fun x ξ ↦ ?_
  have hnorm (k : Fin n → ℤ) :
      ‖mixedDeriv α β (a.sharpRemainder (b.latticePiece k)
        (b.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ ≤
        C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) *
          ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
    have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
    rw [le_mul_inv_iff₀ hpos, mul_comm]
    exact hC ha hb hMa0 hMb0 hMa hMb k x ξ
  have hsum_norm : Summable fun k : Fin n → ℤ ↦
      ‖mixedDeriv α β (a.sharpRemainder (b.latticePiece k)
        (b.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
      ((summable_inv_one_add_norm_pow x).mul_left _)
  rw [mixedDeriv_uniformSharpRemainder ha hb N α β x ξ]
  calc ‖∑' k, mixedDeriv α β (a.sharpRemainder (b.latticePiece k)
          (b.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖
      ≤ ∑' k, ‖mixedDeriv α β (a.sharpRemainder (b.latticePiece k)
          (b.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k, C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) *
          ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ :=
        hsum_norm.tsum_le_tsum hnorm ((summable_inv_one_add_norm_pow x).mul_left _)
    _ = C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) *
          ∑' k, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := tsum_mul_left
    _ ≤ C * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) * latticeSumConst n := by
        gcongr
        exact tsum_inv_one_add_norm_pow_le x
    _ = C * latticeSumConst n * Ma * Mb * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - N - β.length) / 2) := by
        ring

/-- **Quantitative bilinear seminorm bound for `Symbol.uniformSharp`**: for fixed orders `m', m`
and multi-indices `α, β`, there exist a constant `C ≥ 0` and finite derivative orders
`K₁, K₂, L₁, L₂` (independent of `a, b, Ma, Mb`) such that
`uniformSeminorm α β (a #_u b) ≤ C * Ma * Mb`. -/
theorem exists_uniformSeminorm_uniformSharp_le
    {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (m' m : ℝ) (α β : List (Fin n)) :
    ∃ (C : ℝ) (K₁ K₂ L₁ L₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n W U m'}, a.IsUniform →
        ∀ {b : Symbol n V W m} (hb : b.IsUniform)
          {Ma Mb : ℝ}, 0 ≤ Ma → 0 ≤ Mb →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        (∀ γ δ : List (Fin n), γ.length ≤ L₁ → δ.length ≤ L₂ →
          uniformSeminorm γ δ b ≤ Mb) →
        uniformSeminorm α β (Symbol.uniformSharp a b hb) ≤ C * Ma * Mb := by
  obtain ⟨C, K₁, K₂, L₁, L₂, hC0, hC⟩ :=
    exists_uniformSeminorm_uniformSharpRemainder_le (V := V) (W := W) (U := U) m' m 0 α β
  refine ⟨C, K₁, K₂, L₁, L₂, hC0, fun {a} ha {b} hb {Ma Mb} hMa0 hMb0 hMa hMb ↦ ?_⟩
  rw [uniformSharp_eq_inclusion_remainder_zero ha hb]
  exact (uniformSeminorm_inclusion_le _ α β
    (Symbol.isUniform_uniformSharpRemainder a ha b hb 0)).trans (hC ha hb hMa0 hMb0 hMa hMb)

end BilinearBounds

/-! ### Algebraic subtractivity of uniform composition and remainders -/

section Subtractivity

private lemma coefficient_sharpTerm_sub_left {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {m' m : ℝ} (a₁ a₂ : Symbol n W U m') (b : Symbol n V W m) (j : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ((a₁ - a₂).sharpTerm b j).coefficient p =
      (a₁.sharpTerm b j).coefficient p - (a₂.sharpTerm b j).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  simp only [Symbol.coefficient_sharpTerm, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Symbol.coefficient_sub, mixedDeriv_sub a₁.contDiff_coefficient a₂.contDiff_coefficient,
    ContinuousLinearMap.sub_comp]

private lemma coefficient_sharpTerm_sub_right {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {m' m : ℝ} (a : Symbol n W U m') (b₁ b₂ : Symbol n V W m) (j : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm (b₁ - b₂) j).coefficient p =
      (a.sharpTerm b₁ j).coefficient p - (a.sharpTerm b₂ j).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  simp only [Symbol.coefficient_sharpTerm, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Symbol.coefficient_sub, mixedDeriv_sub b₁.contDiff_coefficient b₂.contDiff_coefficient,
    ContinuousLinearMap.comp_sub]

/-- `Symbol.uniformSharpRemainder` is subtractive in the left symbol argument. -/
theorem uniformSharpRemainder_sub_left
    {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {m' m : ℝ} {a₁ a₂ : Symbol n W U m'} (ha₁ : a₁.IsUniform) (ha₂ : a₂.IsUniform)
    (ha₁₂ : (a₁ - a₂).IsUniform) {b : Symbol n V W m} (hb : b.IsUniform) (N : ℕ) :
    Symbol.uniformSharpRemainder (a₁ - a₂) ha₁₂ b hb N =
      Symbol.uniformSharpRemainder a₁ ha₁ b hb N -
        Symbol.uniformSharpRemainder a₂ ha₂ b hb N := by
  ext1
  funext p
  rw [Symbol.coefficient_sub, Pi.sub_apply, Symbol.coefficient_uniformSharpRemainder,
    Symbol.coefficient_uniformSharpRemainder, Symbol.coefficient_uniformSharpRemainder,
    Symbol.sub_uniformSharp a₁ a₂ hb, Symbol.coefficient_sub, Pi.sub_apply]
  simp_rw [coefficient_sharpTerm_sub_left]
  rw [Finset.sum_sub_distrib]
  abel

/-- `Symbol.uniformSharpRemainder` is subtractive in the right symbol argument. -/
theorem uniformSharpRemainder_sub_right
    {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {m' m : ℝ} {a : Symbol n W U m'} (ha : a.IsUniform)
    {b₁ b₂ : Symbol n V W m} (hb₁ : b₁.IsUniform) (hb₂ : b₂.IsUniform)
    (hb₁₂ : (b₁ - b₂).IsUniform) (N : ℕ) :
    Symbol.uniformSharpRemainder a ha (b₁ - b₂) hb₁₂ N =
      Symbol.uniformSharpRemainder a ha b₁ hb₁ N -
        Symbol.uniformSharpRemainder a ha b₂ hb₂ N := by
  ext1
  funext p
  rw [Symbol.coefficient_sub, Pi.sub_apply, Symbol.coefficient_uniformSharpRemainder,
    Symbol.coefficient_uniformSharpRemainder, Symbol.coefficient_uniformSharpRemainder,
    Symbol.uniformSharp_sub a hb₁ hb₂, Symbol.coefficient_sub, Pi.sub_apply]
  simp_rw [coefficient_sharpTerm_sub_right]
  rw [Finset.sum_sub_distrib]
  abel

end Subtractivity

/-! ### Continuity of uniform seminorms, compact-interval bounds, and composition continuity -/

section Continuity

/-- For a family `a` in `ContinuousOnUniform S`, every uniform seminorm
`t ↦ uniformSeminorm γ δ (a t)` is continuous on `S`. -/
theorem ContinuousOnUniform.continuousOn_uniformSeminorm
    {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ} {S : Set ℝ}
    {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform S a) (γ δ : List (Fin n)) :
    ContinuousOn (fun t ↦ uniformSeminorm γ δ (a t)) S := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun _ _ ↦ norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
    (((continuousOnUniform_iff S a).mp ha).2 γ δ t₀ ht₀)
  rw [Real.norm_eq_abs, abs_le]
  have h1 : uniformSeminorm γ δ (a t) ≤
      uniformSeminorm γ δ (a t - a t₀) + uniformSeminorm γ δ (a t₀) := by
    simpa only [sub_add_cancel] using
      uniformSeminorm_add_le γ δ (isUniform_sub (ha.isUniform ht) (ha.isUniform ht₀))
        (ha.isUniform ht₀)
  have h2 : uniformSeminorm γ δ (a t₀) ≤
      uniformSeminorm γ δ (a t - a t₀) + uniformSeminorm γ δ (a t) := by
    have hneg : uniformSeminorm γ δ (a t₀ - a t) = uniformSeminorm γ δ (a t - a t₀) := by
      rw [show a t₀ - a t = -(a t - a t₀) by abel, uniformSeminorm_neg]
    have hle := uniformSeminorm_add_le γ δ (isUniform_sub (ha.isUniform ht₀) (ha.isUniform ht))
      (ha.isUniform ht)
    simpa only [sub_add_cancel, hneg] using hle
  exact ⟨by linarith, by linarith⟩

/-- Any family `a` in `ContinuousOnUniform (Set.Icc 0 T)` has a uniform bound `M ≥ 0` over all
`t ∈ [0, T]` and all multi-indices `(γ, δ)` with `γ.length ≤ K₁` and `δ.length ≤ K₂`. -/
theorem ContinuousOnUniform.exists_uniformSeminorm_bound_on_Icc
    {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ} {T : ℝ}
    {a : ℝ → Symbol n V W m} (ha : ContinuousOnUniform (Set.Icc 0 T) a) (K₁ K₂ : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ∀ γ δ : List (Fin n),
      γ.length ≤ K₁ → δ.length ≤ K₂ → uniformSeminorm γ δ (a t) ≤ M := by
  have hsingle (γ δ : List (Fin n)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, uniformSeminorm γ δ (a t) ≤ C := by
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn
        (ContinuousOnUniform.continuousOn_uniformSeminorm ha γ δ)
    refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have h0 := uniformSeminorm_nonneg γ δ (ha.isUniform ht)
    have hle := hC t ht
    rw [Real.norm_of_nonneg h0] at hle
    exact hle.trans (le_max_left _ _)
  choose C hC0 hC using hsingle
  let M : ℝ := ∑ p : Fin (K₁ + 1), ∑ u : Fin p → Fin n,
    ∑ q : Fin (K₂ + 1), ∑ v : Fin q → Fin n, C (List.ofFn u) (List.ofFn v)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC0 _ _
  refine ⟨M, hM0, fun t ht γ δ hγ hδ ↦ ?_⟩
  let p : Fin (K₁ + 1) := ⟨γ.length, Nat.lt_succ_of_le hγ⟩
  let q : Fin (K₂ + 1) := ⟨δ.length, Nat.lt_succ_of_le hδ⟩
  let u : Fin p → Fin n := fun i ↦ γ.get i
  let v : Fin q → Fin n := fun j ↦ δ.get j
  have hγeq : List.ofFn u = γ := List.ofFn_get γ
  have hδeq : List.ofFn v = δ := List.ofFn_get δ
  rw [← hγeq, ← hδeq]
  refine (hC (List.ofFn u) (List.ofFn v) t ht).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun p' : Fin (K₁ + 1) ↦
      ∑ u' : Fin p' → Fin n, ∑ q' : Fin (K₂ + 1), ∑ v' : Fin q' → Fin n,
        C (List.ofFn u') (List.ofFn v'))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hC0 _ _) (Finset.mem_univ p))
  refine le_trans ?_ (Finset.single_le_sum (f := fun u' : Fin p → Fin n ↦
      ∑ q' : Fin (K₂ + 1), ∑ v' : Fin q' → Fin n, C (List.ofFn u') (List.ofFn v'))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC0 _ _)
      (Finset.mem_univ u))
  refine le_trans ?_ (Finset.single_le_sum (f := fun q' : Fin (K₂ + 1) ↦
      ∑ v' : Fin q' → Fin n, C (List.ofFn u) (List.ofFn v'))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC0 _ _) (Finset.mem_univ q))
  exact Finset.single_le_sum (fun _ _ ↦ hC0 _ _) (Finset.mem_univ v)

private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : Filter ℝ}
    {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `ContinuousOnUniform` is preserved by `Symbol.uniformSharpRemainder`. -/
theorem ContinuousOnUniform.uniformSharpRemainder
    {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {m' m : ℝ} {S : Set ℝ} {a : ℝ → Symbol n W U m'} {b : ℝ → Symbol n V W m}
    (ha : ContinuousOnUniform S a) (hb : ContinuousOnUniform S b)
    (haU : ∀ t, (a t).IsUniform) (hbU : ∀ t, (b t).IsUniform) (N : ℕ) :
    ContinuousOnUniform S (fun t ↦ Symbol.uniformSharpRemainder (a t) (haU t) (b t) (hbU t) N) := by
  refine (continuousOnUniform_iff S _).mpr
    ⟨fun t _ ↦ Symbol.isUniform_uniformSharpRemainder (a t) (haU t) (b t) (hbU t) N,
    fun α β t₀ ht₀ ↦ ?_⟩
  obtain ⟨C, K₁, K₂, L₁, L₂, hC0, hC⟩ :=
    exists_uniformSeminorm_uniformSharpRemainder_le (V := V) (W := W) (U := U) m' m N α β
  let Ma_diff : ℝ → ℝ := fun t ↦ uniformSeminormSum K₁ K₂ (a t - a t₀)
  let Mb : ℝ → ℝ := fun t ↦ uniformSeminormSum L₁ L₂ (b t)
  let Ma₀ : ℝ := uniformSeminormSum K₁ K₂ (a t₀)
  let Mb_diff : ℝ → ℝ := fun t ↦ uniformSeminormSum L₁ L₂ (b t - b t₀)
  have hMa_diff : Tendsto Ma_diff (𝓝[S] t₀) (𝓝 0) := by
    have h := tendsto_finset_sum_aux (Finset.univ : Finset (Fin (K₁ + 1))) fun p _ ↦
      tendsto_finset_sum_aux (Finset.univ : Finset (Fin p → Fin n)) fun u _ ↦
        tendsto_finset_sum_aux (Finset.univ : Finset (Fin (K₂ + 1))) fun q _ ↦
          tendsto_finset_sum_aux (Finset.univ : Finset (Fin q → Fin n)) fun v _ ↦
            ((continuousOnUniform_iff S a).mp ha).2 (List.ofFn u) (List.ofFn v) t₀ ht₀
    simpa only [Ma_diff, uniformSeminormSum_def, Finset.sum_const_zero] using h
  have hMb : Tendsto Mb (𝓝[S] t₀) (𝓝 (Mb t₀)) := by
    have h := tendsto_finset_sum_aux (Finset.univ : Finset (Fin (L₁ + 1))) fun p _ ↦
      tendsto_finset_sum_aux (Finset.univ : Finset (Fin p → Fin n)) fun u _ ↦
        tendsto_finset_sum_aux (Finset.univ : Finset (Fin (L₂ + 1))) fun q _ ↦
          tendsto_finset_sum_aux (Finset.univ : Finset (Fin q → Fin n)) fun v _ ↦
            ContinuousOnUniform.continuousOn_uniformSeminorm hb
              (List.ofFn u) (List.ofFn v) t₀ ht₀
    simpa only [Mb, uniformSeminormSum_def] using h
  have hMb_diff : Tendsto Mb_diff (𝓝[S] t₀) (𝓝 0) := by
    have h := tendsto_finset_sum_aux (Finset.univ : Finset (Fin (L₁ + 1))) fun p _ ↦
      tendsto_finset_sum_aux (Finset.univ : Finset (Fin p → Fin n)) fun u _ ↦
        tendsto_finset_sum_aux (Finset.univ : Finset (Fin (L₂ + 1))) fun q _ ↦
          tendsto_finset_sum_aux (Finset.univ : Finset (Fin q → Fin n)) fun v _ ↦
            ((continuousOnUniform_iff S b).mp hb).2 (List.ofFn u) (List.ofFn v) t₀ ht₀
    simpa only [Mb_diff, uniformSeminormSum_def, Finset.sum_const_zero] using h
  have hlim : Tendsto (fun t ↦ C * Ma_diff t * Mb t + C * Ma₀ * Mb_diff t) (𝓝[S] t₀) (𝓝 0) := by
    have h1 := ((hMa_diff.const_mul C).mul hMb)
    have h2 := (hMb_diff.const_mul (C * Ma₀))
    simpa only [mul_zero, zero_mul, add_zero] using h1.add h2
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun t _ ↦
    uniformSeminorm_nonneg α β (isUniform_sub
      (Symbol.isUniform_uniformSharpRemainder (a t) (haU t) (b t) (hbU t) N)
      (Symbol.isUniform_uniformSharpRemainder (a t₀) (haU t₀) (b t₀) (hbU t₀) N)))
    (eventually_mem_nhdsWithin.mono fun t _ ↦ ?_) hlim
  have ha_sub : (a t - a t₀).IsUniform := isUniform_sub (haU t) (haU t₀)
  have hb_sub : (b t - b t₀).IsUniform := isUniform_sub (hbU t) (hbU t₀)
  have hsplit :
      Symbol.uniformSharpRemainder (a t) (haU t) (b t) (hbU t) N -
        Symbol.uniformSharpRemainder (a t₀) (haU t₀) (b t₀) (hbU t₀) N =
      Symbol.uniformSharpRemainder (a t - a t₀) ha_sub (b t) (hbU t) N +
        Symbol.uniformSharpRemainder (a t₀) (haU t₀) (b t - b t₀) hb_sub N := by
    rw [uniformSharpRemainder_sub_left (haU t) (haU t₀) ha_sub (hbU t) N,
      uniformSharpRemainder_sub_right (haU t₀) (hbU t) (hbU t₀) hb_sub N]
    abel
  rw [hsplit]
  refine (uniformSeminorm_add_le α β
    (Symbol.isUniform_uniformSharpRemainder _ ha_sub _ (hbU t) N)
    (Symbol.isUniform_uniformSharpRemainder _ (haU t₀) _ hb_sub N)).trans ?_
  refine add_le_add ?_ ?_
  · exact hC ha_sub (hbU t) (uniformSeminormSum_nonneg K₁ K₂ ha_sub)
      (uniformSeminormSum_nonneg L₁ L₂ (hbU t))
      (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum K₁ K₂ ha_sub hγ hδ)
      (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum L₁ L₂ (hbU t) hγ hδ)
  · exact hC (haU t₀) hb_sub (uniformSeminormSum_nonneg K₁ K₂ (haU t₀))
      (uniformSeminormSum_nonneg L₁ L₂ hb_sub)
      (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum K₁ K₂ (haU t₀) hγ hδ)
      (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum L₁ L₂ hb_sub hγ hδ)

/-- `ContinuousOnUniform` is preserved by `Symbol.uniformSharp`. -/
theorem ContinuousOnUniform.uniformSharp
    {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {m' m : ℝ} {S : Set ℝ} {a : ℝ → Symbol n W U m'} {b : ℝ → Symbol n V W m}
    (ha : ContinuousOnUniform S a) (hb : ContinuousOnUniform S b)
    (haU : ∀ t, (a t).IsUniform) (hbU : ∀ t, (b t).IsUniform) :
    ContinuousOnUniform S (fun t ↦ Symbol.uniformSharp (a t) (b t) (hbU t)) := by
  have heq : (fun t ↦ Symbol.uniformSharp (a t) (b t) (hbU t)) =
      fun t ↦ Symbol.inclusion (by simp)
        (Symbol.uniformSharpRemainder (a t) (haU t) (b t) (hbU t) 0) :=
    funext fun t ↦ uniformSharp_eq_inclusion_remainder_zero (haU t) (hbU t)
  rw [heq]
  exact (ContinuousOnUniform.uniformSharpRemainder ha hb haU hbU 0).inclusion (by simp)

end Continuity

end PaperLib.PseudodifferentialHyperbolic
