module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformAdjoint

import PaperLib.Analysis.Pseudodifferential.UniformAdjointSlice
import PaperLib.Analysis.PseudodifferentialHyperbolic.LatticeSymbol
import PaperLib.Analysis.PseudodifferentialHyperbolic.QuantizationBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Quantitative Uniform Adjoint Seminorm Bounds, `S⁰` Operator Bounds, and Real-Symbol Energy

This module establishes quantitative global uniform seminorm bounds for the formal `L²` adjoint and
adjoint remainders of uniform Hörmander symbols, a quantitative Calderón–Vaillancourt operator-norm
bound on `H⁰(ℝⁿ, V)`, and the `L²` skew-adjointness energy estimate for real-valued scalar `S¹`
symbols.

## Main declarations

- `PaperLib.PseudodifferentialHyperbolic.exists_uniformSeminorm_uniformAdjointRemainder_le`:
  quantitative uniform seminorm bound for `Symbol.uniformAdjointRemainder a ha N` with constants
  and derivative orders `(C, K₁, K₂)` independent of `a`.
- `PaperLib.PseudodifferentialHyperbolic.exists_uniformSeminorm_uniformAdjoint_le`:
  quantitative uniform seminorm bound for `Symbol.uniformAdjoint a ha`.
- `PaperLib.PseudodifferentialHyperbolic.exists_norm_sobolevMap_zero_le`:
  quantitative Calderón–Vaillancourt operator-norm bound `‖sobolevMap 0 a ha‖ ≤ C * Ma` on
  `H⁰(ℝⁿ, V)`.
- `PaperLib.PseudodifferentialHyperbolic.exists_abs_re_inner_I_smul_sobolevMap_le`:
  `L²` skew-adjointness energy bound
  `|Re ⟪i Op(a) u, u⟫| ≤ C * Ma * ‖u‖_{L²}²` for real-valued scalar uniform symbols `a ∈ S¹`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap Topology
  BesselPotentialSpace ENNReal

namespace PaperLib.PseudodifferentialHyperbolic

open TauCeti _root_.PseudodifferentialHyperbolic

/-! ### Quantitative uniform spatial decay of localized adjoint remainders -/

section QuantitativeLocalizedRemainder

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

private def shiftIntegrand {m : ℝ} (a : Symbol n V W m) (s : ℝ)
    (x ξ θ : CoordinateSpace n) : V →L[ℂ] W :=
  (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (y, ξ - s • θ)) θ

private lemma abs_mul_two_pi_le {t : ℝ} (ht : |t| ≤ 2) : |t * (2 * π)| ≤ 4 * π := by
  rw [abs_mul, abs_of_pos two_pi_pos]
  nlinarith [pi_pos]

omit [CompleteSpace V] [CompleteSpace W] in
private lemma exists_norm_shiftIntegrand_le {m : ℝ} {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 4 * π → ∀ x ξ θ : CoordinateSpace n,
      ‖shiftIntegrand a s x ξ θ‖ ≤
        C * ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_fourier_slice_sub_smul_le (4 * π)
  refine ⟨C, hC0, fun s hs x ξ θ ↦ ?_⟩
  rw [shiftIntegrand, norm_smul, Circle.norm_coe, one_mul]
  exact hC s hs θ ξ

omit [CompleteSpace V] [CompleteSpace W] in
private lemma hasDerivAt_shiftIntegrand {m : ℝ} {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (t : ℝ) (x ξ θ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ shiftIntegrand a (t * (2 * π)) x ξ θ)
      (∑ j, Complex.I •
        shiftIntegrand (Symbol.spatialDeriv j (Symbol.frequencyDeriv j a))
          (t * (2 * π)) x ξ θ) t := by
  set ζ := ξ - (t * (2 * π)) • θ
  have hF := ha.hasFDerivAt_fourier_slice θ ζ
  have hl : HasDerivAt (fun t : ℝ ↦ ξ - (t * (2 * π)) • θ) (-((2 * π) • θ)) t := by
    simpa using (((hasDerivAt_id t).mul_const (2 * π)).smul_const θ).const_sub ξ
  have h := (hF.comp_hasDerivAt t hl).const_smul (𝐞 ⟪θ, x⟫ : ℂ)
  refine h.congr_deriv ?_
  have hD (j : Fin n) : (∫ y, (𝐞 (-⟪y, θ⟫) : ℂ) •
      fderiv ℝ (fun ζ ↦ a.coefficient (y, ζ)) ζ) (EuclideanSpace.single j 1) =
        𝓕 (fun y ↦ (Symbol.frequencyDeriv j a).coefficient (y, ζ)) θ := by
    rw [← ha.coordinateDeriv_fourier_slice j θ ζ, coordinateDeriv_cons, coordinateDeriv_nil,
      hF.fderiv]
  rw [ContinuousLinearMap.apply_eq_sum_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hD, shiftIntegrand, (ha.frequencyDeriv j).fourier_spatialDeriv_slice,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  linear_combination (-(↑(𝐞 ⟪θ, x⟫) * 2 * ↑π * ↑(θ.ofLp j)) : ℂ) * Complex.I_sq

private def scaledAdjoint {m : ℝ} (a : Symbol n V W m) (t : ℝ)
    (x ξ : CoordinateSpace n) : W →L[ℂ] V :=
  ContinuousLinearMap.adjoint (∫ θ, shiftIntegrand a (t * (2 * π)) x ξ θ)

private lemma scaledAdjoint_one {m : ℝ} {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (x ξ : CoordinateSpace n) :
    scaledAdjoint a 1 x ξ = (Symbol.adjoint a ha).coefficient (x, ξ) := by
  simp only [scaledAdjoint, shiftIntegrand, one_mul, Symbol.coefficient_adjoint]

private lemma scaledAdjoint_zero {m : ℝ} {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (x ξ : CoordinateSpace n) :
    scaledAdjoint a 0 x ξ = ContinuousLinearMap.adjoint (a.coefficient (x, ξ)) := by
  set f : CoordinateSpace n → V →L[ℂ] W := fun y ↦ a.coefficient (y, ξ)
  set φ : 𝓢(CoordinateSpace n, V →L[ℂ] W) := ha.sliceSchwartz ξ
  have hfS : ⇑φ = f := ha.coe_sliceSchwartz ξ
  have hFS : 𝓕 f = ⇑(𝓕 φ : 𝓢(CoordinateSpace n, V →L[ℂ] W)) := by
    rw [SchwartzMap.fourier_coe, hfS]
  have hint : Integrable (𝓕 f) := hFS ▸ (𝓕 φ : 𝓢(CoordinateSpace n, V →L[ℂ] W)).integrable
  have hinv : 𝓕⁻ (𝓕 f) = f :=
    Continuous.fourierInv_fourier_eq (hfS ▸ φ.continuous) (hfS ▸ φ.integrable) hint
  rw [scaledAdjoint]
  congr 1
  calc ∫ θ, shiftIntegrand a (0 * (2 * π)) x ξ θ = 𝓕⁻ (𝓕 f) x := by
        simp only [shiftIntegrand, zero_mul, zero_smul, sub_zero, Real.fourierInv_eq,
          Circle.smul_def, f]
    _ = f x := by rw [hinv]

private lemma hasDerivAt_scaledAdjoint {m : ℝ} {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {t₀ : ℝ} (ht₀ : |t₀| ≤ 1) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ scaledAdjoint a t x ξ)
      ((-Complex.I) • ∑ j,
        scaledAdjoint (Symbol.spatialDeriv j (Symbol.frequencyDeriv j a)) t₀ x ξ) t₀ := by
  have hb (j : Fin n) := (ha.frequencyDeriv j).spatialDeriv j
  choose C hC0 hC using fun j ↦ exists_norm_shiftIntegrand_le (hb j)
  have hball : ∀ t ∈ Metric.ball t₀ 1, |t * (2 * π)| ≤ 4 * π := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t t₀
    exact abs_mul_two_pi_le (by linarith)
  set F' : ℝ → CoordinateSpace n → V →L[ℂ] W := fun t θ ↦
    ∑ j, Complex.I •
      shiftIntegrand (Symbol.spatialDeriv j (Symbol.frequencyDeriv j a)) (t * (2 * π)) x ξ θ
  set bound : CoordinateSpace n → ℝ := fun θ ↦
    ∑ j, C j * ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2))
  have hint (j : Fin n) : Integrable fun θ ↦ Complex.I •
      shiftIntegrand (Symbol.spatialDeriv j (Symbol.frequencyDeriv j a)) (t₀ * (2 * π)) x ξ θ :=
    ((hb j).integrable_fourierChar_smul_fourier_slice_sub_smul _ x ξ).fun_smul _
  have hbound : ∀ᵐ θ ∂(volume : Measure (CoordinateSpace n)), ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t θ‖ ≤ bound θ := .of_forall fun θ t ht ↦ by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hC j _ (hball t ht) x ξ θ
  have hbound_int : Integrable bound :=
    integrable_finsetSum _ fun j _ ↦
      (integrable_one_add_norm_rpow_neg_add_one.mul_const _).const_mul _
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t θ ↦ shiftIntegrand a (t * (2 * π)) x ξ θ) (F' := F')
    (Metric.ball_mem_nhds t₀ one_pos)
    (.of_forall fun t ↦
      (ha.continuous_fourierChar_smul_fourier_slice_sub_smul _ x ξ).aestronglyMeasurable)
    (ha.integrable_fourierChar_smul_fourier_slice_sub_smul _ x ξ)
    (continuous_finsetSum _ fun j _ ↦
      ((hb j).continuous_fourierChar_smul_fourier_slice_sub_smul _ x ξ).const_smul
        Complex.I).aestronglyMeasurable
    hbound hbound_int (.of_forall fun θ t _ ↦ hasDerivAt_shiftIntegrand ha t x ξ θ)
  have h' := adjointRealCLM.hasFDerivAt.comp_hasDerivAt t₀ h
  simp only [Function.comp_def, adjointRealCLM_apply] at h'
  refine h'.congr_deriv ?_
  simp only [F', integral_finsetSum _ fun j _ ↦ hint j, integral_smul, map_sum,
    LinearIsometryEquiv.map_smulₛₗ, Complex.conj_I, Finset.smul_sum, scaledAdjoint]

private def remainderAt {m : ℝ} (a : Symbol n V W m) (N : ℕ) (t : ℝ)
    (x ξ : CoordinateSpace n) : W →L[ℂ] V :=
  scaledAdjoint a t x ξ - ∑ k ∈ range N, t ^ k • (a.adjointTerm k).coefficient (x, ξ)

private lemma hasDerivAt_sum_pow_smul_adjointTerm {m : ℝ} (N : ℕ) (a : Symbol n V W m)
    (x ξ : CoordinateSpace n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ range (N + 1), t ^ k • (a.adjointTerm k).coefficient (x, ξ))
      (∑ k ∈ range N, t ^ k • ((-Complex.I) •
        ∑ j, ((Symbol.spatialDeriv j (Symbol.frequencyDeriv j a)).adjointTerm k).coefficient
          (x, ξ))) t := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) fun k _ ↦
    (hasDerivAt_pow k t).smul_const ((a.adjointTerm k).coefficient (x, ξ))
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Symbol.coefficient_adjointTerm_succ, Nat.add_sub_cancel, mul_comm, mul_smul]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

private lemma hasDerivAt_remainderAt {m : ℝ} {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (N : ℕ) {t : ℝ} (ht : |t| ≤ 1) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ remainderAt a (N + 1) t x ξ)
      ((-Complex.I) • ∑ j,
        remainderAt (Symbol.spatialDeriv j (Symbol.frequencyDeriv j a)) N t x ξ) t := by
  refine ((hasDerivAt_scaledAdjoint ha ht x ξ).fun_sub
    (hasDerivAt_sum_pow_smul_adjointTerm N a x ξ t)).congr_deriv ?_
  simp only [remainderAt, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (t ^ _)]
  rw [Finset.sum_comm]

private lemma remainderAt_zero {m : ℝ} {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (N : ℕ) (x ξ : CoordinateSpace n) : remainderAt a (N + 1) 0 x ξ = 0 := by
  rw [remainderAt, scaledAdjoint_zero ha, Finset.sum_range_succ']
  simp

private lemma scaledAdjoint_eq_add {m : ℝ} {a₀ a₁ a₂ : Symbol n V W m}
    (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport)
    (heq : a₀.coefficient = a₁.coefficient + a₂.coefficient) (t : ℝ) (x ξ : CoordinateSpace n) :
    scaledAdjoint a₀ t x ξ = scaledAdjoint a₁ t x ξ + scaledAdjoint a₂ t x ξ := by
  have hint1 := ha₁.integrable_fourierChar_smul_fourier_slice_sub_smul (t * (2 * π)) x ξ
  have hint2 := ha₂.integrable_fourierChar_smul_fourier_slice_sub_smul (t * (2 * π)) x ξ
  simp only [scaledAdjoint, shiftIntegrand, ← map_add, ← integral_add hint1 hint2]
  congr 1
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  have hslice : (fun y ↦ a₀.coefficient (y, ξ - (t * (2 * π)) • θ)) =
      (fun y ↦ a₁.coefficient (y, ξ - (t * (2 * π)) • θ)) +
        (fun y ↦ a₂.coefficient (y, ξ - (t * (2 * π)) • θ)) :=
    funext fun y ↦ congrFun heq (y, ξ - (t * (2 * π)) • θ)
  have hi1 : Integrable (fun y ↦ a₁.coefficient (y, ξ - (t * (2 * π)) • θ)) :=
    (a₁.contDiff_coefficient.continuous.comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (ha₁.hasCompactSupport_slice _)
  have hi2 : Integrable (fun y ↦ a₂.coefficient (y, ξ - (t * (2 * π)) • θ)) :=
    (a₂.contDiff_coefficient.continuous.comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (ha₂.hasCompactSupport_slice _)
  simp only [hslice, hi1.fourier_add hi2, Pi.add_apply, smul_add]

private lemma coefficient_adjointTerm_eq_add {m : ℝ} {a₀ a₁ a₂ : Symbol n V W m}
    (heq : a₀.coefficient = a₁.coefficient + a₂.coefficient) (k : ℕ)
    (x ξ : CoordinateSpace n) :
    (a₀.adjointTerm k).coefficient (x, ξ) =
      (a₁.adjointTerm k).coefficient (x, ξ) + (a₂.adjointTerm k).coefficient (x, ξ) := by
  simp only [Symbol.coefficient_adjointTerm, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [heq, mixedDeriv_add a₁.contDiff_coefficient a₂.contDiff_coefficient, map_add]

private lemma remainderAt_eq_add {m : ℝ} {a₀ a₁ a₂ : Symbol n V W m}
    (ha₁ : a₁.HasCompactSpatialSupport) (ha₂ : a₂.HasCompactSpatialSupport)
    (heq : a₀.coefficient = a₁.coefficient + a₂.coefficient)
    (N : ℕ) (t : ℝ) (x ξ : CoordinateSpace n) :
    remainderAt a₀ N t x ξ = remainderAt a₁ N t x ξ + remainderAt a₂ N t x ξ := by
  simp only [remainderAt, scaledAdjoint_eq_add ha₁ ha₂ heq,
    coefficient_adjointTerm_eq_add heq, smul_add, Finset.sum_add_distrib]
  abel

private lemma coefficient_adjoint_eq_add {m : ℝ} {a₀ a₁ a₂ : Symbol n V W m}
    (ha₀ : a₀.HasCompactSpatialSupport) (ha₁ : a₁.HasCompactSpatialSupport)
    (ha₂ : a₂.HasCompactSpatialSupport)
    (heq : a₀.coefficient = a₁.coefficient + a₂.coefficient)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (Symbol.adjoint a₀ ha₀).coefficient p =
      (Symbol.adjoint a₁ ha₁).coefficient p + (Symbol.adjoint a₂ ha₂).coefficient p := by
  obtain ⟨x, ξ⟩ := p
  rw [← scaledAdjoint_one ha₀, ← scaledAdjoint_one ha₁, ← scaledAdjoint_one ha₂]
  exact scaledAdjoint_eq_add ha₁ ha₂ heq 1 x ξ

/-- Quantitative uniform spatial decay of `scaledAdjoint` for a cutoff symbol. -/
private lemma exists_decay_scaledAdjoint_cutoffSymbol_quant
    (m : ℝ) (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) :
    ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n V W m} (_ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        ∀ (c : CoordinateSpace n) (t : ℝ), |t| ≤ 2 →
          ∀ (x ξ : CoordinateSpace n),
            (1 + ‖x - c‖) ^ (2 * n) *
              ‖scaledAdjoint (Symbol.cutoffSymbol φ hφ hφs c a) t x ξ‖ ≤
              (C * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  choose D K₁ K₂ hD0 hD using fun (w : List (Fin n)) ↦
    exists_norm_coordinateDeriv_adjSlice_le_quant (V := V) (W := W) w m φ hφ hφs
      (R := 4 * π) (r := (n : ℝ) + 1) (by linarith [Real.two_le_pi])
  let K₁₀ : ℕ := Finset.univ.sup fun q : Fin (2 * n + 1) ↦
    Finset.univ.sup fun w : Fin q.val → Fin n ↦ K₁ (List.ofFn w)
  let K₂₀ : ℕ := Finset.univ.sup fun q : Fin (2 * n + 1) ↦
    Finset.univ.sup fun w : Fin q.val → Fin n ↦ K₂ (List.ofFn w)
  set I : ℝ := ∫ θ : CoordinateSpace n, (1 + ‖θ‖) ^ (-((n : ℝ) + 1))
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  let M : ℕ → ℝ := fun p ↦ ∑ w : Fin p → Fin n, D (List.ofFn w)
  have hM0 (p : ℕ) : 0 ≤ M p := Finset.sum_nonneg fun _ _ ↦ hD0 _
  let C₀ : ℝ := ∑ p ∈ range (2 * n + 1), M p
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ ↦ hM0 p
  refine ⟨2 ^ (2 * n) * (C₀ * I), K₁₀, K₂₀, by positivity,
    fun {a} ha {Ma} hMa0 hMa c t ht x ξ ↦ ?_⟩
  set f := adjSlice φ c a (t * (2 * π)) ξ
  have hf_cd : ContDiff ℝ (2 * n : ℕ) f :=
    (contDiff_adjSlice φ hφ hφs c a (t * (2 * π)) ξ).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hpt (p : ℕ) (hp : p ≤ 2 * n) (θ : CoordinateSpace n) :
      ‖iteratedFDeriv ℝ p f θ‖ ≤
        (C₀ * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-((n : ℝ) + 1)) := by
    have h1 : ‖iteratedFDeriv ℝ p f θ‖ ≤
        (M p * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖) ^ (-((n : ℝ) + 1)) := by
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hf_cd.of_le (by exact_mod_cast hp)) θ).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hq : p < 2 * n + 1 := Nat.lt_succ_of_le hp
      have hK1 : K₁ (List.ofFn w) ≤ K₁₀ :=
        (Finset.le_sup (f := fun w' : Fin p → Fin n ↦ K₁ (List.ofFn w'))
          (Finset.mem_univ w)).trans
          (Finset.le_sup (f := fun q : Fin (2 * n + 1) ↦
            Finset.univ.sup fun w' : Fin q.val → Fin n ↦ K₁ (List.ofFn w'))
            (Finset.mem_univ (⟨p, hq⟩ : Fin (2 * n + 1))))
      have hK2 : K₂ (List.ofFn w) ≤ K₂₀ :=
        (Finset.le_sup (f := fun w' : Fin p → Fin n ↦ K₂ (List.ofFn w'))
          (Finset.mem_univ w)).trans
          (Finset.le_sup (f := fun q : Fin (2 * n + 1) ↦
            Finset.univ.sup fun w' : Fin q.val → Fin n ↦ K₂ (List.ofFn w'))
            (Finset.mem_univ (⟨p, hq⟩ : Fin (2 * n + 1))))
      exact hD (List.ofFn w) ha hMa0
        (fun γ δ hγ hδ ↦ hMa γ δ (hγ.trans hK1) (hδ.trans hK2)) c _ (abs_mul_two_pi_le ht) ξ θ
    refine h1.trans ?_
    gcongr
    exact Finset.single_le_sum (fun q _ ↦ hM0 q) (Finset.mem_range_succ_iff.2 hp)
  have hint (p : ℕ) (hp : p ≤ 2 * n) : Integrable (iteratedFDeriv ℝ p f) := by
    have hcont : Continuous (iteratedFDeriv ℝ p f) :=
      hf_cd.continuous_iteratedFDeriv (by exact_mod_cast hp)
    refine (integrable_one_add_norm_rpow_neg_add_one.const_mul
      ((C₀ * Ma) * (1 + ‖ξ‖ ^ 2) ^ (m / 2))).mono' hcont.aestronglyMeasurable
      (.of_forall fun θ ↦ hpt p hp θ)
  have hB (p : ℕ) (hp : p ≤ 2 * n) :
      ∫ θ, ‖iteratedFDeriv ℝ p f θ‖ ≤ (C₀ * Ma) * I * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    refine (integral_mono (hint p hp).norm
      (integrable_one_add_norm_rpow_neg_add_one.const_mul _) (hpt p hp)).trans_eq ?_
    rw [integral_const_mul]
    ring
  have hdec := one_add_norm_pow_mul_norm_fourier_le_of_integral_iteratedFDeriv hf_cd hint hB (c - x)
  rw [norm_sub_rev,
    ← integral_shiftIntegrand_cutoffSymbol_eq_fourier_adjSlice φ hφ hφs] at hdec
  have hnorm : ‖scaledAdjoint (Symbol.cutoffSymbol φ hφ hφs c a) t x ξ‖ =
      ‖∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) •
        𝓕 (fun y ↦ (Symbol.cutoffSymbol φ hφ hφs c a).coefficient (y, ξ -
          (t * (2 * π)) • θ)) θ‖ := by
    rw [scaledAdjoint, LinearIsometryEquiv.norm_map]
    rfl
  rw [hnorm]
  exact hdec.trans_eq (by ring)

/-- Quantitative uniform spatial decay of `remainderAt (cutoffSymbol φ c a) N t x ξ`
for `t ∈ [0, 1]`. -/
private lemma exists_decay_remainderAt_cutoffSymbol_quant (N : ℕ) :
    ∀ (m : ℝ) (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ),
      ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
        ∀ {a : Symbol n V W m} (_ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
          (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
            uniformSeminorm γ δ a ≤ Ma) →
          ∀ (c : CoordinateSpace n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
            ∀ (x ξ : CoordinateSpace n),
              (1 + ‖x - c‖) ^ (2 * n) *
                ‖remainderAt (Symbol.cutoffSymbol φ hφ hφs c a) N t x ξ‖ ≤
                (C * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N) / 2) := by
  induction N with
  | zero =>
    intro m φ hφ hφs
    obtain ⟨C, K₁, K₂, hC0, hC⟩ :=
      exists_decay_scaledAdjoint_cutoffSymbol_quant (V := V) (W := W) m φ hφ hφs
    refine ⟨C, K₁, K₂, hC0, fun {a} ha {Ma} hMa0 hMa c t ht x ξ ↦ ?_⟩
    have ht2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [remainderAt, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero,
      sub_zero] using hC ha hMa0 hMa c t ht2 x ξ
  | succ N ih =>
    intro m φ hφ hφs
    choose C₁ K₁₁ K₂₁ hC₁0 hC₁ using fun j : Fin n ↦
      ih (m - 1) (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
        (hasCompactSupport_coordinateDeriv hφs [j])
    choose C₂ K₁₂ K₂₂ hC₂0 hC₂ using fun j : Fin n ↦
      ih (m - 1) φ hφ hφs
    let K₁ : ℕ := Finset.univ.sup fun j : Fin n ↦ max (K₁₁ j) (K₁₂ j + 1)
    let K₂ : ℕ := Finset.univ.sup fun j : Fin n ↦ max (K₂₁ j + 1) (K₂₂ j + 1)
    refine ⟨∑ j, (C₁ j + C₂ j), K₁, K₂,
      Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j),
      fun {a} ha {Ma} hMa0 hMa c t ht x ξ ↦ ?_⟩
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m - 1 - N) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m - ((N + 1 : ℕ) : ℝ)) / 2) := by
      congr 1; push_cast; ring
    have hsplit (j : Fin n) (s : ℝ) :
        remainderAt (Symbol.spatialDeriv j
            (Symbol.frequencyDeriv j (Symbol.cutoffSymbol φ hφ hφs c a))) N s x ξ =
          remainderAt (Symbol.cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
            (hasCompactSupport_coordinateDeriv hφs [j]) c (Symbol.frequencyDeriv j a)) N s x ξ +
          remainderAt (Symbol.cutoffSymbol φ hφ hφs c
            (Symbol.spatialDeriv j (Symbol.frequencyDeriv j a))) N s x ξ := by
      refine remainderAt_eq_add (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)
        (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) ?_ N s x ξ
      rw [Symbol.frequencyDeriv_cutoffSymbol, Symbol.spatialDeriv_cutoffSymbol]
      rfl
    have hpos : (0 : ℝ) < (1 + ‖x - c‖) ^ (2 * n) := by positivity
    let B : ℝ := ((∑ j, (C₁ j + C₂ j)) * Ma) *
      (1 + ‖ξ‖ ^ 2) ^ ((m - ((N + 1 : ℕ) : ℝ)) / 2) * ((1 + ‖x - c‖) ^ (2 * n))⁻¹
    have hB0 : 0 ≤ B := by
      have hS : 0 ≤ ∑ j, (C₁ j + C₂ j) :=
        Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁0 j) (hC₂0 j)
      positivity
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖(-Complex.I) • ∑ j, remainderAt
            (Symbol.spatialDeriv j (Symbol.frequencyDeriv j
              (Symbol.cutoffSymbol φ hφ hφs c a))) N s x ξ‖ ≤ B := by
      intro s hs
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans ?_
      rw [le_mul_inv_iff₀ hpos, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hsplit j s]
      have hMa1 : ∀ γ δ : List (Fin n), γ.length ≤ K₁₁ j → δ.length ≤ K₂₁ j →
          uniformSeminorm γ δ (Symbol.frequencyDeriv j a) ≤ Ma := fun γ δ hγ hδ ↦ by
        rw [uniformSeminorm_frequencyDeriv]
        refine hMa γ (δ ++ [j])
          ((hγ.trans (le_max_left _ _)).trans
            (Finset.le_sup (f := fun j' : Fin n ↦ max (K₁₁ j') (K₁₂ j' + 1)) (Finset.mem_univ j)))
          ?_
        simp only [List.length_append, List.length_singleton]
        exact ((Nat.add_le_add_right hδ 1).trans (le_max_left _ _)).trans
          (Finset.le_sup (f := fun j' : Fin n ↦ max (K₂₁ j' + 1) (K₂₂ j' + 1)) (Finset.mem_univ j))
      have hMa2 : ∀ γ δ : List (Fin n), γ.length ≤ K₁₂ j → δ.length ≤ K₂₂ j →
          uniformSeminorm γ δ (Symbol.spatialDeriv j (Symbol.frequencyDeriv j a)) ≤ Ma :=
        fun γ δ hγ hδ ↦ by
          rw [uniformSeminorm_spatialDeriv, uniformSeminorm_frequencyDeriv]
          refine hMa (γ ++ [j]) (δ ++ [j]) ?_ ?_
          · simp only [List.length_append, List.length_singleton]
            exact ((Nat.add_le_add_right hγ 1).trans (le_max_right _ _)).trans
              (Finset.le_sup (f := fun j' : Fin n ↦ max (K₁₁ j') (K₁₂ j' + 1)) (Finset.mem_univ j))
          · simp only [List.length_append, List.length_singleton]
            exact ((Nat.add_le_add_right hδ 1).trans (le_max_right _ _)).trans
              (Finset.le_sup (f := fun j' : Fin n ↦ max (K₂₁ j' + 1) (K₂₂ j' + 1))
                (Finset.mem_univ j))
      have h1 := hC₁ j (ha.frequencyDeriv j) hMa0 hMa1 c s (Set.Ico_subset_Icc_self hs) x ξ
      have h2 := hC₂ j ((ha.frequencyDeriv j).spatialDeriv j) hMa0 hMa2 c s
        (Set.Ico_subset_Icc_self hs) x ξ
      rw [hw] at h1 h2
      have htri := norm_add_le
        (remainderAt (Symbol.cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
          (hasCompactSupport_coordinateDeriv hφs [j]) c (Symbol.frequencyDeriv j a)) N s x ξ)
        (remainderAt (Symbol.cutoffSymbol φ hφ hφs c
          (Symbol.spatialDeriv j (Symbol.frequencyDeriv j a))) N s x ξ)
      nlinarith
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hasDerivAt_remainderAt
        (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N
        (abs_le.2 ⟨by linarith [hs.1], hs.2⟩) x ξ).hasDerivWithinAt) hbound t ht
    rw [remainderAt_zero (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a),
      sub_zero, sub_zero] at hmv
    have hle : ‖remainderAt (Symbol.cutoffSymbol φ hφ hφs c a) (N + 1) t x ξ‖ ≤ B :=
      hmv.trans (mul_le_of_le_one_right hB0 ht.2)
    rw [mul_comm, ← le_mul_inv_iff₀ hpos]
    exact hle

/-- Quantitative uniform `(1 + ‖x - c‖)^(2n)` spatial decay for all mixed derivatives of the
localized adjoint remainder `(cutoffSymbol φ c a).adjointRemainder _ N`. -/
private lemma exists_decay_mixedDeriv_adjointRemainder_cutoffSymbol_quant
    (N : ℕ) (α β : List (Fin n)) :
    ∀ (m : ℝ) (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ),
      ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
        ∀ {a : Symbol n V W m} (_ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
          (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
            uniformSeminorm γ δ a ≤ Ma) →
          ∀ (c x ξ : CoordinateSpace n),
            (1 + ‖x - c‖) ^ (2 * n) *
              ‖mixedDeriv α β ((Symbol.cutoffSymbol φ hφ hφs c a).adjointRemainder
                (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N).coefficient x ξ‖ ≤
              (C * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by simpa [List.length_eq_zero_iff] using hD
    intro m φ hφ hφs
    obtain ⟨C, K₁, K₂, hC0, hC⟩ :=
      exists_decay_remainderAt_cutoffSymbol_quant (V := V) (W := W) N m φ hφ hφs
    refine ⟨C, K₁, K₂, hC0, fun {a} ha {Ma} hMa0 hMa c x ξ ↦ ?_⟩
    have hcoeff : ((Symbol.cutoffSymbol φ hφ hφs c a).adjointRemainder
        (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N).coefficient (x, ξ) =
        remainderAt (Symbol.cutoffSymbol φ hφ hφs c a) N 1 x ξ := by
      simp [Symbol.coefficient_adjointRemainder, remainderAt,
        scaledAdjoint_one (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a)]
    rw [mixedDeriv_nil_nil, hcoeff]
    simpa only [List.length_nil, Nat.cast_zero, sub_zero] using
      hC ha hMa0 hMa c 1 ⟨zero_le_one, le_rfl⟩ x ξ
  | succ D ih =>
    intro m φ hφ hφs
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · have hlen : α'.length + ([] : List (Fin n)).length = D := by
          simp only [List.length_append, List.length_singleton, List.length_nil] at hD ⊢
          omega
        obtain ⟨C₁, K₁₁, K₂₁, hC₁0, hC₁⟩ := ih α' [] hlen m (coordinateDeriv [j] φ)
          (hφ.coordinateDeriv [j]) (hasCompactSupport_coordinateDeriv hφs [j])
        obtain ⟨C₂, K₁₂, K₂₂, hC₂0, hC₂⟩ := ih α' [] hlen m φ hφ hφs
        refine ⟨C₁ + C₂, max K₁₁ (K₁₂ + 1), max K₂₁ K₂₂, by positivity,
          fun {a} ha {Ma} hMa0 hMa c x ξ ↦ ?_⟩
        let s0 := (Symbol.cutoffSymbol φ hφ hφs c a).adjointRemainder
          (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N
        let s1 := (Symbol.cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
          (hasCompactSupport_coordinateDeriv hφs [j]) c a).adjointRemainder
          (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
        let s2 := (Symbol.cutoffSymbol φ hφ hφs c (Symbol.spatialDeriv j a)).adjointRemainder
          (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
        have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
            coordinateDeriv [j] (fun y ↦ s0.coefficient (y, q.2)) q.1) =
            s1.coefficient + s2.coefficient := by
          funext ⟨y, η⟩
          dsimp only [Pi.add_apply]
          rw [← Symbol.coefficient_spatialDeriv]
          have hadj : (Symbol.spatialDeriv j (Symbol.adjoint (Symbol.cutoffSymbol φ hφ hφs c a)
              (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a))).coefficient (y, η) =
              (Symbol.adjoint (Symbol.cutoffSymbol (coordinateDeriv [j] φ)
                (hφ.coordinateDeriv [j]) (hasCompactSupport_coordinateDeriv hφs [j]) c a)
                (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)).coefficient (y, η) +
              (Symbol.adjoint (Symbol.cutoffSymbol φ hφ hφs c (Symbol.spatialDeriv j a))
                (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)).coefficient (y, η) := by
            rw [Symbol.spatialDeriv_adjoint]
            exact coefficient_adjoint_eq_add _
              (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)
              (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _)
              (by rw [Symbol.spatialDeriv_cutoffSymbol]; rfl) (y, η)
          have hterm (k : ℕ) :
              (Symbol.spatialDeriv j ((Symbol.cutoffSymbol φ hφ hφs c a).adjointTerm k)).coefficient
                (y, η) =
              ((Symbol.cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
                (hasCompactSupport_coordinateDeriv hφs [j]) c a).adjointTerm k).coefficient (y, η) +
              ((Symbol.cutoffSymbol φ hφ hφs c (Symbol.spatialDeriv j a)).adjointTerm k).coefficient
                (y, η) := by
            rw [Symbol.spatialDeriv_adjointTerm]
            exact coefficient_adjointTerm_eq_add (by rw [Symbol.spatialDeriv_cutoffSymbol]; rfl)
              k y η
          have hrem : (Symbol.spatialDeriv j s0).coefficient (y, η) =
              (Symbol.spatialDeriv j (Symbol.adjoint (Symbol.cutoffSymbol φ hφ hφs c a)
                (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a))).coefficient (y, η) -
              ∑ k ∈ range N, (Symbol.spatialDeriv j
                ((Symbol.cutoffSymbol φ hφ hφs c a).adjointTerm k)).coefficient (y, η) := by
            have h := congrFun (congrArg Symbol.coefficient
              (congrArg (Symbol.spatialDeriv j)
                (Symbol.adjoint_eq_sum_adjointTerm_add_adjointRemainder
                (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N))) (y, η)
            simp only [map_add, map_sum, Symbol.spatialDeriv_inclusion, Symbol.coefficient_add,
              Symbol.coefficient_sum, Symbol.coefficient_inclusion, Pi.add_apply,
              Finset.sum_apply] at h
            exact eq_sub_of_add_eq' h.symm
          rw [hrem, hadj]
          simp only [s1, s2, Symbol.coefficient_adjointRemainder, Pi.sub_apply, Finset.sum_apply,
            hterm, Finset.sum_add_distrib]
          abel
        have hMa1 : ∀ γ δ : List (Fin n), γ.length ≤ K₁₁ → δ.length ≤ K₂₁ →
            uniformSeminorm γ δ a ≤ Ma := fun γ δ hγ hδ ↦
          hMa γ δ (hγ.trans (le_max_left _ _)) (hδ.trans (le_max_left _ _))
        have hMa2 : ∀ γ δ : List (Fin n), γ.length ≤ K₁₂ → δ.length ≤ K₂₂ →
            uniformSeminorm γ δ (Symbol.spatialDeriv j a) ≤ Ma := fun γ δ hγ hδ ↦ by
          rw [uniformSeminorm_spatialDeriv]
          refine hMa (γ ++ [j]) δ ?_ (hδ.trans (le_max_right _ _))
          simp only [List.length_append, List.length_singleton]
          exact (Nat.add_le_add_right hγ 1).trans (le_max_right _ _)
        rw [← mixedDeriv_coordinateDeriv_fst s0.contDiff_coefficient, hfun,
          mixedDeriv_add s1.contDiff_coefficient s2.contDiff_coefficient]
        have hpos : (0 : ℝ) ≤ (1 + ‖x - c‖) ^ (2 * n) := by positivity
        calc (1 + ‖x - c‖) ^ (2 * n) *
              ‖mixedDeriv α' [] s1.coefficient x ξ + mixedDeriv α' [] s2.coefficient x ξ‖
            ≤ (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s1.coefficient x ξ‖ +
              (1 + ‖x - c‖) ^ (2 * n) * ‖mixedDeriv α' [] s2.coefficient x ξ‖ := by
                nlinarith [norm_add_le (mixedDeriv α' [] s1.coefficient x ξ)
                  (mixedDeriv α' [] s2.coefficient x ξ)]
          _ ≤ (C₁ * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - ([] : List (Fin n)).length) / 2) +
              (C₂ * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - ([] : List (Fin n)).length) / 2) :=
              add_le_add (hC₁ ha hMa0 hMa1 c x ξ) (hC₂ (ha.spatialDeriv j) hMa0 hMa2 c x ξ)
          _ = ((C₁ + C₂) * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - ([] : List (Fin n)).length) / 2) := by
              ring
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C₁, K₁₁, K₂₁, hC₁0, hC₁⟩ := ih α β' hlen (m - 1) φ hφ hφs
      refine ⟨C₁, K₁₁, K₂₁ + 1, hC₁0, fun {a} ha {Ma} hMa0 hMa c x ξ ↦ ?_⟩
      let s0 := (Symbol.cutoffSymbol φ hφ hφs c a).adjointRemainder
        (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N
      let s1 := (Symbol.cutoffSymbol φ hφ hφs c (Symbol.frequencyDeriv j a)).adjointRemainder
        (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N
      have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
          coordinateDeriv [j] (fun η ↦ s0.coefficient (q.1, η)) q.2) = s1.coefficient := by
        funext ⟨y, η⟩
        dsimp only
        rw [← Symbol.coefficient_frequencyDeriv]
        have hrem : (Symbol.frequencyDeriv j s0).coefficient (y, η) =
            (Symbol.frequencyDeriv j (Symbol.adjoint (Symbol.cutoffSymbol φ hφ hφs c a)
              (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a))).coefficient (y, η) -
            ∑ k ∈ range N, (Symbol.frequencyDeriv j
              ((Symbol.cutoffSymbol φ hφ hφs c a).adjointTerm k)).coefficient (y, η) := by
          have h := congrFun (congrArg Symbol.coefficient
            (congrArg (Symbol.frequencyDeriv j)
              (Symbol.adjoint_eq_sum_adjointTerm_add_adjointRemainder
                (Symbol.hasCompactSpatialSupport_cutoffSymbol φ hφ hφs c a) N))) (y, η)
          simp only [map_add, map_sum, Symbol.frequencyDeriv_inclusion, Symbol.coefficient_add,
            Symbol.coefficient_sum, Symbol.coefficient_inclusion, Pi.add_apply,
            Finset.sum_apply] at h
          exact eq_sub_of_add_eq' h.symm
        rw [hrem, Symbol.frequencyDeriv_adjoint]
        simp only [s1, Symbol.coefficient_adjointRemainder, Pi.sub_apply, Finset.sum_apply,
          Symbol.coefficient_frequencyDeriv_adjointTerm, Symbol.frequencyDeriv_cutoffSymbol]
      have hexp : (m - 1 - N - β'.length) / 2 = (m - N - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have hMa1 : ∀ γ δ : List (Fin n), γ.length ≤ K₁₁ → δ.length ≤ K₂₁ →
          uniformSeminorm γ δ (Symbol.frequencyDeriv j a) ≤ Ma := fun γ δ hγ hδ ↦ by
        rw [uniformSeminorm_frequencyDeriv]
        refine hMa γ (δ ++ [j]) hγ ?_
        simp only [List.length_append, List.length_singleton]
        exact Nat.add_le_add_right hδ 1
      rw [← mixedDeriv_coordinateDeriv_snd, hfun, ← hexp]
      exact hC₁ (ha.frequencyDeriv j) hMa0 hMa1 c x ξ

omit [CompleteSpace V] [CompleteSpace W] in
private lemma latticePiece_eq_cutoffSymbol {m : ℝ} (a : Symbol n V W m) (k : Fin n → ℤ) :
    a.latticePiece k =
      Symbol.cutoffSymbol (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump
        (latticePoint k) a := by
  ext1; funext p
  rw [Symbol.coefficient_latticePiece, Symbol.coefficient_cutoffSymbol]

private lemma exists_decay_mixedDeriv_adjointRemainder_latticePiece_quant
    (m : ℝ) (N : ℕ) (α β : List (Fin n)) :
    ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n V W m} (_ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        ∀ (k : Fin n → ℤ) (x ξ : CoordinateSpace n),
          (1 + ‖x - latticePoint k‖) ^ (2 * n) *
            ‖mixedDeriv α β ((a.latticePiece k).adjointRemainder
              (a.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ ≤
            (C * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨C, K₁, K₂, hC0, hC⟩ :=
    exists_decay_mixedDeriv_adjointRemainder_cutoffSymbol_quant (V := V) (W := W) N α β m
      (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump
  refine ⟨C, K₁, K₂, hC0, fun {a} ha {Ma} hMa0 hMa k x ξ ↦ ?_⟩
  have hcoef : ((a.latticePiece k).adjointRemainder
      (a.hasCompactSpatialSupport_latticePiece k) N).coefficient =
      ((Symbol.cutoffSymbol (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump
        (latticePoint k) a).adjointRemainder
        (Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _) N).coefficient := by
    simp only [Symbol.coefficient_adjointRemainder, latticePiece_eq_cutoffSymbol]
  rw [hcoef]
  exact hC ha hMa0 hMa (latticePoint k) x ξ

private lemma mixedDeriv_uniformAdjointRemainder_eq_tsum
    {m : ℝ} (a : Symbol n V W m) (ha : a.IsUniform) (N : ℕ)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (Symbol.uniformAdjointRemainder a ha N).coefficient x ξ =
      ∑' k : Fin n → ℤ,
        mixedDeriv α β ((a.latticePiece k).adjointRemainder
          (a.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ := by
  have hs : ∀ α' β' : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k x' ξ',
      (1 + ‖x' - latticePoint k‖) ^ (2 * n) *
        ‖mixedDeriv α' β' ((a.latticePiece k).adjointRemainder
          (a.hasCompactSpatialSupport_latticePiece k) N).coefficient x' ξ'‖ ≤
        C * (1 + ‖ξ'‖ ^ 2) ^ ((m - N - β'.length) / 2) := by
    intro α' β'
    obtain ⟨C, K₁, K₂, hC0, hC⟩ :=
      exists_decay_mixedDeriv_adjointRemainder_latticePiece_quant (V := V) (W := W) m N α' β'
    obtain ⟨Ma, hMa0, hMa⟩ := exists_uniformSeminorm_bound ha K₁ K₂
    exact ⟨C * Ma, mul_nonneg hC0 hMa0, fun k x' ξ' ↦ hC ha hMa0 hMa k x' ξ'⟩
  let r' : Symbol n W V (m - N) := Symbol.symbolTsum
    (fun k ↦ (a.latticePiece k).adjointRemainder (a.hasCompactSpatialSupport_latticePiece k) N) hs
  have hcoeff : (Symbol.uniformAdjointRemainder a ha N).coefficient = r'.coefficient := by
    funext ⟨x', ξ'⟩
    rw [Symbol.coefficient_uniformAdjointRemainder, Symbol.coefficient_uniformAdjoint,
      Symbol.coefficient_symbolTsum]
    obtain ⟨C₀, K₁₀, K₂₀, hC₀0, hC₀⟩ :=
      exists_decay_mixedDeriv_adjointRemainder_latticePiece_quant (V := V) (W := W) m 0 [] []
    obtain ⟨Ma₀, hMa₀0, hMa₀⟩ := exists_uniformSeminorm_bound ha K₁₀ K₂₀
    have hsum_adj : Summable fun k : Fin n → ℤ ↦
        ((a.latticePiece k).adjoint (a.hasCompactSpatialSupport_latticePiece k)).coefficient
          (x', ξ') := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_inv_one_add_norm_pow x').mul_left ((C₀ * Ma₀) * (1 + ‖ξ'‖ ^ 2) ^ (m / 2))))
      have hpos : 0 < (1 + ‖x' - latticePoint k‖) ^ (2 * n) := by positivity
      rw [le_mul_inv_iff₀ hpos, mul_comm]
      simpa [mixedDeriv_nil_nil, Symbol.coefficient_adjointRemainder] using
        hC₀ ha hMa₀0 hMa₀ k x' ξ'
    have hpoly_zero (k : Fin n → ℤ) (hk : k ∉ localLatticeFinset x') :
        (∑ j ∈ range N, ((a.latticePiece k).adjointTerm j).coefficient (x', ξ')) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Symbol.coefficient_adjointTerm]
      suffices ∑ w : Fin j → Fin n, ContinuousLinearMap.adjoint
          (mixedDeriv (List.ofFn w) (List.ofFn w) (a.latticePiece k).coefficient x' ξ') = 0 by
        rw [this, smul_zero]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [Symbol.mixedDeriv_latticePiece_eq_zero a hk (List.ofFn w) (List.ofFn w) ξ', map_zero]
    have hsum_poly : Summable fun k : Fin n → ℤ ↦
        ∑ j ∈ range N, ((a.latticePiece k).adjointTerm j).coefficient (x', ξ') :=
      summable_of_ne_finset_zero (s := localLatticeFinset x') fun k hk ↦ hpoly_zero k hk
    have htsum_poly : (∑' k : Fin n → ℤ,
        ∑ j ∈ range N, ((a.latticePiece k).adjointTerm j).coefficient (x', ξ')) =
        ∑ j ∈ range N, (a.adjointTerm j).coefficient (x', ξ') := by
      rw [tsum_eq_sum (s := localLatticeFinset x') fun k hk ↦ hpoly_zero k hk, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Symbol.coefficient_adjointTerm, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← map_sum]
      congr 1
      have hts := Symbol.tsum_mixedDeriv_latticePiece a (List.ofFn w) (List.ofFn w) x' ξ'
      rw [tsum_eq_sum (s := localLatticeFinset x') fun k hk ↦
        Symbol.mixedDeriv_latticePiece_eq_zero a hk (List.ofFn w) (List.ofFn w) ξ'] at hts
      exact hts
    have hpoint (k : Fin n → ℤ) :
        ((a.latticePiece k).adjointRemainder (a.hasCompactSpatialSupport_latticePiece k)
            N).coefficient (x', ξ') =
          ((a.latticePiece k).adjoint (a.hasCompactSpatialSupport_latticePiece k)).coefficient
              (x', ξ') -
            ∑ j ∈ range N, ((a.latticePiece k).adjointTerm j).coefficient (x', ξ') := by
      have h := congrFun (Symbol.coefficient_adjointRemainder
        (a.hasCompactSpatialSupport_latticePiece k) N) (x', ξ')
      simpa only [Pi.sub_apply, Finset.sum_apply] using h
    simp_rw [hpoint]
    rw [hsum_adj.tsum_sub hsum_poly, htsum_poly]
  rw [hcoeff]
  exact Symbol.mixedDeriv_symbolTsum _ hs α β x ξ

end QuantitativeLocalizedRemainder

/-! ### Quantitative uniform adjoint seminorm bounds -/

section UniformAdjointBounds

/-- **Quantitative uniform seminorm bound for the global formal adjoint remainder**:
for every order `m`, remainder order `N`, and multi-indices `α, β`, there exist constants
`C ≥ 0` and derivative orders `K₁, K₂` depending only on `n, m, N, α, β` such that any uniform
symbol `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))` with seminorms up to `(K₁, K₂)` bounded by `Ma ≥ 0`
has `uniformSeminorm α β (Symbol.uniformAdjointRemainder a ha N) ≤ C * Ma`. -/
theorem exists_uniformSeminorm_uniformAdjointRemainder_le
    {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (m : ℝ) (N : ℕ) (α β : List (Fin n)) :
    ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n V W m} (ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        uniformSeminorm α β (Symbol.uniformAdjointRemainder a ha N) ≤ C * Ma := by
  obtain ⟨C₀, K₁, K₂, hC₀, hC⟩ :=
    exists_decay_mixedDeriv_adjointRemainder_latticePiece_quant (V := V) (W := W) m N α β
  refine ⟨C₀ * latticeSumConst n, K₁, K₂, mul_nonneg hC₀ (latticeSumConst_nonneg n),
    fun {a} ha {Ma} hMa0 hMa ↦ ?_⟩
  refine uniformSeminorm_le_bound α β _
    (mul_nonneg (mul_nonneg hC₀ (latticeSumConst_nonneg n)) hMa0) fun x ξ ↦ ?_
  have hnorm (k : Fin n → ℤ) :
      ‖mixedDeriv α β ((a.latticePiece k).adjointRemainder
          (a.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ ≤
        (C₀ * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) *
          ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
    have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
    rw [le_mul_inv_iff₀ hpos, mul_comm]
    exact hC ha hMa0 hMa k x ξ
  have hsum_norm : Summable fun k : Fin n → ℤ ↦
      ‖mixedDeriv α β ((a.latticePiece k).adjointRemainder
        (a.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
      ((summable_inv_one_add_norm_pow x).mul_left _)
  rw [mixedDeriv_uniformAdjointRemainder_eq_tsum a ha N α β x ξ]
  calc ‖∑' k : Fin n → ℤ, mixedDeriv α β ((a.latticePiece k).adjointRemainder
          (a.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖
      ≤ ∑' k : Fin n → ℤ, ‖mixedDeriv α β ((a.latticePiece k).adjointRemainder
          (a.hasCompactSpatialSupport_latticePiece k) N).coefficient x ξ‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : Fin n → ℤ, (C₀ * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) *
          ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ :=
        hsum_norm.tsum_le_tsum hnorm ((summable_inv_one_add_norm_pow x).mul_left _)
    _ = (C₀ * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) *
          ∑' k : Fin n → ℤ, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := tsum_mul_left
    _ ≤ (C₀ * Ma) * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) * latticeSumConst n := by
        gcongr
        exact tsum_inv_one_add_norm_pow_le x
    _ = C₀ * latticeSumConst n * Ma * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by ring

/-- **Quantitative uniform seminorm bound for the global formal adjoint symbol `a*`**. -/
theorem exists_uniformSeminorm_uniformAdjoint_le
    {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (m : ℝ) (α β : List (Fin n)) :
    ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n V W m} (ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        uniformSeminorm α β (Symbol.uniformAdjoint a ha) ≤ C * Ma := by
  obtain ⟨C, K₁, K₂, hC0, hC⟩ :=
    exists_uniformSeminorm_uniformAdjointRemainder_le (V := V) (W := W) m 0 α β
  refine ⟨C, K₁, K₂, hC0, fun {a} ha {Ma} hMa0 hMa ↦ ?_⟩
  have heq : Symbol.uniformAdjoint a ha =
      Symbol.inclusion (by simp) (Symbol.uniformAdjointRemainder a ha 0) := by
    ext1; funext p
    simp [Symbol.coefficient_uniformAdjointRemainder]
  rw [heq]
  exact (uniformSeminorm_inclusion_le _ α β
    (Symbol.isUniform_uniformAdjointRemainder a ha 0)).trans (hC ha hMa0 hMa)

end UniformAdjointBounds

/-! ### Quantitative `S⁰` Calderón–Vaillancourt operator-norm bound on `H⁰` -/

section CalderonVaillancourtZero

private lemma toLp_toBesselPotentialSpaceCLM_of_eq_zero {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {s : ℝ} (hs : s = 0)
    (ψ : 𝓢(CoordinateSpace n, V)) :
    (SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ).toLp = ψ.toLp 2 volume := by
  subst hs
  exact SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero ψ

/-- **Quantitative `S⁰` Calderón–Vaillancourt operator-norm bound on `H⁰(ℝⁿ, V)`**:
there exist a constant `C ≥ 0` and derivative order `K` depending only on the dimension `n` and
the finite-dimensional complex Hilbert space `V` such that every uniform order-`0` symbol
`a ∈ S⁰_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` with seminorms up to `(K, K)` bounded by `Ma ≥ 0` satisfies
`‖sobolevMap 0 a ha‖ ≤ C * Ma`. -/
theorem exists_norm_sobolevMap_zero_le (n : ℕ)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n V V 0} (ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ K → δ.length ≤ K →
          uniformSeminorm γ δ a ≤ Ma) →
        ‖sobolevMap 0 a ha‖ ≤ C * Ma := by
  obtain ⟨K₀, hK₀, hCV⟩ := TauCeti.exists_quantize_S00_Lp_bound (n := n) (V := V) (W := V)
  let Mscale : ℝ := ((n : ℝ) + 1) ^ (4 * n)
  have hMscale : 0 ≤ Mscale := by positivity
  refine ⟨K₀ * Mscale, 4 * n, mul_nonneg hK₀ hMscale, fun {a} ha {Ma} hMa0 hMa ↦ ?_⟩
  let Ca : ℝ := Mscale * Ma
  have hCa0 : 0 ≤ Ca := mul_nonneg hMscale hMa0
  have hpow_le : ∀ p ≤ 4 * n, (n : ℝ) ^ p ≤ Mscale := fun p hp ↦
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) p).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) hp)
  have hderiv : ∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ Ca ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ Ca := by
    intro p hp x ξ
    refine ⟨?_, ?_⟩
    · have hcd : ContDiff ℝ p (fun y ↦ a.coefficient (y, ξ)) :=
        (a.contDiff_coefficient.comp (contDiff_id.prodMk contDiff_const)).of_le
          (by exact_mod_cast le_top)
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv hcd x).trans ?_
      calc ∑ w : Fin p → Fin n,
            ‖coordinateDeriv (List.ofFn w) (fun y ↦ a.coefficient (y, ξ)) x‖
          ≤ ∑ _w : Fin p → Fin n, Ma := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            have hle := le_uniformSeminorm (List.ofFn w) [] ha x ξ
            simp only [mixedDeriv_def, coordinateDeriv_nil, List.length_nil, Nat.cast_zero,
              sub_zero, zero_div, Real.rpow_zero, mul_one] at hle
            exact hle.trans (hMa _ [] (by simpa [List.length_ofFn] using hp) (by simp))
        _ = (n : ℝ) ^ p * Ma := by simp
        _ ≤ Mscale * Ma := mul_le_mul_of_nonneg_right (hpow_le p hp) hMa0
    · have hcd : ContDiff ℝ p (fun η ↦ a.coefficient (x, η)) :=
        (a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)).of_le
          (by exact_mod_cast le_top)
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv hcd ξ).trans ?_
      calc ∑ w : Fin p → Fin n,
            ‖coordinateDeriv (List.ofFn w) (fun η ↦ a.coefficient (x, η)) ξ‖
          ≤ ∑ _w : Fin p → Fin n, Ma := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            have hle := le_uniformSeminorm [] (List.ofFn w) ha x ξ
            simp only [mixedDeriv_def, coordinateDeriv_nil, List.length_ofFn] at hle
            have hwt : (1 + ‖ξ‖ ^ 2) ^ ((0 - (p : ℝ)) / 2) ≤ 1 := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖])
                (by linarith [Nat.cast_nonneg (α := ℝ) p] : (0 - (p : ℝ)) / 2 ≤ 0)
            have hsm : uniformSeminorm [] (List.ofFn w) a ≤ Ma :=
              hMa [] _ (by simp) (by simpa [List.length_ofFn] using hp)
            exact hle.trans ((mul_le_of_le_one_right
              (uniformSeminorm_nonneg [] (List.ofFn w) ha) hwt).trans hsm)
        _ = (n : ℝ) ^ p * Ma := by simp
        _ ≤ Mscale * Ma := mul_le_mul_of_nonneg_right (hpow_le p hp) hMa0
  obtain ⟨T, hT_norm, hT_eq⟩ := hCV a.contDiff_coefficient hCa0 hderiv
  let e₀ := BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V 0 2
  let e₀' := BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V ((0 : ℝ) - 0) 2
  let L : H^{0}(CoordinateSpace n, V) →L[ℂ] H^{(0 : ℝ) - 0}(CoordinateSpace n, V) :=
    e₀'.symm.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      e₀.toLinearIsometry.toContinuousLinearMap
  have hL_ext : IsSobolevExtension 0 ((0 : ℝ) - 0) a L := by
    rw [isSobolevExtension_iff_quantizeUniformCLM (ha := ha)]
    intro u
    have hTu : T (u.toLp 2 volume) = (a.quantizeUniformCLM ha u).toLp 2 volume := by
      apply Lp.ext
      filter_upwards
        [hT_eq u, (a.quantizeUniformCLM ha u).coeFn_toLp (p := 2) (by norm_num) volume]
        with x hx₁ hx₂
      rw [hx₁, hx₂, a.quantizeUniformCLM_apply ha u x]
    have hLu : L (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
        SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℝ) - 0) 2 (a.quantizeUniformCLM ha u) := by
      apply e₀'.injective
      simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply, e₀, e₀',
        BesselPotentialSpace.toLpₗᵢ_apply, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, hTu]
      rw [toLp_toBesselPotentialSpaceCLM_of_eq_zero (sub_self (0 : ℝ))]
    rw [hLu, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  have hL_eq : L = sobolevMap 0 a ha := eq_sobolevMap_of_isSobolevExtension ha hL_ext
  rw [← hL_eq]
  refine ContinuousLinearMap.opNorm_le_bound L (mul_nonneg (mul_nonneg hK₀ hMscale) hMa0) fun u ↦ ?_
  calc ‖L u‖ = ‖T (e₀ u)‖ := by
        simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    _ ≤ ‖T‖ * ‖e₀ u‖ := T.le_opNorm _
    _ = ‖T‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (K₀ * Ca) * ‖u‖ := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg u)
    _ = K₀ * Mscale * Ma * ‖u‖ := by dsimp [Ca]; ring

end CalderonVaillancourtZero

/-! ### `L²` skew-adjointness energy estimate for real-valued scalar `S¹` symbols -/

section RealSymbolEnergy

private lemma adjoint_eq_self_of_im_apply_one_eq_zero {T : ℂ →L[ℂ] ℂ} (hT : (T 1).im = 0) :
    ContinuousLinearMap.adjoint T = T := by
  ext
  refine ext_inner_right ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hTw : T w = w * T 1 := by
    simpa [smul_eq_mul] using T.map_smul w (1 : ℂ)
  have hconj : starRingEnd ℂ (T 1) = T 1 := Complex.conj_eq_iff_im.2 hT
  simp only [RCLike.inner_apply, hTw, map_one, mul_one, hconj]

/-- **Skew-adjointness `L²` energy estimate for real-valued scalar `S¹` symbols**:
there exist constants `C ≥ 0` and derivative orders `K₁, K₂` depending only on `n` such that for
every uniform scalar symbol `a ∈ S¹_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))` with real principal value
`((a.coefficient (x, ξ)) 1).im = 0` and seminorms up to `(K₁, K₂)` bounded by `Ma ≥ 0`,
`|Re ⟪i Op(a) u, u⟫_{L²}| ≤ C * Ma * ‖u‖_{L²}²` for all `u ∈ H¹(ℝⁿ, ℂ)`. -/
theorem exists_abs_re_inner_I_smul_sobolevMap_le (n : ℕ) :
    ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n ℂ ℂ 1} (ha : a.IsUniform)
        (hreal : ∀ x ξ : CoordinateSpace n, ((a.coefficient (x, ξ)) 1).im = 0)
        {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        ∀ u : H^{1}(CoordinateSpace n, ℂ),
          |(⟪(Complex.I • sobolevMap 1 a ha u).toLp,
              (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) u).toLp⟫_ℂ).re| ≤
            C * Ma * ‖(BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) u).toLp‖ ^ 2 := by
  obtain ⟨C₀, K, hC₀, hOp⟩ := exists_norm_sobolevMap_zero_le n ℂ
  choose D K₁' K₂' hD0 hD using fun (γ δ : List (Fin n)) ↦
    exists_uniformSeminorm_uniformAdjointRemainder_le (n := n) (V := ℂ) (W := ℂ) 1 1 γ δ
  let Dsum : ℝ :=
    ∑ p ∈ Finset.range (K + 1), ∑ q ∈ Finset.range (K + 1),
      ∑ γ : Fin p → Fin n, ∑ δ : Fin q → Fin n, D (List.ofFn γ) (List.ofFn δ)
  have hDsum0 : 0 ≤ Dsum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hD0 _ _
  let K₁ : ℕ := Finset.univ.sup fun x : Σ p : Fin (K + 1), Fin p.val → Fin n ↦
    Finset.univ.sup fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
      K₁' (List.ofFn x.2) (List.ofFn y.2)
  let K₂ : ℕ := Finset.univ.sup fun x : Σ p : Fin (K + 1), Fin p.val → Fin n ↦
    Finset.univ.sup fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
      K₂' (List.ofFn x.2) (List.ofFn y.2)
  let C : ℝ := C₀ * Dsum / 2
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, K₁, K₂, hC0, fun {a} ha hreal {Ma} hMa0 hMa u ↦ ?_⟩
  let r : Symbol n ℂ ℂ 0 := Symbol.inclusion (by norm_num : (1 : ℝ) - (1 : ℕ) ≤ 0)
    (Symbol.uniformAdjointRemainder a ha 1)
  have hr : r.IsUniform := (Symbol.isUniform_uniformAdjointRemainder a ha 1).inclusion _
  have hr_bound : ∀ γ δ : List (Fin n), γ.length ≤ K → δ.length ≤ K →
      uniformSeminorm γ δ r ≤ Dsum * Ma := by
    intro γ δ hγ hδ
    have hγ_eq : γ = List.ofFn (fun i : Fin γ.length ↦ γ.get i) := (List.ofFn_get γ).symm
    have hδ_eq : δ = List.ofFn (fun i : Fin δ.length ↦ δ.get i) := (List.ofFn_get δ).symm
    let xIdx : Σ p : Fin (K + 1), Fin p.val → Fin n :=
      ⟨⟨γ.length, Nat.lt_succ_of_le hγ⟩, fun i ↦ γ.get i⟩
    let yIdx : Σ q : Fin (K + 1), Fin q.val → Fin n :=
      ⟨⟨δ.length, Nat.lt_succ_of_le hδ⟩, fun i ↦ δ.get i⟩
    have hK1_le : K₁' γ δ ≤ K₁ := by
      rw [hγ_eq, hδ_eq]
      exact (Finset.le_sup (f := fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
          K₁' (List.ofFn xIdx.2) (List.ofFn y.2)) (Finset.mem_univ yIdx)).trans
        (Finset.le_sup (f := fun x : Σ p : Fin (K + 1), Fin p.val → Fin n ↦
          Finset.univ.sup fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
            K₁' (List.ofFn x.2) (List.ofFn y.2)) (Finset.mem_univ xIdx))
    have hK2_le : K₂' γ δ ≤ K₂ := by
      rw [hγ_eq, hδ_eq]
      exact (Finset.le_sup (f := fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
          K₂' (List.ofFn xIdx.2) (List.ofFn y.2)) (Finset.mem_univ yIdx)).trans
        (Finset.le_sup (f := fun x : Σ p : Fin (K + 1), Fin p.val → Fin n ↦
          Finset.univ.sup fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
            K₂' (List.ofFn x.2) (List.ofFn y.2)) (Finset.mem_univ xIdx))
    have hD_le : D γ δ ≤ Dsum := by
      rw [hγ_eq, hδ_eq]
      have h1 : D (List.ofFn (fun i : Fin γ.length ↦ γ.get i))
          (List.ofFn (fun i : Fin δ.length ↦ δ.get i)) ≤
          ∑ δ' : Fin δ.length → Fin n,
            D (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ') :=
        Finset.single_le_sum
          (f := fun δ' : Fin δ.length → Fin n ↦
            D (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ'))
          (fun _ _ ↦ hD0 _ _) (Finset.mem_univ _)
      have h2 : (∑ δ' : Fin δ.length → Fin n,
          D (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ')) ≤
          ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin δ.length → Fin n,
            D (List.ofFn γ') (List.ofFn δ') :=
        Finset.single_le_sum
          (f := fun γ' : Fin γ.length → Fin n ↦
            ∑ δ' : Fin δ.length → Fin n, D (List.ofFn γ') (List.ofFn δ'))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hD0 _ _) (Finset.mem_univ _)
      have h3 : (∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin δ.length → Fin n,
          D (List.ofFn γ') (List.ofFn δ')) ≤
          ∑ q ∈ Finset.range (K + 1),
            ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
              D (List.ofFn γ') (List.ofFn δ') :=
        Finset.single_le_sum
          (f := fun q ↦ ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
            D (List.ofFn γ') (List.ofFn δ'))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hD0 _ _)
          (Finset.mem_range_succ_iff.2 hδ)
      have h4 : (∑ q ∈ Finset.range (K + 1),
          ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
            D (List.ofFn γ') (List.ofFn δ')) ≤ Dsum :=
        Finset.single_le_sum
          (f := fun p ↦ ∑ q ∈ Finset.range (K + 1),
            ∑ γ' : Fin p → Fin n, ∑ δ' : Fin q → Fin n,
              D (List.ofFn γ') (List.ofFn δ'))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hD0 _ _)
          (Finset.mem_range_succ_iff.2 hγ)
      exact ((h1.trans h2).trans h3).trans h4
    refine (uniformSeminorm_inclusion_le _ γ δ
      (Symbol.isUniform_uniformAdjointRemainder a ha 1)).trans ?_
    exact (hD γ δ ha hMa0 fun γ' δ' hγ' hδ' ↦
      hMa γ' δ' (hγ'.trans hK1_le) (hδ'.trans hK2_le)).trans
        (mul_le_mul_of_nonneg_right hD_le hMa0)
  have hOp_r : ‖sobolevMap 0 r hr‖ ≤ C₀ * (Dsum * Ma) :=
    hOp hr (mul_nonneg hDsum0 hMa0) hr_bound
  have hr_coeff : ∀ p : CoordinateSpace n × CoordinateSpace n,
      r.coefficient p = (Symbol.uniformAdjoint a ha).coefficient p - a.coefficient p := by
    intro ⟨x, ξ⟩
    dsimp only [r]
    rw [Symbol.coefficient_inclusion, ← Symbol.coefficient_uniformAdjoint_sub_adjoint a ha (x, ξ),
      adjoint_eq_self_of_im_apply_one_eq_zero (hreal x ξ)]
  have hcont_lhs : Continuous fun v : H^{1}(CoordinateSpace n, ℂ) ↦
      |(⟪(Complex.I • sobolevMap 1 a ha v).toLp,
          (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v).toLp⟫_ℂ).re| := by
    have h1 : Continuous fun v : H^{1}(CoordinateSpace n, ℂ) ↦
        (Complex.I • sobolevMap 1 a ha v).toLp := by
      have heq : (fun v : H^{1}(CoordinateSpace n, ℂ) ↦
          (Complex.I • sobolevMap 1 a ha v).toLp) =
          (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ ((1 : ℝ) - 1) 2) ∘
            (fun v ↦ Complex.I • sobolevMap 1 a ha v) :=
        funext fun v ↦ (BesselPotentialSpace.toLpₗᵢ_apply _).symm
      rw [heq]
      exact (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ ((1 : ℝ) - 1) 2).continuous.comp
        (Continuous.const_smul (sobolevMap 1 a ha).continuous Complex.I)
    have h2 : Continuous fun v : H^{1}(CoordinateSpace n, ℂ) ↦
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v).toLp := by
      have heq : (fun v : H^{1}(CoordinateSpace n, ℂ) ↦
          (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v).toLp) =
          (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2) ∘
            (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1)) :=
        funext fun v ↦ (BesselPotentialSpace.toLpₗᵢ_apply _).symm
      rw [heq]
      exact (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).continuous.comp
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1)).continuous
    exact (Complex.continuous_re.comp (h1.inner h2)).abs
  have hcont_rhs : Continuous fun v : H^{1}(CoordinateSpace n, ℂ) ↦
      C * Ma * ‖(BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v).toLp‖ ^ 2 := by
    have h2 : Continuous fun v : H^{1}(CoordinateSpace n, ℂ) ↦
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v).toLp := by
      have heq : (fun v : H^{1}(CoordinateSpace n, ℂ) ↦
          (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1) v).toLp) =
          (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2) ∘
            (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1)) :=
        funext fun v ↦ (BesselPotentialSpace.toLpₗᵢ_apply _).symm
      rw [heq]
      exact (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).continuous.comp
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1)).continuous
    exact continuous_const.mul (h2.norm.pow 2)
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM 1 (p := 2) ENNReal.ofNat_ne_top) u
    (isClosed_le hcont_lhs hcont_rhs) fun φ ↦ ?_
  have ha_star := Symbol.isUniform_uniformAdjoint a ha
  let w₁ : 𝓢(CoordinateSpace n, ℂ) := a.quantizeUniformCLM ha φ
  let w₂ : 𝓢(CoordinateSpace n, ℂ) := (Symbol.uniformAdjoint a ha).quantizeUniformCLM ha_star φ
  let wr : 𝓢(CoordinateSpace n, ℂ) := r.quantizeUniformCLM hr φ
  have hwr_eq : wr = w₂ - w₁ := by
    ext x
    simp only [wr, w₁, w₂, sub_apply, Symbol.quantizeUniformCLM_apply]
    have hsub : r.coefficient = (Symbol.uniformAdjoint a ha).coefficient - a.coefficient :=
      funext hr_coeff
    rw [hsub]
    obtain ⟨C₂, -, hC₂⟩ := (Symbol.uniformAdjoint a ha).exists_bound_coefficient_slice x
    obtain ⟨C₁, -, hC₁⟩ := a.exists_bound_coefficient_slice x
    have hneg : quantizeSchwartzValue (-a.coefficient) φ x =
        -quantizeSchwartzValue a.coefficient φ x := by
      simp
    have hadd := quantizeSchwartzValue_add_left
      (a := (Symbol.uniformAdjoint a ha).coefficient) (b := -a.coefficient)
      ((Symbol.uniformAdjoint a ha).continuous_coefficient_slice x).aestronglyMeasurable hC₂
      (by simpa only [Pi.neg_def] using (a.continuous_coefficient_slice x).neg.aestronglyMeasurable)
      (fun ξ ↦ by rw [Pi.neg_apply, norm_neg]; exact hC₁ ξ) φ
    rw [sub_eq_add_neg]
    simpa only [hneg, sub_eq_add_neg] using hadd
  have htoLp1 : (Complex.I • sobolevMap 1 a ha
      (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)).toLp = Complex.I • w₁.toLp 2 volume := by
    rw [sobolevMap_toBesselPotentialSpaceCLM, ← BesselPotentialSpace.toLpₗᵢ_apply, map_smul,
      BesselPotentialSpace.toLpₗᵢ_apply, toLp_toBesselPotentialSpaceCLM_of_eq_zero (sub_self 1)]
  have htoLp2 : (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1)
      (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)).toLp = φ.toLp 2 volume := by
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  rw [htoLp1, htoLp2]
  have hinner_adj : ⟪w₁.toLp 2 volume, φ.toLp 2 volume⟫_ℂ =
      ⟪φ.toLp 2 volume, w₂.toLp 2 volume⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    have hL : (∫ x, ⟪(w₁.toLp 2 volume : CoordinateSpace n → ℂ) x,
          (φ.toLp 2 volume : CoordinateSpace n → ℂ) x⟫_ℂ) =
        ∫ x, ⟪quantizeSchwartzValue a.coefficient φ x, φ x⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards
        [w₁.coeFn_toLp (p := 2) (by norm_num) volume, φ.coeFn_toLp (p := 2) (by norm_num) volume]
        with x hx₁ hx₂
      rw [hx₁, hx₂, Symbol.quantizeUniformCLM_apply]
    have hR : (∫ x, ⟪(φ.toLp 2 volume : CoordinateSpace n → ℂ) x,
          (w₂.toLp 2 volume : CoordinateSpace n → ℂ) x⟫_ℂ) =
        ∫ x, ⟪φ x, quantizeSchwartzValue (Symbol.uniformAdjoint a ha).coefficient φ x⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards
        [φ.coeFn_toLp (p := 2) (by norm_num) volume, w₂.coeFn_toLp (p := 2) (by norm_num) volume]
        with x hx₁ hx₂
      rw [hx₁, hx₂, Symbol.quantizeUniformCLM_apply]
    rw [hL, hR]
    exact Symbol.integral_inner_quantizeSchwartzValue_uniformAdjoint a ha φ φ
  have hre_eq : ((2 * (⟪Complex.I • w₁.toLp 2 volume, φ.toLp 2 volume⟫_ℂ).re : ℝ) : ℂ) =
      (-Complex.I) * ⟪φ.toLp 2 volume, wr.toLp 2 volume⟫_ℂ := by
    have hsum : ((2 * (⟪Complex.I • w₁.toLp 2 volume, φ.toLp 2 volume⟫_ℂ).re : ℝ) : ℂ) =
        ⟪Complex.I • w₁.toLp 2 volume, φ.toLp 2 volume⟫_ℂ +
          starRingEnd ℂ ⟪Complex.I • w₁.toLp 2 volume, φ.toLp 2 volume⟫_ℂ := by
      rw [Complex.add_conj]
    rw [hsum, inner_conj_symm, inner_smul_left, inner_smul_right, Complex.conj_I, hinner_adj]
    have htoLp_sub : wr.toLp 2 volume = w₂.toLp 2 volume - w₁.toLp 2 volume := by
      rw [hwr_eq, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        map_sub, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply]
    rw [htoLp_sub, inner_sub_right]
    ring
  have h2abs : 2 * |(⟪Complex.I • w₁.toLp 2 volume, φ.toLp 2 volume⟫_ℂ).re| ≤
      ‖φ.toLp 2 volume‖ * ‖wr.toLp 2 volume‖ := by
    have hnorm_eq := congrArg norm hre_eq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      norm_mul, norm_neg, Complex.norm_I, one_mul] at hnorm_eq
    rw [hnorm_eq]
    exact norm_inner_le_norm _ _
  have hwr_norm : ‖wr.toLp 2 volume‖ ≤ ‖sobolevMap 0 r hr‖ * ‖φ.toLp 2 volume‖ := by
    have h1 : (sobolevMap 0 r hr (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ)).toLp =
        wr.toLp 2 volume := by
      rw [sobolevMap_toBesselPotentialSpaceCLM,
        toLp_toBesselPotentialSpaceCLM_of_eq_zero (sub_self (0 : ℝ))]
    have h2 : ‖wr.toLp 2 volume‖ =
        ‖sobolevMap 0 r hr (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ)‖ := by
      rw [← h1, ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.norm_map]
    have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ‖ = ‖φ.toLp 2 volume‖ := by
      rw [← SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
        ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.norm_map]
    rw [h2, ← h3]
    exact (sobolevMap 0 r hr).le_opNorm _
  have h2bound : 2 * |(⟪Complex.I • w₁.toLp 2 volume, φ.toLp 2 volume⟫_ℂ).re| ≤
      (C₀ * (Dsum * Ma)) * ‖φ.toLp 2 volume‖ ^ 2 := by
    calc 2 * |(⟪Complex.I • w₁.toLp 2 volume, φ.toLp 2 volume⟫_ℂ).re|
        ≤ ‖φ.toLp 2 volume‖ * ‖wr.toLp 2 volume‖ := h2abs
      _ ≤ ‖φ.toLp 2 volume‖ * (‖sobolevMap 0 r hr‖ * ‖φ.toLp 2 volume‖) :=
          mul_le_mul_of_nonneg_left hwr_norm (norm_nonneg _)
      _ = ‖sobolevMap 0 r hr‖ * ‖φ.toLp 2 volume‖ ^ 2 := by ring
      _ ≤ (C₀ * (Dsum * Ma)) * ‖φ.toLp 2 volume‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hOp_r (sq_nonneg _)
  dsimp only [C]
  linarith

end RealSymbolEnergy

end PaperLib.PseudodifferentialHyperbolic
