module

public import PaperLib.Analysis.NonlinearPotentialPDE.RadialEllipticRegularity

import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sobolev Exponent Transfer and Smooth Boundary Approximation for `p`-Harmonic Functions

This module provides the boundary-trace and exponent-monotonicity infrastructure needed to pass
from regularized smooth solutions on Euclidean balls to general weak `p`-harmonic functions:

1. **Exponent-lowering restriction compatibility (`W1p.ofExponentLE_restrictL_ofTestFunctionₗ`)**:
   complementing `TauCeti.W1p.ofExponentLE` / `TauCeti.W1p.ofExponentLEL` on finite-measure open
   domains `Ω`, lowering the exponent commutes with restricting a test function from `U ≥ Ω`.
2. **Reverse-exponent zero-boundary transfer on balls
   (`W1p.mem_w1p0Submodule_ball_of_mem_w1p0Submodule_two`)**: an element of `W^{1,p}(B)`
   (`1 ≤ p < ∞`) whose value agrees a.e. with an element of `W_0^{1,2}(B)` lies in `W_0^{1,p}(B)`.
3. **Smooth boundary approximation (`exists_seq_smooth_pHarmonic_tendsto`)**: a weak `p`-harmonic
   function on `Ω ⊇ closedBall x₀ r` (`1 < p < ∞`) is approximated strongly in `L^p(ball x₀ r)`
   gradient norm by weak `p`-harmonic functions with smooth (`𝓓(⊤, ℝ)`) boundary traces.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section MonoExponent

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E}
  [IsFiniteMeasure (m.restrict (Ω : Set E))]

/-- Lowering the exponent commutes with restricting a test function from a larger open set `U`
to a finite-measure open subset `Ω ≤ U`. -/
@[simp]
theorem W1p.ofExponentLE_restrictL_ofTestFunctionₗ {U : Opens E} (hΩ : Ω ≤ U)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (φ : 𝓓(U, ℝ)) :
    W1p.ofExponentLE hpq (W1p.restrictL hΩ (W1p.ofTestFunctionₗ m U q φ)) =
      W1p.restrictL hΩ (W1p.ofTestFunctionₗ m U p φ) := by
  apply W1p.ext_value
  apply Lp.ext
  rw [W1p.coeFn_value_ofExponentLE]
  filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (U := Ω) (p := q) hΩ φ,
    W1p.value_restrictL_ofTestFunctionₗ_ae (U := Ω) (p := p) hΩ φ] with x h1 h2
  rw [h1, h2]

end MonoExponent

section BallZeroBoundary

private lemma hasFDerivAt_radialDilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (s : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ x₀ + s • (y - x₀)) (s • ContinuousLinearMap.id ℝ E) x :=
  (((hasFDerivAt_id x).sub_const x₀).const_smul s).const_add x₀

private lemma fderiv_radialDilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (s : ℝ) (x : E) :
    fderiv ℝ (fun y : E ↦ x₀ + s • (y - x₀)) x = s • ContinuousLinearMap.id ℝ E :=
  (hasFDerivAt_radialDilate x₀ s x).fderiv

private lemma det_fderiv_radialDilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (s : ℝ) (x : E) :
    (fderiv ℝ (fun y : E ↦ x₀ + s • (y - x₀)) x).det = s ^ Module.finrank ℝ E := by
  rw [fderiv_radialDilate]
  change LinearMap.det (s • LinearMap.id) = s ^ Module.finrank ℝ E
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]

private lemma quasiMeasurePreserving_radialDilate {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure] (x₀ : E) {s : ℝ} (hs : s ≠ 0) :
    QuasiMeasurePreserving (fun y : E ↦ x₀ + s • (y - x₀)) m m := by
  have h1 : (fun y : E ↦ x₀ + s • (y - x₀)) =
      (fun y ↦ y + (x₀ - s • x₀)) ∘ (fun y ↦ s • y) := funext fun y ↦ by
    simp only [Function.comp_apply, smul_sub]; abel
  rw [h1]
  have hsmul : QuasiMeasurePreserving (fun y : E ↦ s • y) m m := by
    refine ⟨(measurable_const_smul s).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul m hs]
    exact Measure.smul_absolutelyContinuous
  exact (measurePreserving_add_right m _).quasiMeasurePreserving.comp hsmul

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- Radial dilation `u ↦ u (x₀ + s • (· - x₀))` as a continuous linear operator on `W^{1,p}(E)`. -/
private def radialDilateL {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x₀ : E) {s : ℝ} (hs : 0 < s) :
    W1p m (⊤ : Opens E) p →L[ℝ] W1p m (⊤ : Opens E) p :=
  W1p.compL (fun y : E ↦ x₀ + s • (y - x₀)) hp_top
    (fun x _ ↦ (hasFDerivAt_radialDilate x₀ s x).differentiableAt.differentiableWithinAt)
    (fun x _ y _ hxy ↦ by
      have h1 : s • (x - x₀) = s • (y - x₀) := add_left_cancel hxy
      have h2 : x - x₀ = y - x₀ := smul_right_injective _ hs.ne' h1
      exact sub_left_inj.mp h2)
    (fun _ _ ↦ trivial)
    (L := s)
    (fun x _ ↦ by
      rw [fderiv_radialDilate, norm_smul, Real.norm_of_nonneg hs.le]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hs.le).trans_eq (mul_one s))
    (c := s ^ Module.finrank ℝ E) (pow_pos hs (Module.finrank ℝ E))
    (fun x _ ↦ by rw [det_fderiv_radialDilate, abs_of_pos (pow_pos hs _)])

private lemma value_radialDilateL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x₀ : E) {s : ℝ} (hs : 0 < s) (u : W1p m (⊤ : Opens E) p) :
    (W1p.value (radialDilateL (m := m) (p := p) hp_top x₀ hs u) : E → ℝ)
      =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ W1p.value u (x₀ + s • (x - x₀)) :=
  W1p.value_compL_ae (mu := m) (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
    (fun y : E ↦ x₀ + s • (y - x₀)) hp_top _ _ _ _ _ _ u

private lemma gradient_radialDilateL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x₀ : E) {s : ℝ} (hs : 0 < s) (u : W1p m (⊤ : Opens E) p) :
    (W1p.gradient (radialDilateL (m := m) (p := p) hp_top x₀ hs u) : E → E)
      =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ s • W1p.gradient u (x₀ + s • (x - x₀)) := by
  have h : (W1p.gradient (radialDilateL (m := m) (p := p) hp_top x₀ hs u) : E → E)
      =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ (fderiv ℝ (fun y : E ↦ x₀ + s • (y - x₀)) x).adjoint
        (W1p.gradient u (x₀ + s • (x - x₀))) :=
    W1p.gradient_compL_ae (mu := m) (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
      (fun y : E ↦ x₀ + s • (y - x₀)) hp_top _ _ _ _ _ _ u
  filter_upwards [h] with x hx
  rw [hx, fderiv_radialDilate, map_smul, ContinuousLinearMap.adjoint_id]
  rfl

private lemma norm_radialDilateL_le_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x₀ : E) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    ‖radialDilateL (m := m) (p := p) hp_top x₀ (zero_lt_one.trans_le hs1)‖ ≤ 2 := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hop := W1p.opNorm_compL_le (mu := m) (U := (⊤ : Opens E)) (V := (⊤ : Opens E))
    (p := p) (fun y : E ↦ x₀ + s • (y - x₀)) hp_top
    (fun x _ ↦ (hasFDerivAt_radialDilate x₀ s x).differentiableAt.differentiableWithinAt)
    (fun x _ y _ hxy ↦ by
      have h1 : s • (x - x₀) = s • (y - x₀) := add_left_cancel hxy
      have h2 : x - x₀ = y - x₀ := smul_right_injective _ hs0.ne' h1
      exact sub_left_inj.mp h2)
    (fun _ _ ↦ trivial) (L := s)
    (fun x _ ↦ by
      rw [fderiv_radialDilate, norm_smul, Real.norm_of_nonneg hs0.le]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hs0.le).trans_eq (mul_one s))
    (c := s ^ Module.finrank ℝ E) (pow_pos hs0 (Module.finrank ℝ E))
    (fun x _ ↦ by rw [det_fderiv_radialDilate, abs_of_pos (pow_pos hs0 _)])
  have h1 : max 1 s = s := max_eq_right hs1
  have h2 : (s ^ Module.finrank ℝ E)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs1)
  have h3 : (s ^ Module.finrank ℝ E)⁻¹ ^ (1 / p).toReal ≤ 1 :=
    Real.rpow_le_one (by positivity) h2 ENNReal.toReal_nonneg
  calc ‖radialDilateL (m := m) (p := p) hp_top x₀ hs0‖
      ≤ max 1 s * (s ^ Module.finrank ℝ E)⁻¹ ^ (1 / p).toReal := hop
    _ = s * (s ^ Module.finrank ℝ E)⁻¹ ^ (1 / p).toReal := by rw [h1]
    _ ≤ 2 * 1 := mul_le_mul hs2 h3 (by positivity) (by norm_num)
    _ = 2 := mul_one 2

private lemma tendsto_Lp_of_dominated {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {x₀ : E} {R M : ℝ}
    (fSeq : ℕ → Lp F p (m.restrict ((⊤ : Opens E) : Set E)))
    (fLim : Lp F p (m.restrict ((⊤ : Opens E) : Set E)))
    (gSeq : ℕ → E → F) (gLim : E → F)
    (hfa : ∀ k, (fSeq k : E → F) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)] gSeq k)
    (hfl : (fLim : E → F) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)] gLim)
    (hbd : ∀ k, ∀ x, ‖gSeq k x - gLim x‖ ≤ (ball x₀ R).indicator (fun _ ↦ 3 * M) x)
    (hpt : ∀ x, Tendsto (fun k ↦ gSeq k x) atTop (𝓝 (gLim x))) :
    Tendsto fSeq atTop (𝓝 fLim) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hball_int : Integrable ((ball x₀ R).indicator fun _ ↦ (3 * M) ^ p.toReal)
      (m.restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      isOpen_ball.measurableSet
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hint_lim : Tendsto (fun k ↦ ∫ x in ((⊤ : Opens E) : Set E),
      ‖gSeq k x - gLim x‖ ^ p.toReal ∂m) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ ‖gSeq k x - gLim x‖ ^ p.toReal) (f := fun _ ↦ (0 : ℝ))
      (fun x ↦ (ball x₀ R).indicator (fun _ ↦ (3 * M) ^ p.toReal) x)
      (fun k ↦ ((((Lp.aestronglyMeasurable (fSeq k)).congr (hfa k)).sub
        ((Lp.aestronglyMeasurable fLim).congr hfl)).norm.aemeasurable.pow_const
          p.toReal).aestronglyMeasurable)
      hball_int
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases hx : x ∈ ball x₀ R
        · rw [indicator_of_mem hx]
          have h1 := hbd k x; rw [indicator_of_mem hx] at h1
          exact Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le
        · rw [indicator_of_notMem hx]
          have h1 := hbd k x; rw [indicator_of_notMem hx] at h1
          have h0' : ‖gSeq k x - gLim x‖ = 0 := le_antisymm h1 (norm_nonneg _)
          rw [h0', Real.zero_rpow hp_pos.ne'])
      (Eventually.of_forall fun x ↦ by
        have ht := ((hpt x).sub (tendsto_const_nhds (x := gLim x))).norm.rpow_const
          (p := p.toReal) (Or.inr hp_pos.le)
        simpa only [sub_self, norm_zero, Real.zero_rpow hp_pos.ne'] using ht)
    simpa using h0
  have hpow := ((Real.continuous_rpow_const (inv_nonneg.mpr hp_pos.le)).tendsto 0).comp hint_lim
  rw [Function.comp_def, Real.zero_rpow (inv_ne_zero hp_pos.ne')] at hpow
  refine hpow.congr fun k ↦ ?_
  have hsub_ae : ((fSeq k - fLim : Lp F p _) : E → F)
      =ᵐ[m.restrict ((⊤ : Opens E) : Set E)] fun x ↦ gSeq k x - gLim x := by
    filter_upwards [Lp.coeFn_sub (fSeq k) fLim, hfa k, hfl] with x hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2]
  have hint_eq : ∫ x in ((⊤ : Opens E) : Set E), ‖gSeq k x - gLim x‖ ^ p.toReal ∂m =
      ‖fSeq k - fLim‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (fSeq k - fLim)]
    exact integral_congr_ae (hsub_ae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [hint_eq, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma tendsto_radialDilateL_ofTestFunctionₗ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x₀ : E) (φ : 𝓓((⊤ : Opens E), ℝ))
    {s : ℕ → ℝ} (hs1 : ∀ k, 1 ≤ s k) (hs2 : ∀ k, s k ≤ 2) (hslim : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun k ↦ radialDilateL (m := m) (p := p) hp_top x₀ (zero_lt_one.trans_le (hs1 k))
        (W1p.ofTestFunctionₗ m ⊤ p φ))
      atTop (𝓝 (W1p.ofTestFunctionₗ m ⊤ p φ)) := by
  rw [W1p.tendsto_iff_value_gradient]
  obtain ⟨R, hRpos, hRsub⟩ : ∃ R > 0, tsupport (φ : E → ℝ) ⊆ ball x₀ R := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball x₀
    exact ⟨max R 1, lt_max_of_lt_right zero_lt_one,
      hR.trans (ball_subset_ball (le_max_left R 1))⟩
  have hmem_ball : ∀ k x, x ∉ ball x₀ R → x₀ + s k • (x - x₀) ∉ ball x₀ R := fun k x hx hmem ↦ by
    apply hx
    rw [mem_ball, dist_eq_norm] at hmem ⊢
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_lt_one.trans_le (hs1 k)).le] at hmem
    have : ‖x - x₀‖ ≤ s k * ‖x - x₀‖ := le_mul_of_one_le_left (norm_nonneg _) (hs1 k)
    linarith
  have hcg : Continuous (fun x ↦ ∇ (φ : E → ℝ) x) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have hgrad_zero_off : ∀ x, x ∉ tsupport (φ : E → ℝ) → ∇ (φ : E → ℝ) x = 0 := fun x hx ↦ by
    have hev : (φ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  have hφ_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |(φ : E → ℝ) x| ≤ M ∧ ‖∇ (φ : E → ℝ) x‖ ≤ M := by
    obtain ⟨M₁, hM₁⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
    have hcs : HasCompactSupport (fun x ↦ ∇ (φ : E → ℝ) x) :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
        by_contra hnot; exact hx (hgrad_zero_off x hnot)
    obtain ⟨M₂, hM₂⟩ := hcs.exists_bound_of_continuous hcg
    exact ⟨max 0 (max M₁ M₂), le_max_left _ _, fun x ↦
      ⟨(by simpa [Real.norm_eq_abs] using hM₁ x : |(φ : E → ℝ) x| ≤ M₁).trans
          ((le_max_left _ _).trans (le_max_right _ _)),
        (hM₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨M, hM0, hM⟩ := hφ_bd
  have harg_lim : ∀ x, Tendsto (fun k ↦ x₀ + s k • (x - x₀)) atTop (𝓝 x) := fun x ↦ by
    have ht := (tendsto_const_nhds (x := x₀)).add (hslim.smul (tendsto_const_nhds (x := x - x₀)))
    simpa [one_smul, add_sub_cancel] using ht
  have htop_le : m.restrict ((⊤ : Opens E) : Set E) ≤ m := Measure.restrict_le_self
  constructor
  · refine tendsto_Lp_of_dominated hp_top (x₀ := x₀) (R := R) (M := M) _ _
      (fun k x ↦ (φ : E → ℝ) (x₀ + s k • (x - x₀))) (φ : E → ℝ)
      (fun k ↦ by
        have hcomp : ∀ᵐ y ∂m.restrict ((⊤ : Opens E) : Set E),
            W1p.value (W1p.ofTestFunctionₗ m ⊤ p φ) (x₀ + s k • (y - x₀)) =
              (φ : E → ℝ) (x₀ + s k • (y - x₀)) :=
          ((quasiMeasurePreserving_radialDilate m x₀
            (zero_lt_one.trans_le (hs1 k)).ne').ae
            (W1p.value_ofTestFunctionₗ_top_ae (mu := m) (p := p) φ)).filter_mono (ae_mono htop_le)
        filter_upwards [value_radialDilateL_ae (m := m) hp_top x₀
          (zero_lt_one.trans_le (hs1 k)) (W1p.ofTestFunctionₗ m ⊤ p φ), hcomp] with x h1 h2
        exact h1.trans h2)
      ((W1p.value_ofTestFunctionₗ_top_ae (mu := m) (p := p) φ).filter_mono (ae_mono htop_le))
      (fun k x ↦ by
        by_cases hx : x ∈ ball x₀ R
        · rw [indicator_of_mem hx, Real.norm_eq_abs]
          have h1 := (hM (x₀ + s k • (x - x₀))).1; have h2 := (hM x).1
          linarith [abs_sub ((φ : E → ℝ) (x₀ + s k • (x - x₀))) ((φ : E → ℝ) x)]
        · rw [indicator_of_notMem hx]
          have h1 : (φ : E → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hRsub hm))
          have h2 : (φ : E → ℝ) (x₀ + s k • (x - x₀)) = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hmem_ball k x hx (hRsub hm))
          simp [h1, h2])
      (fun x ↦ (φ.contDiff.continuous.tendsto x).comp (harg_lim x))
  · refine tendsto_Lp_of_dominated hp_top (x₀ := x₀) (R := R) (M := M) _ _
      (fun k x ↦ s k • ∇ (φ : E → ℝ) (x₀ + s k • (x - x₀)))
      (fun x ↦ ∇ (φ : E → ℝ) x)
      (fun k ↦ by
        have hcomp : ∀ᵐ y ∂m.restrict ((⊤ : Opens E) : Set E),
            W1p.gradient (W1p.ofTestFunctionₗ m ⊤ p φ) (x₀ + s k • (y - x₀)) =
              ∇ (φ : E → ℝ) (x₀ + s k • (y - x₀)) :=
          ((quasiMeasurePreserving_radialDilate m x₀
            (zero_lt_one.trans_le (hs1 k)).ne').ae
            (W1p.gradient_ofTestFunctionₗ_top_ae (mu := m) (p := p) φ)).filter_mono
              (ae_mono htop_le)
        filter_upwards [gradient_radialDilateL_ae (m := m) hp_top x₀
          (zero_lt_one.trans_le (hs1 k)) (W1p.ofTestFunctionₗ m ⊤ p φ), hcomp] with x h1 h2
        rw [h1, h2])
      ((W1p.gradient_ofTestFunctionₗ_top_ae (mu := m) (p := p) φ).filter_mono (ae_mono htop_le))
      (fun k x ↦ by
        by_cases hx : x ∈ ball x₀ R
        · rw [indicator_of_mem hx]
          have h1 : ‖s k • ∇ (φ : E → ℝ) (x₀ + s k • (x - x₀))‖ ≤ 2 * M := by
            rw [norm_smul, Real.norm_of_nonneg (zero_lt_one.trans_le (hs1 k)).le]
            exact mul_le_mul (hs2 k) (hM _).2 (norm_nonneg _) (by norm_num)
          have h2 : ‖∇ (φ : E → ℝ) x‖ ≤ M := (hM x).2
          linarith [norm_sub_le (s k • ∇ (φ : E → ℝ) (x₀ + s k • (x - x₀))) (∇ (φ : E → ℝ) x)]
        · rw [indicator_of_notMem hx]
          have h1 : ∇ (φ : E → ℝ) x = 0 := hgrad_zero_off x (fun hm ↦ hx (hRsub hm))
          have h2 : ∇ (φ : E → ℝ) (x₀ + s k • (x - x₀)) = 0 :=
            hgrad_zero_off _ (fun hm ↦ hmem_ball k x hx (hRsub hm))
          simp [h1, h2])
      (fun x ↦ by
        have ht := hslim.smul ((hcg.tendsto x).comp (harg_lim x))
        simpa [one_smul] using ht)

private lemma tendsto_radialDilateL {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x₀ : E) (u : W1p m (⊤ : Opens E) p)
    {s : ℕ → ℝ} (hs1 : ∀ k, 1 ≤ s k) (hs2 : ∀ k, s k ≤ 2) (hslim : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun k ↦ radialDilateL (m := m) (p := p) hp_top x₀ (zero_lt_one.trans_le (hs1 k)) u)
      atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := m) (p := p) hp_top u) (ε / 4) (by positivity)
  have hφ_lim := Metric.tendsto_atTop.mp
    (tendsto_radialDilateL_ofTestFunctionₗ (m := m) hp_top x₀ φ hs1 hs2 hslim) (ε / 4)
      (by positivity)
  obtain ⟨N, hN⟩ := hφ_lim
  refine ⟨N, fun k hk ↦ ?_⟩
  let Dk := radialDilateL (m := m) (p := p) hp_top x₀ (zero_lt_one.trans_le (hs1 k))
  let v := W1p.ofTestFunctionₗ m ⊤ p φ
  have h1 : dist (Dk u) (Dk v) ≤ 2 * dist u v := by
    rw [dist_eq_norm, dist_eq_norm, ← Dk.map_sub u v]
    exact (Dk.le_opNorm (u - v)).trans
      (mul_le_mul_of_nonneg_right (norm_radialDilateL_le_two (m := m) hp_top x₀ (hs1 k) (hs2 k))
        (norm_nonneg _))
  have h2 : dist u v < ε / 4 := hφ
  have h2' : dist v u < ε / 4 := by rwa [dist_comm]
  have h3 : dist (Dk v) v < ε / 4 := hN k hk
  linarith [dist_triangle4 (Dk u) (Dk v) v u]

/-- **Reverse-exponent zero-boundary transfer on balls.** If `z₂ ∈ W_0^{1,2}(B)` and
`z ∈ W^{1,p}(B)` (`1 ≤ p < ∞`) agree a.e. in value on `B = ball x₀ r`, then `z ∈ W_0^{1,p}(B)`. -/
theorem W1p.mem_w1p0Submodule_ball_of_mem_w1p0Submodule_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {x₀ : E} {r : ℝ} (hr : 0 < r)
    {z : W1p m (⟨ball x₀ r, isOpen_ball⟩ : Opens E) p}
    {z₂ : W1p m (⟨ball x₀ r, isOpen_ball⟩ : Opens E) 2}
    (hz₂ : z₂ ∈ w1p0Submodule m ⟨ball x₀ r, isOpen_ball⟩ 2)
    (hval : (W1p.value z : E → ℝ) =ᵐ[m.restrict (ball x₀ r)] (W1p.value z₂ : E → ℝ)) :
    z ∈ w1p0Submodule m ⟨ball x₀ r, isOpen_ball⟩ p := by
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hgrad : (W1p.gradient z : E → E) =ᵐ[m.restrict (ball x₀ r)] (W1p.gradient z₂ : E → E) := by
    have hwd1 : HasWeakFDerivOn m B (W1p.value z₂) (fun x ↦ innerSL ℝ (W1p.gradient z x)) :=
      (W1p.hasWeakFDerivOn z).congr_ae hval
    have hae := hwd1.ae_eq (W1p.hasWeakFDerivOn z₂)
    exact hae.mono fun x hx ↦ (InnerProductSpace.toDual ℝ E).injective hx
  let Z₂ : W1p m (⊤ : Opens E) 2 :=
    (W1p0.extendByZeroL (p := 2) (Omega := B) le_top ⟨z₂, hz₂⟩).val
  have hZ₂_val : (W1p.value Z₂ : E → ℝ) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
      (ball x₀ r).indicator (W1p.value z : E → ℝ) := by
    have h1 : (W1p.value Z₂ : E → ℝ) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
        (ball x₀ r).indicator (W1p.value z₂ : E → ℝ) := by
      dsimp only [Z₂]
      rw [W1p0.value_extendByZeroL]
      exact coeFn_extendByZeroLpₗᵢ _ _ _ _
    have h2 : (ball x₀ r).indicator (W1p.value z₂ : E → ℝ)
        =ᵐ[m.restrict ((⊤ : Opens E) : Set E)] (ball x₀ r).indicator (W1p.value z : E → ℝ) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp hval] with x hx
      by_cases hxB : x ∈ ball x₀ r
      · rw [indicator_of_mem hxB, indicator_of_mem hxB, hx hxB]
      · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]
    exact h1.trans h2
  have hZ₂_grad : (W1p.gradient Z₂ : E → E) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
      (ball x₀ r).indicator (W1p.gradient z : E → E) := by
    have h1 : (W1p.gradient Z₂ : E → E) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
        (ball x₀ r).indicator (W1p.gradient z₂ : E → E) := by
      dsimp only [Z₂]
      rw [W1p0.gradient_extendByZeroL]
      exact coeFn_extendByZeroLpₗᵢ _ _ _ _
    have h2 : (ball x₀ r).indicator (W1p.gradient z₂ : E → E)
        =ᵐ[m.restrict ((⊤ : Opens E) : Set E)] (ball x₀ r).indicator (W1p.gradient z : E → E) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp hgrad] with x hx
      by_cases hxB : x ∈ ball x₀ r
      · rw [indicator_of_mem hxB, indicator_of_mem hxB, hx hxB]
      · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]
    exact h1.trans h2
  have hv_mem : MemLp ((ball x₀ r).indicator (W1p.value z : E → ℝ)) p
      (m.restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).mpr
      (Lp.memLp (W1p.value z))
  have hg_mem : MemLp ((ball x₀ r).indicator (W1p.gradient z : E → E)) p
      (m.restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).mpr
      (Lp.memLp (W1p.gradient z))
  have hwdZ : HasWeakFDerivOn m ⊤ (hv_mem.toLp _) (fun x ↦ innerSL ℝ (hg_mem.toLp _ x)) := by
    refine ((W1p.hasWeakFDerivOn Z₂).congr_ae (hZ₂_val.trans hv_mem.coeFn_toLp.symm)).congr_ae_deriv
      ?_
    filter_upwards [hZ₂_grad, hg_mem.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  let Z : W1p m (⊤ : Opens E) p := W1p.mk (hv_mem.toLp _) (hg_mem.toLp _) hwdZ
  have hZ_restrict : W1p.restrictL (U := B) le_top Z = z := by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [W1p.value_restrictL_ae (U := B) le_top Z,
      ae_restrict_of_ae_restrict_of_subset (subset_univ (ball x₀ r))
        ((W1p.value_mk (hv_mem.toLp _) (hg_mem.toLp _) hwdZ) ▸ hv_mem.coeFn_toLp),
      ae_restrict_mem isOpen_ball.measurableSet] with x h1 h2 hxB
    rw [h1, h2, indicator_of_mem (show x ∈ ball x₀ r from hxB)]
  let s : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 2)⁻¹
  have hs1 : ∀ k, 1 ≤ s k := fun k ↦ by
    dsimp [s]; linarith [show (0 : ℝ) < ((k : ℝ) + 2)⁻¹ by positivity]
  have hs_gt1 : ∀ k, 1 < s k := fun k ↦ by
    dsimp [s]; linarith [show (0 : ℝ) < ((k : ℝ) + 2)⁻¹ by positivity]
  have hs2 : ∀ k, s k ≤ 2 := fun k ↦ by
    dsimp [s]
    have h1 : ((k : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hslim : Tendsto s atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hZ_lim : Tendsto (fun k ↦ W1p.restrictL (U := B) le_top
      (radialDilateL (m := m) (p := p) hp_top x₀ (zero_lt_one.trans_le (hs1 k)) Z))
      atTop (𝓝 z) := by
    rw [← hZ_restrict]
    exact ((W1p.restrictL (mu := m) (U := B) (p := p) le_top).continuous.tendsto Z).comp
      (tendsto_radialDilateL (m := m) hp_top x₀ Z hs1 hs2 hslim)
  have hmem_k : ∀ k, W1p.restrictL (U := B) le_top
      (radialDilateL (m := m) (p := p) hp_top x₀ (zero_lt_one.trans_le (hs1 k)) Z) ∈
        w1p0Submodule m B p := fun k ↦ by
    let K : Set E := closedBall x₀ (r / s k)
    have hK_cpt : IsCompact K := isCompact_closedBall x₀ (r / s k)
    have hK_sub : K ⊆ (B : Set E) := closedBall_subset_ball (div_lt_self hr (hs_gt1 k))
    refine W1p.mem_w1p0Submodule_of_isCompact hp_top hK_cpt hK_sub ?_
    have hZ_zero : ∀ᵐ y ∂m, y ∉ ball x₀ r → W1p.value Z y = 0 := by
      have h1 : (W1p.value Z : E → ℝ) =ᵐ[m] (ball x₀ r).indicator (W1p.value z : E → ℝ) := by
        have h1' : (W1p.value Z : E → ℝ) =ᵐ[m.restrict ((⊤ : Opens E) : Set E)]
            (ball x₀ r).indicator (W1p.value z : E → ℝ) :=
          (W1p.value_mk (hv_mem.toLp _) (hg_mem.toLp _) hwdZ) ▸ hv_mem.coeFn_toLp
        exact h1'.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
      exact h1.mono fun y hy hyB ↦ by rw [hy, indicator_of_notMem hyB]
    have hcomp : ∀ᵐ x ∂m, x₀ + s k • (x - x₀) ∉ ball x₀ r →
        W1p.value Z (x₀ + s k • (x - x₀)) = 0 :=
      (quasiMeasurePreserving_radialDilate m x₀
        (zero_lt_one.trans_le (hs1 k)).ne').ae hZ_zero
    filter_upwards [W1p.value_restrictL_ae (U := B) le_top
        (radialDilateL (m := m) (p := p) hp_top x₀ (zero_lt_one.trans_le (hs1 k)) Z),
      ae_restrict_of_ae_restrict_of_subset (subset_univ (ball x₀ r))
        (value_radialDilateL_ae (m := m) hp_top x₀ (zero_lt_one.trans_le (hs1 k)) Z),
      ae_restrict_of_ae hcomp] with x h1 h2 h3 hxK
    rw [h1, h2]
    refine h3 ?_
    intro hmem
    apply hxK
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_lt_one.trans_le (hs1 k)).le] at hmem
    rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (zero_lt_one.trans_le (hs1 k))]
    linarith
  exact (w1p0Submodule m B p).isClosed.mem_of_tendsto hZ_lim (Eventually.of_forall hmem_k)

end BallZeroBoundary

section SmoothBoundaryApprox

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

/-- Restriction of a weak `p`-harmonic function to a sub-open set `U ≤ Ω` is weak `p`-harmonic. -/
theorem IsWeakPHarmonic.restrictL {Ω U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hU : U ≤ Ω) {u : W1p m Ω p} (hu : IsWeakPHarmonic u) :
    IsWeakPHarmonic (W1p.restrictL hU u) :=
  isWeakPHarmonic_iff.mpr fun φ ↦ by
    have h0 := isWeakPHarmonic_iff.mp hu (W1p0.extendByZeroL hU φ)
    rw [pLaplacePairing_def] at h0 ⊢
    rw [← h0]
    have hgrad_ext : (W1p.gradient (W1p0.extendByZeroL hU φ : W1p m Ω p) : E → E)
        =ᵐ[m.restrict (Ω : Set E)]
          (U : Set E).indicator (W1p.gradient (φ : W1p m U p) : E → E) := by
      rw [W1p0.gradient_extendByZeroL]
      exact coeFn_extendByZeroLpₗᵢ _ _ _ _
    have hgrad_res := W1p.gradient_restrictL_ae hU u
    have hsub : (U : Set E) ⊆ (Ω : Set E) := hU
    have heq_int : ∫ x in (Ω : Set E),
          ⟪pLaplaceVec p.toReal (W1p.gradient u x),
            W1p.gradient (W1p0.extendByZeroL hU φ : W1p m Ω p) x⟫_ℝ ∂m =
        ∫ x in (Ω : Set E), (U : Set E).indicator
          (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x),
            W1p.gradient (φ : W1p m U p) x⟫_ℝ) x ∂m := by
      refine integral_congr_ae (hgrad_ext.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
      by_cases hxU : x ∈ (U : Set E) <;> simp [hxU]
    rw [heq_int, integral_indicator U.isOpen.measurableSet,
      Measure.restrict_restrict_of_subset hsub]
    refine integral_congr_ae (hgrad_res.mono fun x hx ↦ by dsimp only; rw [hx])

omit [FiniteDimensional ℝ E] in
/-- Strong `L^p` gradient convergence from vanishing monotone pairing for `1 < p < ∞`. -/
theorem tendsto_gradient_of_tendsto_pLaplacePairing_sub {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {u : W1p m Ω p} {h : ℕ → W1p m Ω p}
    {M : ℝ} (hM : ∀ k, ‖W1p.gradient (h k)‖ ≤ M)
    (hpair : Tendsto (fun k ↦ pLaplacePairing (h k) (h k - u) - pLaplacePairing u (h k - u))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ W1p.gradient (h k)) atTop (𝓝 (W1p.gradient u)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_gt1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt1
  have hgrad_sub : ∀ k, (W1p.gradient (h k - u) : E → E) =ᵐ[m.restrict (Ω : Set E)]
      fun x ↦ W1p.gradient (h k) x - W1p.gradient u x := fun k ↦ by
    rw [map_sub]
    exact Lp.coeFn_sub (W1p.gradient (h k)) (W1p.gradient u)
  have hpair_eq : ∀ k, pLaplacePairing (h k) (h k - u) - pLaplacePairing u (h k - u) =
      ∫ x in (Ω : Set E),
        ⟪pLaplaceVec p.toReal (W1p.gradient (h k) x) - pLaplaceVec p.toReal (W1p.gradient u x),
          W1p.gradient (h k) x - W1p.gradient u x⟫_ℝ ∂m := fun k ↦ by
    rw [pLaplacePairing_def, pLaplacePairing_def,
      ← integral_sub (integrable_inner_pLaplaceVec_gradient hp1 hp_top (h k) (h k - u))
        (integrable_inner_pLaplaceVec_gradient hp1 hp_top u (h k - u))]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_sub k] with x hx
    rw [hx, inner_sub_left]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrpow_zero : Tendsto (fun k ↦ ‖W1p.gradient (h k) - W1p.gradient u‖ ^ p.toReal)
      atTop (𝓝 0) := by
    let upperBound : ℕ → ℝ := fun k ↦
      if 2 ≤ p.toReal then
        (2 : ℝ) ^ (p.toReal - 1) * (pLaplacePairing (h k) (h k - u) - pLaplacePairing u (h k - u))
      else
        (p.toReal - 1)⁻¹ * (max M 0 + ‖W1p.gradient u‖) ^ (p.toReal * (2 - p.toReal) / 2) *
          (pLaplacePairing (h k) (h k - u) - pLaplacePairing u (h k - u)) ^ (p.toReal / 2)
    refine squeeze_zero (g := upperBound) (fun k ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ ?_
    swap
    · rcases le_or_gt 2 p.toReal with hp2 | hp2
      · simp only [upperBound, hp2, ↓reduceIte]
        exact (tendsto_const_nhds (x := (2 : ℝ) ^ (p.toReal - 1))).mul hpair |>.trans
          (by rw [mul_zero])
      · simp only [upperBound, not_le.mpr hp2, ↓reduceIte]
        let Csub : ℝ :=
          (p.toReal - 1)⁻¹ * (max M 0 + ‖W1p.gradient u‖) ^ (p.toReal * (2 - p.toReal) / 2)
        have ht := (tendsto_const_nhds (x := Csub)).mul
          (((Real.continuous_rpow_const (half_pos hp_pos).le).tendsto 0).comp hpair)
        simpa [Real.zero_rpow (half_pos hp_pos).ne'] using ht
    · intro k
      have hint_sub : Integrable (fun x ↦ ‖W1p.gradient (h k) x - W1p.gradient u x‖ ^ p.toReal)
          (m.restrict (Ω : Set E)) := by
        have h1 := (Lp.memLp (W1p.gradient (h k) - W1p.gradient u)).integrable_norm_rpow hp0 hp_top
        exact h1.congr ((Lp.coeFn_sub (W1p.gradient (h k)) (W1p.gradient u)).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.sub_apply])
      have hint_pair : Integrable (fun x ↦
            ⟪pLaplaceVec p.toReal (W1p.gradient (h k) x) - pLaplaceVec p.toReal (W1p.gradient u x),
              W1p.gradient (h k) x - W1p.gradient u x⟫_ℝ) (m.restrict (Ω : Set E)) := by
        have h1 := (integrable_inner_pLaplaceVec_gradient hp1 hp_top (h k) (h k - u)).sub
          (integrable_inner_pLaplaceVec_gradient hp1 hp_top u (h k - u))
        refine h1.congr ?_
        filter_upwards [hgrad_sub k] with x hx
        dsimp only [Pi.sub_apply]
        rw [hx, inner_sub_left]
      have hnorm_eq : ‖W1p.gradient (h k) - W1p.gradient u‖ ^ p.toReal =
          ∫ x in (Ω : Set E), ‖W1p.gradient (h k) x - W1p.gradient u x‖ ^ p.toReal ∂m := by
        rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient (h k) - W1p.gradient u)]
        exact integral_congr_ae ((Lp.coeFn_sub (W1p.gradient (h k)) (W1p.gradient u)).mono
          fun x hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
      dsimp only [upperBound]
      rw [hnorm_eq, hpair_eq k]
      rcases le_or_gt 2 p.toReal with hp2 | hp2
      · simp only [hp2, ↓reduceIte]
        rw [← integral_const_mul]
        refine integral_mono hint_sub (hint_pair.const_mul _) fun x ↦ ?_
        have htl := two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub hp2
          (W1p.gradient (h k) x) (W1p.gradient u x)
        have hinv : (2 : ℝ) ^ (p.toReal - 1) * (2 : ℝ) ^ (1 - p.toReal) = 1 := by
          rw [← Real.rpow_add two_pos]; simp
        have hpos : 0 ≤ (2 : ℝ) ^ (p.toReal - 1) := by positivity
        have := mul_le_mul_of_nonneg_left htl hpos
        linarith [show (2 : ℝ) ^ (p.toReal - 1) * ((2 : ℝ) ^ (1 - p.toReal) *
            ‖W1p.gradient (h k) x - W1p.gradient u x‖ ^ p.toReal) =
            ‖W1p.gradient (h k) x - W1p.gradient u x‖ ^ p.toReal by
          rw [← mul_assoc, hinv, one_mul]]
      · simp only [not_le.mpr hp2, ↓reduceIte]
        have hp1_pos : 0 < p.toReal - 1 := sub_pos.mpr hp_gt1
        have h2p_pos : 0 < 2 - p.toReal := sub_pos.mpr hp2
        have hconj : Real.HolderConjugate (2 / p.toReal) (2 / (2 - p.toReal)) := by
          refine Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hp_pos]; exact hp2, ?_⟩
          field_simp [hp_pos.ne', h2p_pos.ne']; ring
        let D : E → ℝ := fun x ↦
          ⟪pLaplaceVec p.toReal (W1p.gradient (h k) x) - pLaplaceVec p.toReal (W1p.gradient u x),
            W1p.gradient (h k) x - W1p.gradient u x⟫_ℝ
        let S : E → ℝ := fun x ↦ ‖W1p.gradient (h k) x‖ + ‖W1p.gradient u x‖
        have hD_nonneg : ∀ x, 0 ≤ D x := fun x ↦ inner_pLaplaceVec_sub_nonneg hp_gt1 _ _
        have hS_nonneg : ∀ x, 0 ≤ S x := fun x ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
        have hS_mem : MemLp S p (m.restrict (Ω : Set E)) :=
          (Lp.memLp (W1p.gradient (h k))).norm.add (Lp.memLp (W1p.gradient u)).norm
        have hD_mem : MemLp (fun x ↦ D x ^ (p.toReal / 2)) (ENNReal.ofReal (2 / p.toReal))
            (m.restrict (Ω : Set E)) := by
          refine (integrable_norm_rpow_iff
            (hint_pair.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
            (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp ?_
          refine hint_pair.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (by positivity),
            Real.norm_of_nonneg (Real.rpow_nonneg (hD_nonneg x) _),
            ← Real.rpow_mul (hD_nonneg x), show (p.toReal / 2) * (2 / p.toReal) = 1 by
              field_simp [hp_pos.ne'], Real.rpow_one]
        have hSp_int : Integrable (fun x ↦ S x ^ p.toReal) (m.restrict (Ω : Set E)) := by
          simpa only [Real.norm_of_nonneg (hS_nonneg _)] using
            hS_mem.integrable_norm_rpow hp0 hp_top
        have hS2_mem : MemLp (fun x ↦ S x ^ (p.toReal * (2 - p.toReal) / 2))
            (ENNReal.ofReal (2 / (2 - p.toReal))) (m.restrict (Ω : Set E)) := by
          refine (integrable_norm_rpow_iff
            (hS_mem.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
            (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp ?_
          refine hSp_int.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (by positivity),
            Real.norm_of_nonneg (Real.rpow_nonneg (hS_nonneg x) _),
            ← Real.rpow_mul (hS_nonneg x),
            show p.toReal * (2 - p.toReal) / 2 * (2 / (2 - p.toReal)) = p.toReal by
              field_simp [h2p_pos.ne']]
        have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
          (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hD_nonneg x) _)
          (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hS_nonneg x) _)
          hD_mem hS2_mem
        have hD_int_eq : (∫ x in (Ω : Set E), (D x ^ (p.toReal / 2)) ^ (2 / p.toReal) ∂m) ^
            (1 / (2 / p.toReal)) = (∫ x in (Ω : Set E), D x ∂m) ^ (p.toReal / 2) := by
          rw [one_div_div]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [← Real.rpow_mul (hD_nonneg x),
            show p.toReal / 2 * (2 / p.toReal) = 1 by field_simp [hp_pos.ne'], Real.rpow_one]
        have hS_int_eq : (∫ x in (Ω : Set E),
              (S x ^ (p.toReal * (2 - p.toReal) / 2)) ^ (2 / (2 - p.toReal)) ∂m) ^
            (1 / (2 / (2 - p.toReal))) =
              (∫ x in (Ω : Set E), S x ^ p.toReal ∂m) ^ ((2 - p.toReal) / 2) := by
          rw [one_div_div]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [← Real.rpow_mul (hS_nonneg x),
            show p.toReal * (2 - p.toReal) / 2 * (2 / (2 - p.toReal)) = p.toReal by
              field_simp [h2p_pos.ne']]
        rw [hD_int_eq, hS_int_eq] at hholder
        have hS_norm_le : (∫ x in (Ω : Set E), S x ^ p.toReal ∂m) ^ ((2 - p.toReal) / 2) ≤
            (max M 0 + ‖W1p.gradient u‖) ^ (p.toReal * (2 - p.toReal) / 2) := by
          have hSn : ∫ x in (Ω : Set E), S x ^ p.toReal ∂m = ‖hS_mem.toLp S‖ ^ p.toReal := by
            rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (hS_mem.toLp S)]
            exact integral_congr_ae (hS_mem.coeFn_toLp.mono fun x hx ↦ by
              dsimp only at hx ⊢; rw [hx, Real.norm_of_nonneg (hS_nonneg x)])
          have hSn_le : ‖hS_mem.toLp S‖ ≤ max M 0 + ‖W1p.gradient u‖ := by
            have heq : hS_mem.toLp S = (Lp.memLp (W1p.gradient (h k))).norm.toLp _ +
                (Lp.memLp (W1p.gradient u)).norm.toLp _ := by
              apply Lp.ext
              filter_upwards [hS_mem.coeFn_toLp, Lp.coeFn_add
                  ((Lp.memLp (W1p.gradient (h k))).norm.toLp _)
                  ((Lp.memLp (W1p.gradient u)).norm.toLp _),
                (Lp.memLp (W1p.gradient (h k))).norm.coeFn_toLp,
                (Lp.memLp (W1p.gradient u)).norm.coeFn_toLp] with x h1 h2 h3 h4
              rw [h1, h2, Pi.add_apply, h3, h4]
            rw [heq]
            have hn1 : ‖(Lp.memLp (W1p.gradient (h k))).norm.toLp _‖ = ‖W1p.gradient (h k)‖ := by
              rw [Lp.norm_def, Lp.norm_def]; congr 1
              exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
                ((Lp.memLp (W1p.gradient (h k))).norm.coeFn_toLp.mono fun x hx ↦ by
                  rw [hx, Real.norm_of_nonneg (norm_nonneg _)])
            have hn2 : ‖(Lp.memLp (W1p.gradient u)).norm.toLp _‖ = ‖W1p.gradient u‖ := by
              rw [Lp.norm_def, Lp.norm_def]; congr 1
              exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
                ((Lp.memLp (W1p.gradient u)).norm.coeFn_toLp.mono fun x hx ↦ by
                  rw [hx, Real.norm_of_nonneg (norm_nonneg _)])
            calc ‖(Lp.memLp (W1p.gradient (h k))).norm.toLp _ +
                    (Lp.memLp (W1p.gradient u)).norm.toLp _‖
                ≤ ‖(Lp.memLp (W1p.gradient (h k))).norm.toLp _‖ +
                    ‖(Lp.memLp (W1p.gradient u)).norm.toLp _‖ := norm_add_le _ _
              _ = ‖W1p.gradient (h k)‖ + ‖W1p.gradient u‖ := by rw [hn1, hn2]
              _ ≤ max M 0 + ‖W1p.gradient u‖ :=
                  add_le_add ((hM k).trans (le_max_left _ _)) le_rfl
          rw [hSn, ← Real.rpow_mul (norm_nonneg _),
            show p.toReal * ((2 - p.toReal) / 2) = p.toReal * (2 - p.toReal) / 2 by ring]
          exact Real.rpow_le_rpow (norm_nonneg _) hSn_le (by positivity)
        have hprod_int : Integrable (fun x ↦ D x ^ (p.toReal / 2) *
              S x ^ (p.toReal * (2 - p.toReal) / 2)) (m.restrict (Ω : Set E)) := by
          refine ((hint_pair.div_const (2 / p.toReal)).add
            (hSp_int.div_const (2 / (2 - p.toReal)))).mono'
            (hD_mem.aestronglyMeasurable.mul hS2_mem.aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hD_nonneg x) _)
            (Real.rpow_nonneg (hS_nonneg x) _))]
          have hy := Real.young_inequality_of_nonneg
            (Real.rpow_nonneg (hD_nonneg x) (p.toReal / 2))
            (Real.rpow_nonneg (hS_nonneg x) (p.toReal * (2 - p.toReal) / 2)) hconj
          have h1 : (D x ^ (p.toReal / 2)) ^ (2 / p.toReal) = D x := by
            rw [← Real.rpow_mul (hD_nonneg x),
              show p.toReal / 2 * (2 / p.toReal) = 1 by field_simp [hp_pos.ne'], Real.rpow_one]
          have h2 : (S x ^ (p.toReal * (2 - p.toReal) / 2)) ^ (2 / (2 - p.toReal)) =
              S x ^ p.toReal := by
            rw [← Real.rpow_mul (hS_nonneg x),
              show p.toReal * (2 - p.toReal) / 2 * (2 / (2 - p.toReal)) = p.toReal by
                field_simp [h2p_pos.ne']]
          rwa [h1, h2] at hy
        have htl_int : (p.toReal - 1) *
              ∫ x in (Ω : Set E), ‖W1p.gradient (h k) x - W1p.gradient u x‖ ^ p.toReal ∂m ≤
            ∫ x in (Ω : Set E),
              D x ^ (p.toReal / 2) * S x ^ (p.toReal * (2 - p.toReal) / 2) ∂m := by
          rw [← integral_const_mul]
          refine integral_mono (hint_sub.const_mul _) hprod_int
            fun x ↦ subquadratic_mul_norm_sub_rpow_le_rpow_inner_pLaplaceVec_sub hp_gt1 hp2.le _ _
        have hD_int_nonneg : 0 ≤ (∫ x in (Ω : Set E), D x ∂m) ^ (p.toReal / 2) :=
          Real.rpow_nonneg (integral_nonneg hD_nonneg) _
        have hcomb : (p.toReal - 1) *
              ∫ x in (Ω : Set E), ‖W1p.gradient (h k) x - W1p.gradient u x‖ ^ p.toReal ∂m ≤
            (∫ x in (Ω : Set E), D x ∂m) ^ (p.toReal / 2) *
              (max M 0 + ‖W1p.gradient u‖) ^ (p.toReal * (2 - p.toReal) / 2) :=
          htl_int.trans (hholder.trans (mul_le_mul_of_nonneg_left hS_norm_le hD_int_nonneg))
        rw [mul_assoc, mul_comm ((max M 0 + ‖W1p.gradient u‖) ^ _)]
        exact (le_inv_mul_iff₀ hp1_pos).mpr hcomb
  have hpow := ((Real.continuous_rpow_const (inv_nonneg.mpr hp_pos.le)).tendsto 0).comp hrpow_zero
  rw [Function.comp_def, Real.zero_rpow (inv_ne_zero hp_pos.ne')] at hpow
  exact hpow.congr fun k ↦ by
    rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

private lemma exists_seq_smooth_pHarmonic_tendsto_of_poincare {Ω : Opens E}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {u : W1p m Ω (ENNReal.ofReal p)} (hu : IsWeakPHarmonic u)
    {x₀ : E} {r C : ℝ}
    (hpoinc : SupportsPPoincare m ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p) C)
    (hclosed : closedBall x₀ r ⊆ (Ω : Set E)) :
    ∃ (φ : ℕ → 𝓓((⊤ : Opens E), ℝ))
      (h : ℕ → W1p m ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p)),
      (∀ k, IsWeakPLaplaceDirichletSol
        (W1p.restrictL (U := ⟨ball x₀ r, isOpen_ball⟩) le_top
          (W1p.ofTestFunctionₗ m ⊤ (ENNReal.ofReal p) (φ k))) 0 (h k)) ∧
      Tendsto (fun k ↦ W1p.gradient (h k)) atTop
        (𝓝 (W1p.gradient (W1p.restrictL (U := ⟨ball x₀ r, isOpen_ball⟩)
          (ball_subset_closedBall.trans hclosed) u))) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hclosed
  have hq1 : 1 < q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp) |>.mpr hp
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨uTop, huTop_val, -⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact hq_top u
    (isCompact_closedBall x₀ r) hclosed
  have hres_eq : W1p.restrictL (U := B) le_top uTop = W1p.restrictL (U := B) hBΩ u := by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [W1p.value_restrictL_ae (U := B) le_top uTop,
      W1p.value_restrictL_ae (U := B) hBΩ u,
      ae_restrict_of_ae huTop_val, ae_restrict_mem isOpen_ball.measurableSet] with x h1 h2 h3 hxB
    rw [h1, h2, h3 (ball_subset_closedBall hxB)]
  have hdense := W1p.denseRange_ofTestFunctionₗ_top (mu := m) (p := q) hq_top uTop
  have hex : ∀ k : ℕ, ∃ ψ : 𝓓((⊤ : Opens E), ℝ),
      dist (W1p.ofTestFunctionₗ m ⊤ q ψ) uTop < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨ψ, hψ⟩ := Metric.mem_closure_range_iff.mp hdense ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨ψ, by rwa [dist_comm]⟩
  choose φ hφ using hex
  have hφ_lim : Tendsto (fun k ↦ W1p.ofTestFunctionₗ m ⊤ q (φ k)) atTop (𝓝 uTop) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hφ k).trans_le ?_⟩
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact hinv.trans (by simpa [one_div] using hN.le)
  let g : ℕ → W1p m B q := fun k ↦ W1p.restrictL (U := B) le_top
    (W1p.ofTestFunctionₗ m ⊤ q (φ k))
  have hg_lim : Tendsto g atTop (𝓝 (W1p.restrictL (U := B) hBΩ u)) := by
    rw [← hres_eq]
    exact ((W1p.restrictL (mu := m) (U := B) (p := q) le_top).continuous.tendsto uTop).comp
      hφ_lim
  have hh_ex : ∀ k, ∃ h0 : W1p m B q, IsWeakPLaplaceDirichletSol (g k) 0 h0 := fun k ↦
    (existsUnique_isWeakPLaplaceDirichletSol hq1 hq_top hpoinc (g k) 0).exists
  choose h hh using hh_ex
  refine ⟨φ, h, hh, ?_⟩
  let uB : W1p m B q := W1p.restrictL (U := B) hBΩ u
  have huB_harm : IsWeakPHarmonic uB := hu.restrictL hBΩ
  have hh_grad_le : ∀ k, ‖W1p.gradient (h k)‖ ≤ ‖W1p.gradient (g k)‖ := fun k ↦ by
    have hmin := ((isWeakPLaplaceDirichletSol_iff_forall_le hq1 hq_top).mp (hh k)).2 (g k)
      (by simp)
    simp only [pDirichletAction_def, zero_apply, sub_zero, pDirichletEnergy_def] at hmin
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
    have hpow := (div_le_div_iff_of_pos_right hq_pos).mp hmin
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq_pos).mp hpow
  have hgrad_g_lim : Tendsto (fun k ↦ W1p.gradient (g k)) atTop (𝓝 (W1p.gradient uB)) :=
    ((W1p.gradient (mu := m) (Omega := B) (p := q)).continuous.tendsto uB).comp hg_lim
  obtain ⟨M, hM_g⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ hgrad_g_lim)
  have hM : ∀ k, ‖W1p.gradient (h k)‖ ≤ max M 0 := fun k ↦
    (hh_grad_le k).trans ((hM_g (W1p.gradient (g k)) ⟨k, rfl⟩).trans (le_max_left _ _))
  refine tendsto_gradient_of_tendsto_pLaplacePairing_sub (u := uB) hq1 hq_top hM ?_
  have hpair_eq : ∀ k, pLaplacePairing (h k) (h k - uB) - pLaplacePairing uB (h k - uB) =
      pLaplacePairing (h k) (g k - uB) - pLaplacePairing uB (g k - uB) := fun k ↦ by
    have hsplit : h k - uB = (h k - g k) + (g k - uB) := by abel
    let φk : W1p0 m B q := ⟨h k - g k, (hh k).sub_mem⟩
    rw [hsplit, pLaplacePairing_add_right hq1 hq_top, pLaplacePairing_add_right hq1 hq_top]
    have h1 : pLaplacePairing (h k) (h k - g k) = 0 := by
      change pLaplacePairing (h k) (φk : W1p m B q) = 0
      simpa using (hh k).pairing_eq φk
    have h2 : pLaplacePairing uB (h k - g k) = 0 := isWeakPHarmonic_iff.mp huB_harm φk
    rw [h1, h2, zero_add, zero_add]
  simp_rw [hpair_eq]
  have hgrad_diff : Tendsto (fun k ↦ ‖W1p.gradient (g k - uB)‖) atTop (𝓝 0) := by
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp hgrad_g_lim
    exact ht.congr fun k ↦ by rw [map_sub]
  have hbound : ∀ k, |pLaplacePairing (h k) (g k - uB) - pLaplacePairing uB (g k - uB)| ≤
      ((max M 0) ^ (q.toReal - 1) + ‖W1p.gradient uB‖ ^ (q.toReal - 1)) *
        ‖W1p.gradient (g k - uB)‖ := fun k ↦ by
    have h1 := abs_pLaplacePairing_le hq1 hq_top (h k) (g k - uB)
    have h2 := abs_pLaplacePairing_le hq1 hq_top uB (g k - uB)
    have hq1_pos : 0 ≤ q.toReal - 1 := by
      have : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
      linarith
    have h3 : ‖W1p.gradient (h k)‖ ^ (q.toReal - 1) ≤ (max M 0) ^ (q.toReal - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) (hM k) hq1_pos
    calc |pLaplacePairing (h k) (g k - uB) - pLaplacePairing uB (g k - uB)|
        ≤ |pLaplacePairing (h k) (g k - uB)| + |pLaplacePairing uB (g k - uB)| := abs_sub _ _
      _ ≤ ‖W1p.gradient (h k)‖ ^ (q.toReal - 1) * ‖W1p.gradient (g k - uB)‖ +
            ‖W1p.gradient uB‖ ^ (q.toReal - 1) * ‖W1p.gradient (g k - uB)‖ := add_le_add h1 h2
      _ ≤ (max M 0) ^ (q.toReal - 1) * ‖W1p.gradient (g k - uB)‖ +
            ‖W1p.gradient uB‖ ^ (q.toReal - 1) * ‖W1p.gradient (g k - uB)‖ := by gcongr
      _ = ((max M 0) ^ (q.toReal - 1) + ‖W1p.gradient uB‖ ^ (q.toReal - 1)) *
            ‖W1p.gradient (g k - uB)‖ := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa [Real.norm_eq_abs] using hbound k) ?_
  simpa using (tendsto_const_nhds (x := (max M 0) ^ (q.toReal - 1) +
    ‖W1p.gradient uB‖ ^ (q.toReal - 1))).mul hgrad_diff

/-- **Smooth boundary approximation for weak `p`-harmonic functions on interior balls.**
Given a weak `p`-harmonic `u ∈ W^{1,p}(Ω)` (`1 < p < ∞`) and `closedBall x₀ r ⊆ Ω` (`r > 0`),
there exist smooth boundary traces `φ m : 𝓓(⊤, ℝ)` and corresponding weak `p`-harmonic solutions
`h m ∈ W^{1,p}(ball x₀ r)` whose gradients converge strongly in `L^p(ball x₀ r)` to `∇u`. -/
theorem exists_seq_smooth_pHarmonic_tendsto {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {u : W1p volume Ω (ENNReal.ofReal p)} (hu : IsWeakPHarmonic u)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    (hclosed : closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ (φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ))
      (h : ℕ → W1p volume ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p)),
      (∀ k, IsWeakPLaplaceDirichletSol
        (W1p.restrictL (U := ⟨ball x₀ r, isOpen_ball⟩) le_top
          (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) (φ k))) 0 (h k)) ∧
      Tendsto (fun k ↦ W1p.gradient (h k)) atTop
        (𝓝 (W1p.gradient (W1p.restrictL (U := ⟨ball x₀ r, isOpen_ball⟩)
          (ball_subset_closedBall.trans hclosed) u))) :=
  exists_seq_smooth_pHarmonic_tendsto_of_poincare hp hu
    (supportsPPoincare_of_subset_ball hr.le subset_rfl) hclosed

end SmoothBoundaryApprox

end TauCeti.PDE

end
