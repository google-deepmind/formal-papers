module

public import PaperLib.Analysis.CowenDouglasCurvature.Basic

import PaperLib.Analysis.InnerProductSpace.OperatorReproducingKernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rank-One Cowen–Douglas Unitary Classification and Unilateral Shift Curvature Witnesses

Unitary classification of rank-one Cowen–Douglas operators on connected open planar domains
(Cowen–Douglas 1978) via sesqui-analytic Gram polarization, harmonic gauge alignment of local
holomorphic eigensections, connected-domain totality of local eigensection spans, and the
Kolmogorov reproducing-kernel feature isometry, together with explicit curvature and
non-equivalence witnesses for unilateral forward, backward, and scaled backward shifts on
`ℓ²(ℕ, ℂ)`.

## Main declarations

* `ContinuousLinearMap.inner_eq_of_differentiableOn_ball_of_norm_eq`,
  `ContinuousLinearMap.inner_eq_of_hasFPowerSeriesOnBall_of_norm_eq`: sesqui-analytic polarization
  recovering off-diagonal inner products `⟪γ₁ z, γ₁ w⟫_ℂ = ⟪γ₂ z, γ₂ w⟫_ℂ` on an open disk from
  equality of norms `‖γ₁ ω‖ = ‖γ₂ ω‖`.
* `ContinuousLinearMap.exists_differentiableOn_ball_norm_exp_smul_eq`: harmonic gauge alignment
  producing a holomorphic scalar gauge `g` on an open disk such that
  `‖Complex.exp (g ω) • γ₂ ω‖ = ‖γ₁ ω‖` whenever `log ‖γ₁‖²` and `log ‖γ₂‖²` have equal mixed
  planar Wirtinger derivatives.
* `ContinuousLinearMap.IsHolomorphicEigensection.topologicalClosure_span_image_eq_top`,
  `ContinuousLinearMap.IsHolomorphicEigensection.dense_span_image`: density in `H` of the linear
  span of values of any local holomorphic eigensection of `T ∈ B_1(Ω)` on a nonempty open subset of
  a connected open domain `Ω`.
* `ContinuousLinearMap.areUnitarilyEquivalent_iff_cowenDouglasCurvature_eq`: rank-one
  Cowen–Douglas unitary classification theorem showing `T₁.AreUnitarilyEquivalent T₂` if and only
  if `T₁.cowenDouglasCurvature ω = T₂.cowenDouglasCurvature ω` for all `ω ∈ Ω`.
* `ContinuousLinearMap.backwardShiftEigensection`,
  `ContinuousLinearMap.cowenDouglasCurvature_backwardShift`,
  `ContinuousLinearMap.isCowenDouglas_smul_backwardShift`,
  `ContinuousLinearMap.cowenDouglasCurvature_smul_backwardShift`,
  `ContinuousLinearMap.areUnitarilyEquivalent_smul_backwardShift_of_norm_eq_one`,
  `ContinuousLinearMap.not_areUnitarilyEquivalent_backwardShift_smul_of_one_lt_norm`,
  `ContinuousLinearMap.isCowenDouglas_two_smul_backwardShift`,
  `ContinuousLinearMap.not_areUnitarilyEquivalent_backwardShift_two_smul`,
  `ContinuousLinearMap.not_isCowenDouglas_forwardShift`,
  `ContinuousLinearMap.not_areUnitarilyEquivalent_forwardShift_backwardShift`: explicit curvature
  `-((1 - ‖ω‖ ^ 2) ^ 2)⁻¹` of the unilateral backward shift on `Metric.ball 0 1`, scaled backward
  shift classification on `Metric.ball 0 1`, and non-equivalence witnesses.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal InnerProduct InnerProductSpace ComplexConjugate Topology
open InnerProductSpace Laplacian

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

/-! ### Sesqui-analytic Gram polarization on open balls -/

section Polarization

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma differentiableAt_inner_comp_conj {f g : ℂ → H} {z : ℂ}
    (hf : DifferentiableAt ℂ f (conj z)) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (fun s ↦ ⟪f (conj s), g s⟫_ℂ) z := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hfC : HasFDerivAt (fun s ↦ f (conj s))
      (((fderiv ℂ f (conj z)).restrictScalars ℝ).comp C) z :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp z C.hasFDerivAt
  have hgR : HasFDerivAt g ((fderiv ℂ g z).restrictScalars ℝ) z :=
    hg.hasFDerivAt.restrictScalars ℝ
  have hinner : DifferentiableAt ℝ (fun s ↦ ⟪f (conj s), g s⟫_ℂ) z :=
    hfC.differentiableAt.inner ℂ hgR.differentiableAt
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hinner, ?_⟩
  rw [fderiv_inner_apply ℂ hfC.differentiableAt hgR.differentiableAt,
    fderiv_inner_apply ℂ hfC.differentiableAt hgR.differentiableAt,
    hfC.fderiv, hgR.fderiv]
  have hC1 : C 1 = 1 := by simp [C]
  have hCI : C Complex.I = -Complex.I := by simp [C]
  have hfI : fderiv ℂ f (conj z) (-Complex.I) = -(Complex.I • fderiv ℂ f (conj z) 1) := by
    rw [map_neg]
    congr 1
    simp
  have hgI : fderiv ℂ g z Complex.I = Complex.I • fderiv ℂ g z 1 := by simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    hC1, hCI, hfI, hgI, inner_smul_right, inner_neg_left, inner_smul_left,
    Complex.conj_I, neg_mul, neg_neg, smul_eq_mul, mul_add]

private lemma frequently_eq_zero_of_real_ball {φ : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ x : ℝ, |x| < δ → φ x = 0) :
    ∃ᶠ s in 𝓝[≠] (0 : ℂ), φ s = 0 := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhdsWithin_iff] at hU
  obtain ⟨ε, hε, hsub⟩ := hU
  set x : ℝ := min (δ / 2) (ε / 2)
  have hx_pos : 0 < x := lt_min (half_pos hδ) (half_pos hε)
  have hx_lt_δ : |x| < δ := by
    rw [abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hx_lt_ε : dist (x : ℂ) 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  exact ⟨(x : ℂ), hsub ⟨hx_lt_ε, hx_ne⟩, h0 x hx_lt_δ⟩

private lemma inner_sub_eq_zero_ball_quarter {ρ : ℝ} (hρ : 0 < ρ)
    {η₁ : ℂ → H₁} {η₂ : ℂ → H₂}
    (hη₁ : ∀ v ∈ Metric.ball (0 : ℂ) ρ, DifferentiableAt ℂ η₁ v)
    (hη₂ : ∀ v ∈ Metric.ball (0 : ℂ) ρ, DifferentiableAt ℂ η₂ v)
    (hdiag : ∀ v ∈ Metric.ball (0 : ℂ) ρ, ⟪η₁ v, η₁ v⟫_ℂ = ⟪η₂ v, η₂ v⟫_ℂ)
    {a b : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) (ρ / 4)) (hb : b ∈ Metric.ball (0 : ℂ) (ρ / 4)) :
    ⟪η₁ a, η₁ b⟫_ℂ - ⟪η₂ a, η₂ b⟫_ℂ = 0 := by
  let Φ : ℂ → ℂ → ℂ := fun s t ↦
    ⟪η₁ (conj s + Complex.I * conj t), η₁ (s + Complex.I * t)⟫_ℂ -
      ⟪η₂ (conj s + Complex.I * conj t), η₂ (s + Complex.I * t)⟫_ℂ
  have hsum_mem : ∀ {s t : ℂ}, s ∈ Metric.ball (0 : ℂ) (ρ / 2) →
      t ∈ Metric.ball (0 : ℂ) (ρ / 2) →
      conj s + Complex.I * conj t ∈ Metric.ball (0 : ℂ) ρ ∧
        s + Complex.I * t ∈ Metric.ball (0 : ℂ) ρ := by
    intro s t hs ht
    rw [Metric.mem_ball, dist_zero_right] at hs ht
    refine ⟨?_, ?_⟩ <;> rw [Metric.mem_ball, dist_zero_right]
    · calc ‖conj s + Complex.I * conj t‖ ≤ ‖conj s‖ + ‖Complex.I * conj t‖ := norm_add_le _ _
        _ = ‖s‖ + ‖t‖ := by simp
        _ < ρ / 2 + ρ / 2 := add_lt_add hs ht
        _ = ρ := add_halves ρ
    · calc ‖s + Complex.I * t‖ ≤ ‖s‖ + ‖Complex.I * t‖ := norm_add_le _ _
        _ = ‖s‖ + ‖t‖ := by simp
        _ < ρ / 2 + ρ / 2 := add_lt_add hs ht
        _ = ρ := add_halves ρ
  have hΦ_an_s : ∀ t ∈ Metric.ball (0 : ℂ) (ρ / 2),
      AnalyticOnNhd ℂ (fun s ↦ Φ s t) (Metric.ball (0 : ℂ) (ρ / 2)) := by
    intro t ht
    refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) Metric.isOpen_ball
    obtain ⟨hm₁, hm₂⟩ := hsum_mem hs ht
    have hd₁ := differentiableAt_inner_comp_conj (f := fun u ↦ η₁ (u + Complex.I * conj t))
      (g := fun u ↦ η₁ (u + Complex.I * t))
      (DifferentiableAt.comp (g := η₁) (conj s) (hη₁ (conj s + Complex.I * conj t) hm₁)
        ((hasDerivAt_id' (conj s)).differentiableAt.add_const (Complex.I * conj t)))
      (DifferentiableAt.comp (g := η₁) s (hη₁ (s + Complex.I * t) hm₂)
        ((hasDerivAt_id' s).differentiableAt.add_const (Complex.I * t)))
    have hd₂ := differentiableAt_inner_comp_conj (f := fun u ↦ η₂ (u + Complex.I * conj t))
      (g := fun u ↦ η₂ (u + Complex.I * t))
      (DifferentiableAt.comp (g := η₂) (conj s) (hη₂ (conj s + Complex.I * conj t) hm₁)
        ((hasDerivAt_id' (conj s)).differentiableAt.add_const (Complex.I * conj t)))
      (DifferentiableAt.comp (g := η₂) s (hη₂ (s + Complex.I * t) hm₂)
        ((hasDerivAt_id' s).differentiableAt.add_const (Complex.I * t)))
    exact (hd₁.sub hd₂).differentiableWithinAt
  have hΦ_an_t : ∀ s ∈ Metric.ball (0 : ℂ) (ρ / 2),
      AnalyticOnNhd ℂ (fun t ↦ Φ s t) (Metric.ball (0 : ℂ) (ρ / 2)) := by
    intro s hs
    refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) Metric.isOpen_ball
    obtain ⟨hm₁, hm₂⟩ := hsum_mem hs ht
    have hd₁ := differentiableAt_inner_comp_conj (f := fun u ↦ η₁ (conj s + Complex.I * u))
      (g := fun u ↦ η₁ (s + Complex.I * u))
      (DifferentiableAt.comp (g := η₁) (conj t) (hη₁ (conj s + Complex.I * conj t) hm₁)
        (((hasDerivAt_id' (conj t)).differentiableAt.const_mul Complex.I).const_add (conj s)))
      (DifferentiableAt.comp (g := η₁) t (hη₁ (s + Complex.I * t) hm₂)
        (((hasDerivAt_id' t).differentiableAt.const_mul Complex.I).const_add s))
    have hd₂ := differentiableAt_inner_comp_conj (f := fun u ↦ η₂ (conj s + Complex.I * u))
      (g := fun u ↦ η₂ (s + Complex.I * u))
      (DifferentiableAt.comp (g := η₂) (conj t) (hη₂ (conj s + Complex.I * conj t) hm₁)
        (((hasDerivAt_id' (conj t)).differentiableAt.const_mul Complex.I).const_add (conj s)))
      (DifferentiableAt.comp (g := η₂) t (hη₂ (s + Complex.I * t) hm₂)
        (((hasDerivAt_id' t).differentiableAt.const_mul Complex.I).const_add s))
    exact (hd₁.sub hd₂).differentiableWithinAt
  have hΦ_real : ∀ {x y : ℝ}, |x| < ρ / 2 → |y| < ρ / 2 → Φ x y = 0 := by
    intro x y hx hy
    have hx' : (x : ℂ) ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hx
    have hy' : (y : ℂ) ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hy
    obtain ⟨_, hm₂⟩ := hsum_mem hx' hy'
    dsimp only [Φ]
    rw [Complex.conj_ofReal, Complex.conj_ofReal, hdiag _ hm₂, sub_self]
  have hΦ_zero : ∀ s ∈ Metric.ball (0 : ℂ) (ρ / 2),
      ∀ t ∈ Metric.ball (0 : ℂ) (ρ / 2), Φ s t = 0 := by
    intro s hs t ht
    refine (hΦ_an_t s hs).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 (ρ / 2)).isPreconnected (Metric.mem_ball_self (half_pos hρ)) ?_ ht
    refine frequently_eq_zero_of_real_ball (half_pos hρ) fun y hy ↦ ?_
    have hy' : (y : ℂ) ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hy
    exact (hΦ_an_s y hy').eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 (ρ / 2)).isPreconnected (Metric.mem_ball_self (half_pos hρ))
      (frequently_eq_zero_of_real_ball (half_pos hρ) fun x hx ↦ hΦ_real hx hy) hs
  rw [Metric.mem_ball, dist_zero_right] at ha hb
  let s : ℂ := (b + conj a) / 2
  let t : ℂ := (b - conj a) / (2 * Complex.I)
  have hbd : ∀ u : ℂ, ‖u‖ ≤ ‖b‖ + ‖conj a‖ → ‖u‖ / 2 < ρ / 2 := fun u hu ↦ by
    rw [Complex.norm_conj] at hu
    linarith
  have hs : s ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [s] using hbd (b + conj a) (norm_add_le _ _)
  have ht : t ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [t] using hbd (b - conj a) (norm_sub_le _ _)
  have hsb : s + Complex.I * t = b := by
    dsimp only [s, t]; field_simp [Complex.I_ne_zero]; ring
  have hsa : conj s + Complex.I * conj t = a := by
    dsimp only [s, t]
    simp only [map_div₀, map_add, map_sub, map_mul, map_ofNat, Complex.conj_conj, Complex.conj_I]
    field_simp [Complex.I_ne_zero]; ring
  have h0 := hΦ_zero s hs t ht
  dsimp only [Φ] at h0
  rwa [hsa, hsb] at h0

/-- Sesqui-analytic polarization on an open disk: if `γ₁ : ℂ → H₁` and `γ₂ : ℂ → H₂` are complex
differentiable on `Metric.ball ω₀ ρ` and satisfy `‖γ₁ ω‖ = ‖γ₂ ω‖` for every
`ω ∈ Metric.ball ω₀ ρ`, then `⟪γ₁ z, γ₁ w⟫_ℂ = ⟪γ₂ z, γ₂ w⟫_ℂ` for all `z, w ∈ Metric.ball ω₀ ρ`. -/
theorem inner_eq_of_differentiableOn_ball_of_norm_eq
    {ω₀ : ℂ} {ρ : ℝ} {γ₁ : ℂ → H₁} {γ₂ : ℂ → H₂}
    (hγ₁ : DifferentiableOn ℂ γ₁ (Metric.ball ω₀ ρ))
    (hγ₂ : DifferentiableOn ℂ γ₂ (Metric.ball ω₀ ρ))
    (hnorm : ∀ ω ∈ Metric.ball ω₀ ρ, ‖γ₁ ω‖ = ‖γ₂ ω‖) :
    ∀ z ∈ Metric.ball ω₀ ρ, ∀ w ∈ Metric.ball ω₀ ρ, ⟪γ₁ z, γ₁ w⟫_ℂ = ⟪γ₂ z, γ₂ w⟫_ℂ := by
  intro z hz w hw
  have hρ : 0 < ρ := Metric.pos_of_mem_ball hz
  let η₁ : ℂ → H₁ := fun v ↦ γ₁ (ω₀ + v)
  let η₂ : ℂ → H₂ := fun v ↦ γ₂ (ω₀ + v)
  have hmem_add : ∀ v ∈ Metric.ball (0 : ℂ) ρ, ω₀ + v ∈ Metric.ball ω₀ ρ := fun v hv ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hη₁ : ∀ v ∈ Metric.ball (0 : ℂ) ρ, DifferentiableAt ℂ η₁ v := fun v hv ↦
    (hγ₁.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem_add v hv))).comp v
      (differentiableAt_id.const_add ω₀)
  have hη₂ : ∀ v ∈ Metric.ball (0 : ℂ) ρ, DifferentiableAt ℂ η₂ v := fun v hv ↦
    (hγ₂.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem_add v hv))).comp v
      (differentiableAt_id.const_add ω₀)
  have hdiag : ∀ v ∈ Metric.ball (0 : ℂ) ρ, ⟪η₁ v, η₁ v⟫_ℂ = ⟪η₂ v, η₂ v⟫_ℂ := fun v hv ↦ by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp [η₁, η₂, hnorm (ω₀ + v) (hmem_add v hv)]
  have han_right : ∀ c : ℂ, AnalyticOnNhd ℂ (fun u ↦ ⟪η₁ c, η₁ u⟫_ℂ - ⟪η₂ c, η₂ u⟫_ℂ)
      (Metric.ball (0 : ℂ) ρ) := fun c ↦
    DifferentiableOn.analyticOnNhd (fun u hu ↦
      (((innerSL ℂ (η₁ c)).differentiableAt.comp u (hη₁ u hu)).sub
        ((innerSL ℂ (η₂ c)).differentiableAt.comp u (hη₂ u hu))).differentiableWithinAt)
      Metric.isOpen_ball
  have hhalf_right : ∀ a ∈ Metric.ball (0 : ℂ) (ρ / 4), ∀ b ∈ Metric.ball (0 : ℂ) ρ,
      ⟪η₁ a, η₁ b⟫_ℂ - ⟪η₂ a, η₂ b⟫_ℂ = 0 := by
    intro a ha b hb
    have hev : (fun u ↦ ⟪η₁ a, η₁ u⟫_ℂ - ⟪η₂ a, η₂ u⟫_ℂ) =ᶠ[𝓝 0] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ρ / 4)] with u hu
      exact inner_sub_eq_zero_ball_quarter hρ hη₁ hη₂ hdiag ha hu
    exact (han_right a).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 ρ).isPreconnected (Metric.mem_ball_self hρ) hev hb
  have hfull : ∀ a ∈ Metric.ball (0 : ℂ) ρ, ∀ b ∈ Metric.ball (0 : ℂ) ρ,
      ⟪η₁ a, η₁ b⟫_ℂ = ⟪η₂ a, η₂ b⟫_ℂ := by
    intro a ha b hb
    have hev : (fun u ↦ ⟪η₁ b, η₁ u⟫_ℂ - ⟪η₂ b, η₂ u⟫_ℂ) =ᶠ[𝓝 0] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ρ / 4)] with u hu
      have h0 := congrArg (starRingEnd ℂ) (hhalf_right u hu b hb)
      rw [Pi.zero_apply]
      simpa only [map_sub, map_zero, inner_conj_symm] using h0
    have hba : ⟪η₁ b, η₁ a⟫_ℂ - ⟪η₂ b, η₂ a⟫_ℂ = 0 :=
      (han_right b).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 ρ).isPreconnected (Metric.mem_ball_self hρ) hev ha
    have hab := congrArg (starRingEnd ℂ) hba
    simp only [map_sub, map_zero, inner_conj_symm] at hab
    exact sub_eq_zero.mp hab
  have hz' : z - ω₀ ∈ Metric.ball (0 : ℂ) ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hw' : w - ω₀ ∈ Metric.ball (0 : ℂ) ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  simpa [η₁, η₂, add_sub_cancel] using hfull (z - ω₀) hz' (w - ω₀) hw'

private lemma eq_zero_of_inner_image_eq_zero
    {B : Set ℂ} {γ : ℂ → H} (hcl : (Submodule.span ℂ (γ '' B)).topologicalClosure = ⊤)
    {x : H} (hx : ∀ z ∈ B, ⟪γ z, x⟫_ℂ = 0) : x = 0 := by
  have hmem : x ∈ (Submodule.span ℂ (γ '' B))ᗮ := by
    rw [Submodule.mem_orthogonal]
    refine fun u ↦ Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero])
    rintro _ ⟨z, hz, rfl⟩
    exact hx z hz
  rw [← Submodule.orthogonal_closure, hcl, Submodule.top_orthogonal_eq_bot] at hmem
  exact hmem

end Polarization

/-! ### Power-series polarization, harmonic gauge alignment, totality, and classification -/

section CompleteHilbert

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Power-series Gram polarization on an open disk: if `γ₁ : ℂ → H₁` and `γ₂ : ℂ → H₂` admit
convergent formal power series on `Metric.eball ω₀ (ENNReal.ofReal ρ)` and have equal norms on
`Metric.ball ω₀ ρ`, then `⟪γ₁ z, γ₁ w⟫_ℂ = ⟪γ₂ z, γ₂ w⟫_ℂ` for all `z, w ∈ Metric.ball ω₀ ρ`. -/
theorem inner_eq_of_hasFPowerSeriesOnBall_of_norm_eq
    {ω₀ : ℂ} {ρ : ℝ} {γ₁ : ℂ → H₁} {γ₂ : ℂ → H₂}
    {p₁ : FormalMultilinearSeries ℂ ℂ H₁} {p₂ : FormalMultilinearSeries ℂ ℂ H₂}
    (hp₁ : HasFPowerSeriesOnBall γ₁ p₁ ω₀ (ENNReal.ofReal ρ))
    (hp₂ : HasFPowerSeriesOnBall γ₂ p₂ ω₀ (ENNReal.ofReal ρ))
    (hnorm : ∀ ω ∈ Metric.ball ω₀ ρ, ‖γ₁ ω‖ = ‖γ₂ ω‖) :
    ∀ z ∈ Metric.ball ω₀ ρ, ∀ w ∈ Metric.ball ω₀ ρ, ⟪γ₁ z, γ₁ w⟫_ℂ = ⟪γ₂ z, γ₂ w⟫_ℂ := by
  have heball : Metric.eball ω₀ (ENNReal.ofReal ρ) = Metric.ball ω₀ ρ := Metric.eball_ofReal
  have hγ₁ : DifferentiableOn ℂ γ₁ (Metric.ball ω₀ ρ) := by
    rw [← heball]; exact hp₁.analyticOnNhd.differentiableOn
  have hγ₂ : DifferentiableOn ℂ γ₂ (Metric.ball ω₀ ρ) := by
    rw [← heball]; exact hp₂.analyticOnNhd.differentiableOn
  exact inner_eq_of_differentiableOn_ball_of_norm_eq hγ₁ hγ₂ hnorm

private lemma contDiffAt_log_norm_sq_of_differentiableOn
    {U : Set ℂ} (hU : IsOpen U) {γ : ℂ → H} (hγ : DifferentiableOn ℂ γ U)
    {ω : ℂ} (hω : ω ∈ U) (hne : γ ω ≠ 0) :
    ContDiffAt ℝ 2 (fun z ↦ Real.log (‖γ z‖ ^ 2)) ω := by
  have hC : ContDiffAt ℂ 2 γ ω := (hγ.contDiffOn hU).contDiffAt (hU.mem_nhds hω)
  exact (Real.contDiffAt_log.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).comp ω
    ((hC.restrict_scalars ℝ).norm_sq ℂ)

/-- Harmonic gauge alignment on an open disk: if `γ₁ : ℂ → H₁` and `γ₂ : ℂ → H₂` are holomorphic
and nowhere vanishing on `Metric.ball ω₀ ρ` and satisfy
`∂_ω ∂_{\bar ω} log ‖γ₁(ω)‖² = ∂_ω ∂_{\bar ω} log ‖γ₂(ω)‖²` for every `ω ∈ Metric.ball ω₀ ρ`,
then there exists a holomorphic function `g : ℂ → ℂ` on `Metric.ball ω₀ ρ` such that
`‖Complex.exp (g ω) • γ₂ ω‖ = ‖γ₁ ω‖` on `Metric.ball ω₀ ρ`. -/
theorem exists_differentiableOn_ball_norm_exp_smul_eq
    {ω₀ : ℂ} {ρ : ℝ} {γ₁ : ℂ → H₁} {γ₂ : ℂ → H₂}
    (hγ₁ : DifferentiableOn ℂ γ₁ (Metric.ball ω₀ ρ))
    (hγ₂ : DifferentiableOn ℂ γ₂ (Metric.ball ω₀ ρ))
    (hne₁ : ∀ ω ∈ Metric.ball ω₀ ρ, γ₁ ω ≠ 0)
    (hne₂ : ∀ ω ∈ Metric.ball ω₀ ρ, γ₂ ω ≠ 0)
    (hlap : ∀ ω ∈ Metric.ball ω₀ ρ,
      Complex.planarWirtingerDeriv
          (Complex.planarWirtingerDerivBar (fun z ↦ (Real.log (‖γ₁ z‖ ^ 2) : ℂ))) ω =
        Complex.planarWirtingerDeriv
          (Complex.planarWirtingerDerivBar (fun z ↦ (Real.log (‖γ₂ z‖ ^ 2) : ℂ))) ω) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball ω₀ ρ) ∧
      ∀ ω ∈ Metric.ball ω₀ ρ, ‖Complex.exp (g ω) • γ₂ ω‖ = ‖γ₁ ω‖ := by
  let u₁ : ℂ → ℝ := fun z ↦ Real.log (‖γ₁ z‖ ^ 2)
  let u₂ : ℂ → ℝ := fun z ↦ Real.log (‖γ₂ z‖ ^ 2)
  let h : ℂ → ℝ := u₁ - u₂
  have hu₁_cd : ∀ ω ∈ Metric.ball ω₀ ρ, ContDiffAt ℝ 2 u₁ ω := fun ω hω ↦
    contDiffAt_log_norm_sq_of_differentiableOn Metric.isOpen_ball hγ₁ hω (hne₁ ω hω)
  have hu₂_cd : ∀ ω ∈ Metric.ball ω₀ ρ, ContDiffAt ℝ 2 u₂ ω := fun ω hω ↦
    contDiffAt_log_norm_sq_of_differentiableOn Metric.isOpen_ball hγ₂ hω (hne₂ ω hω)
  have hΔ_zero : ∀ ω ∈ Metric.ball ω₀ ρ, (Δ h) ω = 0 := by
    intro ω hω
    have hc₁ := hu₁_cd ω hω
    have hc₂ := hu₂_cd ω hω
    have hlevi_eq : TauCeti.leviForm u₁ ω 1 1 = TauCeti.leviForm u₂ ω 1 1 := by
      rw [← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hc₁,
        ← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hc₂]
      exact hlap ω hω
    have hlevi_h : TauCeti.leviForm h ω 1 1 = 0 := by
      have hc₂_neg : ContDiffAt ℝ 2 (-u₂) ω := hc₂.neg
      change TauCeti.leviForm (u₁ + -u₂) ω 1 1 = 0
      rw [TauCeti.leviForm_add hc₁ hc₂_neg, TauCeti.leviForm_neg,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.neg_apply,
        hlevi_eq, add_neg_cancel]
    have hre := congrArg Complex.re hlevi_h
    rw [TauCeti.re_leviForm_apply, Complex.zero_re] at hre
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hI : Complex.I • (1 : ℂ) = Complex.I := by simp
    rw [hI] at hre
    linarith
  have hharm : HarmonicOnNhd h (Metric.ball ω₀ ρ) := fun ω hω ↦
    ⟨(hu₁_cd ω hω).sub (hu₂_cd ω hω),
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hω) fun z hz ↦ hΔ_zero z hz⟩
  obtain ⟨F, hF_an, hF_re⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  refine ⟨fun z ↦ F z / 2, hF_an.differentiableOn.div_const 2, fun ω hω ↦ ?_⟩
  have hn₁ : 0 < ‖γ₁ ω‖ := norm_pos_iff.mpr (hne₁ ω hω)
  have hn₂ : 0 < ‖γ₂ ω‖ := norm_pos_iff.mpr (hne₂ ω hω)
  have hre_div : (F ω / 2).re = Real.log ‖γ₁ ω‖ - Real.log ‖γ₂ ω‖ := by
    have hFω : (F ω).re = Real.log (‖γ₁ ω‖ ^ 2) - Real.log (‖γ₂ ω‖ ^ 2) := hF_re hω
    rw [Complex.div_ofNat_re, hFω, Real.log_pow, Real.log_pow]
    ring
  rw [norm_smul, Complex.norm_exp, hre_div, Real.exp_sub, Real.exp_log hn₁, Real.exp_log hn₂,
    div_mul_cancel₀ _ hn₂.ne']

/-- Connected-domain totality of local eigensections: if `Ω ⊆ ℂ` is a connected open set,
`T ∈ B_1(Ω)`, and `γ` is a holomorphic eigensection of `T` on a nonempty open subset `U ⊆ Ω`, then
the topological closure of `Submodule.span ℂ (γ '' U)` equals `⊤`. -/
theorem IsHolomorphicEigensection.topologicalClosure_span_image_eq_top
    {Ω U : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {T : H →L[ℂ] H} (hT : IsCowenDouglas 1 Ω T)
    {γ : ℂ → H} (hγ : T.IsHolomorphicEigensection U γ)
    (hU_sub : U ⊆ Ω) (hU_ne : U.Nonempty) :
    (Submodule.span ℂ (γ '' U)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  let L : H →L[ℂ] ℂ := innerSL ℂ x
  have hL_U : ∀ z ∈ U, L (γ z) = 0 := fun z hz ↦ by
    have hmem : γ z ∈ Submodule.span ℂ (γ '' U) := Submodule.subset_span ⟨z, hz, rfl⟩
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hx (γ z) hmem)
  let S : Set ℂ := {ω : ℂ | ∀ᶠ z in 𝓝 ω,
    ∀ v ∈ LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H), L v = 0}
  have hU_S : U ⊆ S := fun ω hω ↦ by
    filter_upwards [hγ.isOpen.mem_nhds hω] with z hz v hv
    rw [← hγ.span_eq_ker hz, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [map_smul, hL_U z hz, smul_zero]
  obtain ⟨z₀, hz₀U⟩ := hU_ne
  have hcl_S : closure S ∩ Ω ⊆ S := by
    rintro ω₁ ⟨hω₁_cl, hω₁_Ω⟩
    obtain ⟨r, η, hr, _, hη⟩ :=
      IsCowenDouglas.exists_isHolomorphicEigensection_nhds hΩ_open hT hω₁_Ω
    obtain ⟨w₀, hw₀_ball, hw₀_S⟩ :=
      mem_closure_iff.mp hω₁_cl (Metric.ball ω₁ r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    have han : AnalyticOnNhd ℂ (fun z ↦ L (η z)) (Metric.ball ω₁ r) :=
      (L.differentiable.comp_differentiableOn hη.differentiableOn).analyticOnNhd Metric.isOpen_ball
    have hev : (fun z ↦ L (η z)) =ᶠ[𝓝 w₀] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw₀_ball, hw₀_S] with z hz_ball hz_ker
      exact hz_ker (η z) (hη.mem_ker hz_ball)
    have hzero_ball : Set.EqOn (fun z ↦ L (η z)) 0 (Metric.ball ω₁ r) :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball ω₁ r).isPreconnected hw₀_ball hev
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz v hv
    rw [← hη.span_eq_ker hz, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [map_smul, show L (η z) = 0 from hzero_ball hz, smul_zero]
  have hΩ_S : Ω ⊆ S :=
    hΩ_conn.isPreconnected.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨z₀, hU_sub hz₀U, hU_S hz₀U⟩ hcl_S
  have hiSup_le : (⨆ ω ∈ Ω,
      LinearMap.ker ((T - ω • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) ≤ L.ker :=
    iSup₂_le fun ω hω v hv ↦ (hΩ_S hω).self_of_nhds v hv
  have htop_le : (⊤ : Submodule ℂ H) ≤ L.ker := by
    rw [← hT.topologicalClosure_iSup_ker_eq_top,
      ← (isClosed_ker L).submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_mono hiSup_le
  have hx0 : L x = 0 := htop_le Submodule.mem_top
  exact inner_self_eq_zero.mp hx0

/-- Connected-domain density of local eigensections: if `Ω ⊆ ℂ` is a connected open set,
`T ∈ B_1(Ω)`, and `γ` is a holomorphic eigensection of `T` on a nonempty open subset `U ⊆ Ω`, then
`Submodule.span ℂ (γ '' U)` is dense in `H`. -/
theorem IsHolomorphicEigensection.dense_span_image
    {Ω U : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {T : H →L[ℂ] H} (hT : IsCowenDouglas 1 Ω T)
    {γ : ℂ → H} (hγ : T.IsHolomorphicEigensection U γ)
    (hU_sub : U ⊆ Ω) (hU_ne : U.Nonempty) :
    Dense (Submodule.span ℂ (γ '' U) : Set H) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (hγ.topologicalClosure_span_image_eq_top hΩ_open hΩ_conn hT hU_sub hU_ne)

/-- **Cowen–Douglas Rank-One Unitary Classification Theorem**: two operators `T₁ ∈ B_1(Ω)` and
`T₂ ∈ B_1(Ω)` on complete complex Hilbert spaces over a connected open set `Ω ⊆ ℂ` are unitarily
equivalent if and only if their Cowen–Douglas curvatures agree at every point of `Ω`. -/
theorem areUnitarilyEquivalent_iff_cowenDouglasCurvature_eq
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (hT₁ : IsCowenDouglas 1 Ω T₁) (hT₂ : IsCowenDouglas 1 Ω T₂) :
    T₁.AreUnitarilyEquivalent T₂ ↔
      ∀ ω ∈ Ω, T₁.cowenDouglasCurvature ω = T₂.cowenDouglasCurvature ω := by
  refine ⟨fun h ω _ ↦ h.cowenDouglasCurvature_eq ω, fun hcurv ↦ ?_⟩
  obtain ⟨ω₀, hω₀⟩ := hΩ_conn.nonempty
  obtain ⟨r₁, γ₁, hr₁, hsub₁, hγ₁⟩ :=
    IsCowenDouglas.exists_isHolomorphicEigensection_nhds hΩ_open hT₁ hω₀
  obtain ⟨r₂, γ₂, hr₂, hsub₂, hγ₂⟩ :=
    IsCowenDouglas.exists_isHolomorphicEigensection_nhds hΩ_open hT₂ hω₀
  set ρ : ℝ := min r₁ r₂
  have hρ : 0 < ρ := lt_min hr₁ hr₂
  set B : Set ℂ := Metric.ball ω₀ ρ
  have hB_sub₁ : B ⊆ Metric.ball ω₀ r₁ := Metric.ball_subset_ball (min_le_left r₁ r₂)
  have hB_sub₂ : B ⊆ Metric.ball ω₀ r₂ := Metric.ball_subset_ball (min_le_right r₁ r₂)
  have hB_subΩ : B ⊆ Ω := hB_sub₁.trans hsub₁
  have hB_ne : B.Nonempty := ⟨ω₀, Metric.mem_ball_self hρ⟩
  have hγ₁B : T₁.IsHolomorphicEigensection B γ₁ := hγ₁.mono Metric.isOpen_ball hB_sub₁
  have hγ₂B : T₂.IsHolomorphicEigensection B γ₂ := hγ₂.mono Metric.isOpen_ball hB_sub₂
  have hlap : ∀ ω ∈ B,
      Complex.planarWirtingerDeriv
          (Complex.planarWirtingerDerivBar (fun z ↦ (Real.log (‖γ₁ z‖ ^ 2) : ℂ))) ω =
        Complex.planarWirtingerDeriv
          (Complex.planarWirtingerDerivBar (fun z ↦ (Real.log (‖γ₂ z‖ ^ 2) : ℂ))) ω := by
    intro ω hω
    have hc₁ := contDiffAt_log_norm_sq_of_differentiableOn
      Metric.isOpen_ball hγ₁B.differentiableOn hω (hγ₁B.ne_zero hω)
    have hc₂ := contDiffAt_log_norm_sq_of_differentiableOn
      Metric.isOpen_ball hγ₂B.differentiableOn hω (hγ₂B.ne_zero hω)
    have hcurv_ω := hcurv ω (hB_subΩ hω)
    rw [cowenDouglasCurvature_eq_of_isHolomorphicEigensection hγ₁B hω,
      cowenDouglasCurvature_eq_of_isHolomorphicEigensection hγ₂B hω, neg_inj] at hcurv_ω
    rw [Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_re hc₁,
      Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_re hc₂, hcurv_ω]
  obtain ⟨g, hg_diff, hg_norm⟩ := exists_differentiableOn_ball_norm_exp_smul_eq
    hγ₁B.differentiableOn hγ₂B.differentiableOn
    (fun ω hω ↦ hγ₁B.ne_zero hω) (fun ω hω ↦ hγ₂B.ne_zero hω) hlap
  let γ₂' : ℂ → H₂ := fun z ↦ Complex.exp (g z) • γ₂ z
  have hγ₂' : T₂.IsHolomorphicEigensection B γ₂' :=
    hγ₂B.smul hg_diff.cexp (fun ω _ ↦ Complex.exp_ne_zero (g ω))
  have hgram_inner : ∀ z ∈ B, ∀ w ∈ B, ⟪γ₁ z, γ₁ w⟫_ℂ = ⟪γ₂' z, γ₂' w⟫_ℂ :=
    inner_eq_of_differentiableOn_ball_of_norm_eq hγ₁B.differentiableOn hγ₂'.differentiableOn
      (fun ω hω ↦ (hg_norm ω hω).symm)
  let L₁ : B → H₁ →L[ℂ] ℂ := fun α ↦ innerSL ℂ (γ₁ α.val)
  let Φ₂ : B → ℂ →L[ℂ] H₂ := fun α ↦ ContinuousLinearMap.toSpanSingleton ℂ (γ₂' α.val)
  have hcl₁ : (Submodule.span ℂ (γ₁ '' B)).topologicalClosure = ⊤ :=
    hγ₁B.topologicalClosure_span_image_eq_top hΩ_open hΩ_conn hT₁ hB_subΩ hB_ne
  have hcl₂ : (Submodule.span ℂ (γ₂' '' B)).topologicalClosure = ⊤ :=
    hγ₂'.topologicalClosure_span_image_eq_top hΩ_open hΩ_conn hT₂ hB_subΩ hB_ne
  have hL₁ : InnerProductSpace.IsNormCompatible L₁ :=
    (InnerProductSpace.isNormCompatible_iff L₁).mpr fun _ hx ↦
      eq_zero_of_inner_image_eq_zero hcl₁ fun z hz ↦ hx ⟨z, hz⟩
  have hΦ₂ : InnerProductSpace.IsDenseFeatureMap Φ₂ :=
    (InnerProductSpace.IsDenseFeatureMap.eq_zero_of_forall_adjoint_eq_zero Φ₂).mpr fun _ hy ↦
      eq_zero_of_inner_image_eq_zero hcl₂ fun z hz ↦ by
        simpa only [Φ₂, adjoint_toSpanSingleton, innerSL_apply_apply] using hy ⟨z, hz⟩
  have hgram : ∀ α β : B,
      (L₁ β).comp (InnerProductSpace.operatorReproducingKernel L₁ α) =
        (Φ₂ β).adjoint.comp (Φ₂ α) := by
    intro α β
    refine ContinuousLinearMap.ext_ring ?_
    rw [comp_apply, comp_apply, InnerProductSpace.operatorReproducingKernel_apply]
    change L₁ β ((innerSL ℂ (γ₁ α.val)).adjoint 1) =
      (ContinuousLinearMap.toSpanSingleton ℂ (γ₂' β.val)).adjoint (Φ₂ α 1)
    rw [adjoint_innerSL_apply, adjoint_toSpanSingleton]
    simp only [L₁, Φ₂, toSpanSingleton_apply, one_smul, innerSL_apply_apply]
    exact hgram_inner β.val β.property α.val α.property
  let U : H₁ ≃ₗᵢ[ℂ] H₂ := hL₁.featureEquiv Φ₂ hΦ₂ hgram
  have hU_map : ∀ z ∈ B, U (γ₁ z) = γ₂' z := by
    intro z hz
    let α : B := ⟨z, hz⟩
    have hker : InnerProductSpace.operatorReproducingKernel L₁ α 1 = γ₁ z := by
      rw [InnerProductSpace.operatorReproducingKernel_apply]
      change (innerSL ℂ (γ₁ α.val)).adjoint 1 = γ₁ z
      rw [adjoint_innerSL_apply, toSpanSingleton_apply, one_smul]
    have hfeat := hL₁.featureEquiv_operatorReproducingKernel Φ₂ hΦ₂ hgram α 1
    rw [hker] at hfeat
    simpa [U, Φ₂, α] using hfeat
  refine areUnitarilyEquivalent_iff.mpr ⟨U, ?_⟩
  let D_op : H₁ →L[ℂ] H₂ := (U : H₁ →L[ℂ] H₂) ∘L T₁ - T₂ ∘L (U : H₁ →L[ℂ] H₂)
  have hspan_le : Submodule.span ℂ (γ₁ '' B) ≤ D_op.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    change U (T₁ (γ₁ z)) - T₂ (U (γ₁ z)) = 0
    rw [hγ₁B.apply_eq_smul hz, map_smul, hU_map z hz, ← hγ₂'.apply_eq_smul hz, sub_self]
  have htop_le : (⊤ : Submodule ℂ H₁) ≤ D_op.ker := by
    rw [← hcl₁, ← (isClosed_ker D_op).submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_mono hspan_le
  ext x
  exact sub_eq_zero.mp (htop_le Submodule.mem_top : D_op x = 0)

end CompleteHilbert

/-! ### Unilateral shift curvature and non-equivalence witnesses -/

section ShiftWitnesses

private noncomputable abbrev ComplexL2 := lp (fun _ : ℕ ↦ ℂ) 2

/-- The canonical geometric-sequence eigensection `ω ↦ ∑' n : ℕ, ω ^ n • lp.single 2 n 1` of the
unilateral backward shift on `ℓ²(ℕ, ℂ)` over the open unit disk `Metric.ball 0 1`. -/
noncomputable def backwardShiftEigensection (ω : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑' n : ℕ, ω ^ n • lp.single 2 n (1 : ℂ)

theorem backwardShiftEigensection_def (ω : ℂ) :
    backwardShiftEigensection ω = ∑' n : ℕ, ω ^ n • lp.single 2 n (1 : ℂ) := rfl

private lemma summable_backwardShiftEigensection_term {ω : ℂ} (hω : ‖ω‖ < 1) :
    Summable (fun n : ℕ ↦ ω ^ n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg ω) hω) fun n ↦ ?_
  rw [norm_smul, norm_pow, lp.norm_single (by positivity), norm_one, mul_one]

@[simp, grind =]
theorem backwardShiftEigensection_apply {ω : ℂ} (hω : ‖ω‖ < 1) (k : ℕ) :
    backwardShiftEigensection ω k = ω ^ k := by
  let ev : ComplexL2 →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun x ↦ x k
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
    1 (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by positivity) x k)
  have hs := ((summable_backwardShiftEigensection_term hω).hasSum).map ev ev.continuous
  have hterm : (⇑ev ∘ fun n : ℕ ↦ ω ^ n • lp.single 2 n (1 : ℂ)) =
      fun n : ℕ ↦ if n = k then ω ^ k else 0 := by
    ext n
    change (ω ^ n • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) k = _
    rw [FunLike.coe_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk, Ne.symm hnk]
  rw [hterm] at hs
  exact hs.unique (hasSum_ite_eq k (ω ^ k))

private lemma hasFPowerSeriesOnBall_backwardShiftEigensection :
    HasFPowerSeriesOnBall backwardShiftEigensection
      (fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))) 0 1 := by
  let p : FormalMultilinearSeries ℂ ℂ ComplexL2 :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (lp.single 2 n (1 : ℂ))
  have hrad : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    simp [p, ContinuousMultilinearMap.norm_mkPiRing]
  refine
    { r_le := by simpa using hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ ?_ }
  rw [Metric.mem_eball, edist_zero_right, ← ENNReal.coe_one, eNorm_lt_coe] at hy
  have hy' : ‖y‖ < 1 := hy
  rw [zero_add]
  exact (summable_backwardShiftEigensection_term hy').hasSum.congr_fun fun n ↦ by
    simp [ContinuousMultilinearMap.mkPiRing_apply]

/-- `backwardShiftEigensection` is a global holomorphic eigensection of `backwardShift` on the open
unit disk `Metric.ball 0 1`. -/
theorem isHolomorphicEigensection_backwardShiftEigensection :
    backwardShift.IsHolomorphicEigensection (Metric.ball 0 1) backwardShiftEigensection := by
  have hdiff : DifferentiableOn ℂ backwardShiftEigensection (Metric.ball 0 1) := by
    have han := hasFPowerSeriesOnBall_backwardShiftEigensection.analyticOnNhd
    rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by simp, Metric.eball_coe] at han
    simpa using han.differentiableOn
  refine isHolomorphicEigensection_iff.mpr ⟨Metric.isOpen_ball, hdiff, fun ω hω ↦ ?_⟩
  have hω' : ‖ω‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hω
  have hne : backwardShiftEigensection ω ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun x : ComplexL2 ↦ x 0) h0
    simp [backwardShiftEigensection_apply hω' 0] at hval
  have hmem_ker : backwardShiftEigensection ω ∈
      LinearMap.ker ((backwardShift - ω • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
        ComplexL2 →ₗ[ℂ] ComplexL2) := by
    rw [LinearMap.mem_ker]
    ext n
    change (backwardShift (backwardShiftEigensection ω) - ω • backwardShiftEigensection ω) n = 0
    rw [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      backwardShift_apply, backwardShiftEigensection_apply hω' (n + 1),
      backwardShiftEigensection_apply hω' n, pow_succ', sub_self]
  have _ : FiniteDimensional ℂ
      (LinearMap.ker ((backwardShift - ω • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
        ComplexL2 →ₗ[ℂ] ComplexL2)) :=
    isCowenDouglas_backwardShift.finiteDimensional_ker hω
  exact ⟨hne, Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem_ker)
    (by rw [finrank_span_singleton hne, isCowenDouglas_backwardShift.finrank_ker_eq hω])⟩

/-- Squared `ℓ²`-norm of `backwardShiftEigensection ω` on the open unit disk:
`‖backwardShiftEigensection ω‖ ^ 2 = (1 - ‖ω‖ ^ 2)⁻¹`. -/
theorem norm_backwardShiftEigensection_sq {ω : ℂ} (hω : ω ∈ Metric.ball (0 : ℂ) 1) :
    ‖backwardShiftEigensection ω‖ ^ 2 = (1 - ‖ω‖ ^ 2)⁻¹ := by
  have hω' : ‖ω‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hω
  have hsq_lt : ‖ω‖ ^ 2 < 1 := by nlinarith [norm_nonneg ω]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hlp := lp.norm_rpow_eq_tsum hp (backwardShiftEigensection ω)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hlp]
  have hterm : (fun n : ℕ ↦ ‖backwardShiftEigensection ω n‖ ^ 2) =
      fun n : ℕ ↦ (‖ω‖ ^ 2) ^ n := by
    ext n
    rw [backwardShiftEigensection_apply hω' n, norm_pow, ← pow_mul, mul_comm, pow_mul]
  rw [hterm, tsum_geometric_of_lt_one (sq_nonneg ‖ω‖) hsq_lt]

/-- Exact Cowen–Douglas curvature of the unilateral backward shift on the open unit disk:
for every `ω ∈ Metric.ball (0 : ℂ) 1`,
`backwardShift.cowenDouglasCurvature ω = -((1 - ‖ω‖ ^ 2) ^ 2)⁻¹`. -/
theorem cowenDouglasCurvature_backwardShift {ω : ℂ} (hω : ω ∈ Metric.ball (0 : ℂ) 1) :
    backwardShift.cowenDouglasCurvature ω = -((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ := by
  have hω' : ‖ω‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hω
  rw [cowenDouglasCurvature_eq_of_isHolomorphicEigensection
    isHolomorphicEigensection_backwardShiftEigensection hω]
  let u₁ : ℂ → ℝ := fun z ↦ Real.log (‖backwardShiftEigensection z‖ ^ 2)
  let u₂ : ℂ → ℝ := fun z ↦ Real.log (1 - ‖z‖ ^ 2)
  have hev : u₁ =ᶠ[𝓝 ω] -u₂ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hω] with z hz
    change Real.log (‖backwardShiftEigensection z‖ ^ 2) = -Real.log (1 - ‖z‖ ^ 2)
    rw [norm_backwardShiftEigensection_sq hz, Real.log_inv]
  have hu₂_cd : ContDiffAt ℝ 2 u₂ ω := by
    have hpos : 1 - ‖ω‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ω]
    have hg : ContDiffAt ℝ 2 (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) ω :=
      contDiffAt_const.sub ((contDiffAt_id (𝕜 := ℝ) (x := ω)).norm_sq ℂ)
    exact (Real.contDiffAt_log.mpr hpos).comp ω hg
  have hu₁_cd : ContDiffAt ℝ 2 u₁ ω :=
    (hu₂_cd.neg : ContDiffAt ℝ 2 (-u₂) ω).congr_of_eventuallyEq hev
  have hwirt : Complex.planarWirtingerDeriv
      (Complex.planarWirtingerDerivBar (fun z ↦ (u₁ z : ℂ))) ω =
      ((1 / (1 - ‖ω‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₁_cd,
      TauCeti.leviForm_congr_of_eventuallyEq hev, TauCeti.leviForm_neg,
      LinearMap.neg_apply, LinearMap.neg_apply,
      ← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₂_cd]
    have hsub := Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_sub_norm_sq
      Metric.isOpen_ball differentiableOn_id hω (by simpa using hω')
    dsimp only [id] at hsub
    rw [hsub, deriv_id ω, norm_one, one_pow]
    push_cast
    ring
  change -(Complex.planarWirtingerDeriv
    (Complex.planarWirtingerDerivBar (fun z ↦ (u₁ z : ℂ))) ω).re = _
  rw [hwirt, Complex.ofReal_re, one_div]

private lemma smul_backwardShift_sub_smul {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    c • backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2) =
      c • (backwardShift - (z / c) • (1 : ComplexL2 →L[ℂ] ComplexL2)) := by
  ext x n
  simp only [sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
  field_simp [hc]

/-- For every scalar `c : ℂ` with `1 ≤ ‖c‖`, the scaled backward shift `c • backwardShift` belongs
to `B_1(Metric.ball 0 1)`. -/
theorem isCowenDouglas_smul_backwardShift {c : ℂ} (hc : 1 ≤ ‖c‖) :
    IsCowenDouglas 1 (Metric.ball 0 1) (c • backwardShift) := by
  have hc_pos : 0 < ‖c‖ := zero_lt_one.trans_le hc
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hdiv_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, z / c ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc ‖z / c‖ = ‖z‖ / ‖c‖ := norm_div z c
      _ ≤ ‖z‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg z) zero_lt_one hc
      _ < 1 := by simpa using hz
  set Tc : ComplexL2 →L[ℂ] ComplexL2 := c • backwardShift
  have hker_eq : ∀ z : ℂ,
      LinearMap.ker ((Tc - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
        ComplexL2 →ₗ[ℂ] ComplexL2) =
      LinearMap.ker ((backwardShift - (z / c) • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
        ComplexL2 →ₗ[ℂ] ComplexL2) := by
    intro z
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change (c • backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) x = 0 ↔
      (backwardShift - (z / c) • (1 : ComplexL2 →L[ℂ] ComplexL2)) x = 0
    rw [smul_backwardShift_sub_smul hc_ne z, smul_apply, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc_ne, fun h ↦ Or.inr h⟩
  rw [isCowenDouglas_iff_of_pos zero_lt_one]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [hker_eq z]
    exact isCowenDouglas_backwardShift.rank_ker_eq (hdiv_mem z hz)
  · set U : Set ℂ := Metric.ball (0 : ℂ) (‖c‖⁻¹)
    have hU_sub : U ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball (inv_le_one_of_one_le₀ hc)
    have hU_ne : U.Nonempty := ⟨0, Metric.mem_ball_self (inv_pos.mpr hc_pos)⟩
    have hγU : backwardShift.IsHolomorphicEigensection U backwardShiftEigensection :=
      isHolomorphicEigensection_backwardShiftEigensection.mono Metric.isOpen_ball hU_sub
    have hclU : (Submodule.span ℂ (backwardShiftEigensection '' U)).topologicalClosure = ⊤ :=
      hγU.topologicalClosure_span_image_eq_top Metric.isOpen_ball
        ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩
        isCowenDouglas_backwardShift hU_sub hU_ne
    have hspan_le : Submodule.span ℂ (backwardShiftEigensection '' U) ≤
        ⨆ z ∈ Metric.ball (0 : ℂ) 1,
          LinearMap.ker ((Tc - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
            ComplexL2 →ₗ[ℂ] ComplexL2) := by
      rw [Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      have hcw : c * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢
        rw [norm_mul]
        calc ‖c‖ * ‖w‖ < ‖c‖ * ‖c‖⁻¹ := mul_lt_mul_of_pos_left hw hc_pos
          _ = 1 := mul_inv_cancel₀ hc_pos.ne'
      refine Submodule.mem_iSup_of_mem (c * w) (Submodule.mem_iSup_of_mem hcw ?_)
      rw [hker_eq (c * w), mul_div_cancel_left₀ w hc_ne]
      exact isHolomorphicEigensection_backwardShiftEigensection.mem_ker (hU_sub hw)
    exact top_unique (hclU ▸ Submodule.topologicalClosure_mono hspan_le)
  · intro z hz
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := isCowenDouglas_backwardShift.surjective_sub_smul (hdiv_mem z hz) (c⁻¹ • y)
    refine ⟨x, ?_⟩
    change (c • backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) x = y
    rw [smul_backwardShift_sub_smul hc_ne z, smul_apply, hx, smul_inv_smul₀ hc_ne]

/-- Exact Cowen–Douglas curvature of the scaled backward shift `c • backwardShift` (`1 ≤ ‖c‖`) on
the open unit disk `Metric.ball 0 1`:
`(c • backwardShift).cowenDouglasCurvature ω = -‖c‖ ^ 2 / (‖c‖ ^ 2 - ‖ω‖ ^ 2) ^ 2`. -/
theorem cowenDouglasCurvature_smul_backwardShift {c : ℂ} (hc : 1 ≤ ‖c‖)
    {ω : ℂ} (hω : ω ∈ Metric.ball (0 : ℂ) 1) :
    (c • backwardShift).cowenDouglasCurvature ω = -‖c‖ ^ 2 / (‖c‖ ^ 2 - ‖ω‖ ^ 2) ^ 2 := by
  have hc_pos : 0 < ‖c‖ := zero_lt_one.trans_le hc
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hmap : Set.MapsTo (fun z : ℂ ↦ z / c) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc ‖z / c‖ = ‖z‖ / ‖c‖ := norm_div z c
      _ ≤ ‖z‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg z) zero_lt_one hc
      _ < 1 := by simpa using hz
  let γc : ℂ → ComplexL2 := fun z ↦ backwardShiftEigensection (z / c)
  have hγc : (c • backwardShift).IsHolomorphicEigensection (Metric.ball 0 1) γc := by
    refine isHolomorphicEigensection_iff.mpr ⟨Metric.isOpen_ball,
      isHolomorphicEigensection_backwardShiftEigensection.differentiableOn.comp
        (differentiableOn_id.div_const c) hmap, fun z hz ↦ ?_⟩
    have hzc := hmap hz
    refine ⟨isHolomorphicEigensection_backwardShiftEigensection.ne_zero hzc, ?_⟩
    rw [isHolomorphicEigensection_backwardShiftEigensection.span_eq_ker hzc]
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change (backwardShift - (z / c) • (1 : ComplexL2 →L[ℂ] ComplexL2)) x = 0 ↔
      (c • backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) x = 0
    rw [smul_backwardShift_sub_smul hc_ne z, smul_apply, smul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hc_ne⟩
  rw [cowenDouglasCurvature_eq_of_isHolomorphicEigensection hγc hω]
  let φ : ℂ → ℂ := fun z ↦ z / c
  let u₁ : ℂ → ℝ := fun z ↦ Real.log (‖γc z‖ ^ 2)
  let u₂ : ℂ → ℝ := fun z ↦ Real.log (1 - ‖φ z‖ ^ 2)
  have hev : u₁ =ᶠ[𝓝 ω] -u₂ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hω] with z hz
    change Real.log (‖backwardShiftEigensection (z / c)‖ ^ 2) = -Real.log (1 - ‖z / c‖ ^ 2)
    rw [norm_backwardShiftEigensection_sq (hmap hz), Real.log_inv]
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) := differentiableOn_id.div_const c
  have hφ_lt : ‖φ ω‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hmap hω
  have hu₂_cd : ContDiffAt ℝ 2 u₂ ω := by
    have hpos : 1 - ‖φ ω‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (φ ω)]
    have hφC : ContDiffAt ℂ 2 φ ω :=
      (hφ_diff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hω)
    exact (Real.contDiffAt_log.mpr hpos).comp ω
      (contDiffAt_const.sub ((hφC.restrict_scalars ℝ).norm_sq ℂ))
  have hu₁_cd : ContDiffAt ℝ 2 u₁ ω :=
    (hu₂_cd.neg : ContDiffAt ℝ 2 (-u₂) ω).congr_of_eventuallyEq hev
  have hderiv_φ : deriv φ ω = c⁻¹ := by
    have hd : HasDerivAt φ (1 / c) ω := (hasDerivAt_id ω).div_const c
    rw [hd.deriv, one_div]
  have hwirt : Complex.planarWirtingerDeriv
      (Complex.planarWirtingerDerivBar (fun z ↦ (u₁ z : ℂ))) ω =
      ((‖deriv φ ω‖ ^ 2 / (1 - ‖φ ω‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₁_cd,
      TauCeti.leviForm_congr_of_eventuallyEq hev, TauCeti.leviForm_neg,
      LinearMap.neg_apply, LinearMap.neg_apply,
      ← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₂_cd,
      Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_sub_norm_sq
        Metric.isOpen_ball hφ_diff hω hφ_lt]
    push_cast
    ring
  change -(Complex.planarWirtingerDeriv
    (Complex.planarWirtingerDerivBar (fun z ↦ (u₁ z : ℂ))) ω).re = _
  rw [hwirt, Complex.ofReal_re, hderiv_φ, norm_inv]
  have hφ_norm : ‖φ ω‖ = ‖ω‖ / ‖c‖ := norm_div ω c
  have hω_lt : ‖ω‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hω
  have hsub_ne : ‖c‖ ^ 2 - ‖ω‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg c, norm_nonneg ω]
  rw [hφ_norm]
  field_simp [hc_pos.ne', hsub_ne]

/-- Unimodular phase invariance of `backwardShift` via rank-one curvature classification: whenever
`‖c‖ = 1`, `c • backwardShift` is unitarily equivalent to `backwardShift`. -/
theorem areUnitarilyEquivalent_smul_backwardShift_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    (c • backwardShift).AreUnitarilyEquivalent backwardShift := by
  refine (areUnitarilyEquivalent_iff_cowenDouglasCurvature_eq Metric.isOpen_ball
    ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩
    (isCowenDouglas_smul_backwardShift hc.ge) isCowenDouglas_backwardShift).mpr ?_
  intro ω hω
  rw [cowenDouglasCurvature_smul_backwardShift hc.ge hω,
    cowenDouglasCurvature_backwardShift hω, hc, one_pow]
  ring

/-- Strict curvature separation of scaled backward shifts: whenever `1 < ‖c‖`, `backwardShift` and
`c • backwardShift` both belong to `B_1(Metric.ball 0 1)` yet are not unitarily equivalent. -/
theorem not_areUnitarilyEquivalent_backwardShift_smul_of_one_lt_norm {c : ℂ} (hc : 1 < ‖c‖) :
    ¬ backwardShift.AreUnitarilyEquivalent (c • backwardShift) := by
  intro heq
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hcurv := heq.cowenDouglasCurvature_eq 0
  rw [cowenDouglasCurvature_backwardShift h0,
    cowenDouglasCurvature_smul_backwardShift hc.le h0, norm_zero] at hcurv
  norm_num at hcurv
  have hc_sq : 1 < ‖c‖ ^ 2 := by nlinarith
  have h1 : ‖c‖ ^ 2 = 1 := by
    field_simp [show ‖c‖ ^ 2 ≠ 0 by positivity] at hcurv
    nlinarith
  linarith

/-- Concrete witness: `((2 : ℂ) • backwardShift)` belongs to `B_1(Metric.ball 0 1)`. -/
theorem isCowenDouglas_two_smul_backwardShift :
    IsCowenDouglas 1 (Metric.ball 0 1) ((2 : ℂ) • backwardShift) :=
  isCowenDouglas_smul_backwardShift (by norm_num)

/-- Concrete non-equivalence witness in `B_1(Metric.ball 0 1)`: `backwardShift` and
`((2 : ℂ) • backwardShift)` are not unitarily equivalent. -/
theorem not_areUnitarilyEquivalent_backwardShift_two_smul :
    ¬ backwardShift.AreUnitarilyEquivalent ((2 : ℂ) • backwardShift) :=
  not_areUnitarilyEquivalent_backwardShift_smul_of_one_lt_norm (by norm_num)

/-- The unilateral forward shift does not belong to `B_1(Metric.ball 0 1)`. -/
theorem not_isCowenDouglas_forwardShift :
    ¬ IsCowenDouglas 1 (Metric.ball 0 1) forwardShift := by
  intro hS
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hker_bot : LinearMap.ker
      ((forwardShift - (0 : ℂ) • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
        ComplexL2 →ₗ[ℂ] ComplexL2) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hfx : forwardShift x = 0 := by simpa using hx
    have hnorm0 : ‖x‖ = 0 := by rw [← norm_forwardShift_apply x, hfx, norm_zero]
    exact norm_eq_zero.mp hnorm0
  have hrank := hS.rank_ker_eq h0
  rw [hker_bot, rank_bot, Nat.cast_one] at hrank
  exact zero_ne_one hrank

/-- The unilateral forward and backward shifts on `ℓ²(ℕ, ℂ)` are not unitarily equivalent. -/
theorem not_areUnitarilyEquivalent_forwardShift_backwardShift :
    ¬ forwardShift.AreUnitarilyEquivalent backwardShift :=
  fun h ↦ not_isCowenDouglas_forwardShift (h.isCowenDouglas_iff.mpr isCowenDouglas_backwardShift)

end ShiftWitnesses

end ContinuousLinearMap
