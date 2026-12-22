module

public import PaperLib.Analysis.WaveletMRA.MallatWavelet
public import PaperLib.Analysis.Fourier.PaleyWienerEntire

/-!
# Generalized Meyer Wavelets from Continuous Cutoff Functions

Given a bandwidth overlap parameter $a \in (0, \pi / 3)$ and a continuous cutoff function
$\theta : \mathbb{R} \to \mathbb{R}$ satisfying $\theta(x) = 0$ for $x \le -a$,
$\theta(x) = \pi / 2$ for $x \ge a$, and $\theta(-x) + \theta(x) = \pi / 2$ for all
$x \in \mathbb{R}$, this module constructs the generalized Meyer scaling profile
$b_a(\xi) = \cos(\theta(|\xi| - \pi))$ and wavelet profile
$b_{\mathrm{w}}(\xi) = \sin(\theta(|\xi| - \pi))\,b_a(\xi / 2)$, proves the $2\pi$-periodic
spectral partition of unity $\sum_{k \in \mathbb{Z}} b_a(\xi + 2\pi k)^2 = 1$, constructs the
generalized Meyer scaling function $\varphi \in L^2(\mathbb{R}, \mathbb{C})$ and complex dyadic
MRA $(V_k)_{k \in \mathbb{Z}}$ sandwiched between band-limited subspaces
$B_{2^k(\pi - a)}(\mathbb{R}) \subseteq V_k \subseteq B_{2^k(\pi + a)}(\mathbb{R})$, identifies
the low-pass filter $m_0$, and derives the generalized Meyer mother wavelet $\psi$ and orthonormal
wavelet Hilbert basis $\{\psi_{k, n}\}_{(k, n) \in \mathbb{Z}^2}$ of $L^2(\mathbb{R}, \mathbb{C})$
together with its normalized angular-frequency Fourier formulas.

## Main declarations

* `MeasureTheory.IsGeneralizedMeyerCutoff`, `MeasureTheory.sinRampCutoff`,
  `MeasureTheory.isGeneralizedMeyerCutoff_sinRampCutoff`,
  `MeasureTheory.exists_isGeneralizedMeyerCutoff`,
  `MeasureTheory.not_isGeneralizedMeyerCutoff_of_nonpos`,
  `MeasureTheory.not_isGeneralizedMeyerCutoff_of_pi_div_three_le`
* `MeasureTheory.generalizedMeyerScalingProfile`,
  `MeasureTheory.spectralPeriodization_generalizedMeyerScalingProfile_eq_one`,
  `MeasureTheory.generalizedMeyerScalingLp`,
  `MeasureTheory.bochnerPlancherelEquiv_generalizedMeyerScalingLp`,
  `MeasureTheory.coeFn_generalizedMeyerScalingLp`,
  `MeasureTheory.orthonormal_translateLp_generalizedMeyerScalingLp`
* `MeasureTheory.generalizedMeyerSubspace`,
  `MeasureTheory.bandLimitedSubspace_le_generalizedMeyerSubspace`,
  `MeasureTheory.generalizedMeyerSubspace_le_bandLimitedSubspace`,
  `MeasureTheory.generalizedMeyerMRA`
* `MeasureTheory.generalizedMeyerLowPassFilter`,
  `MeasureTheory.mraLowPassFilter_generalizedMeyerMRA_ae_eq`,
  `MeasureTheory.generalizedMeyerWaveletProfile`,
  `MeasureTheory.generalizedMeyerWaveletProfile_support`
* `MeasureTheory.generalizedMeyerMotherWavelet`,
  `MeasureTheory.generalizedMeyerWaveletHilbertBasis`,
  `MeasureTheory.bochnerPlancherelEquiv_generalizedMeyerMotherWavelet`,
  `MeasureTheory.generalizedMeyerMotherFun`,
  `MeasureTheory.coeFn_generalizedMeyerMotherWavelet`,
  `MeasureTheory.generalizedMeyerMotherFun_eq_angularFourierScaled`,
  `MeasureTheory.generalizedMeyerMotherFun_im_eq_zero`,
  `MeasureTheory.angularFourierScaled_generalizedMeyerMotherFun`,
  `MeasureTheory.angularInvFourier_generalizedMeyerMotherFun`

## References

* Nenad Teofanov, Filip Tomić, Stefan Tutić, *Band-limited wavelets beyond Gevrey regularity*,
  arXiv:2402.16426 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Generalized Meyer cutoff functions and witnesses -/

section Cutoff

/-- A continuous **generalized Meyer cutoff** with bandwidth overlap parameter `a : ℝ` satisfies
`0 < a < π / 3`, vanishes on `(-∞, -a]`, equals `π / 2` on `[a, ∞)`, and satisfies the symmetry
relation `θ (-x) + θ x = π / 2` for all `x : ℝ`. -/
def IsGeneralizedMeyerCutoff (a : ℝ) (θ : ℝ → ℝ) : Prop :=
  0 < a ∧ a < Real.pi / 3 ∧ Continuous θ ∧ (∀ x ≤ -a, θ x = 0) ∧
    (∀ x ≥ a, θ x = Real.pi / 2) ∧ ∀ x, θ (-x) + θ x = Real.pi / 2

/-- Definitional unfolding of `IsGeneralizedMeyerCutoff`. -/
theorem isGeneralizedMeyerCutoff_def (a : ℝ) (θ : ℝ → ℝ) :
    IsGeneralizedMeyerCutoff a θ =
      (0 < a ∧ a < Real.pi / 3 ∧ Continuous θ ∧ (∀ x ≤ -a, θ x = 0) ∧
        (∀ x ≥ a, θ x = Real.pi / 2) ∧ ∀ x, θ (-x) + θ x = Real.pi / 2) := by rfl

/-- Characterization of `IsGeneralizedMeyerCutoff`. -/
@[simp, grind =]
theorem isGeneralizedMeyerCutoff_iff (a : ℝ) (θ : ℝ → ℝ) :
    IsGeneralizedMeyerCutoff a θ ↔
      0 < a ∧ a < Real.pi / 3 ∧ Continuous θ ∧ (∀ x ≤ -a, θ x = 0) ∧
        (∀ x ≥ a, θ x = Real.pi / 2) ∧ ∀ x, θ (-x) + θ x = Real.pi / 2 :=
  Iff.rfl

namespace IsGeneralizedMeyerCutoff

variable {a : ℝ} {θ : ℝ → ℝ}

/-- Positivity of the overlap parameter `a`. -/
theorem pos (hθ : IsGeneralizedMeyerCutoff a θ) : 0 < a := hθ.1

/-- Strict upper bound `a < π / 3` on the overlap parameter. -/
theorem lt_pi_div_three (hθ : IsGeneralizedMeyerCutoff a θ) : a < Real.pi / 3 := hθ.2.1

/-- Continuity of the cutoff function `θ`. -/
theorem continuous (hθ : IsGeneralizedMeyerCutoff a θ) : Continuous θ := hθ.2.2.1

/-- Vanishing of `θ` on `(-∞, -a]`. -/
theorem eq_zero_of_le (hθ : IsGeneralizedMeyerCutoff a θ) {x : ℝ} (hx : x ≤ -a) : θ x = 0 :=
  hθ.2.2.2.1 x hx

/-- Plateau value `π / 2` of `θ` on `[a, ∞)`. -/
theorem eq_pi_div_two_of_ge (hθ : IsGeneralizedMeyerCutoff a θ) {x : ℝ} (hx : a ≤ x) :
    θ x = Real.pi / 2 := hθ.2.2.2.2.1 x hx

/-- Symmetry identity `θ (-x) + θ x = π / 2`. -/
theorem add_neg (hθ : IsGeneralizedMeyerCutoff a θ) (x : ℝ) : θ (-x) + θ x = Real.pi / 2 :=
  hθ.2.2.2.2.2 x

/-- The overlap condition implies `3 * a < π`. -/
theorem three_mul_lt_pi (hθ : IsGeneralizedMeyerCutoff a θ) : 3 * a < Real.pi := by
  linarith [hθ.lt_pi_div_three]

/-- Positivity of `π - a`. -/
theorem pi_sub_pos (hθ : IsGeneralizedMeyerCutoff a θ) : 0 < Real.pi - a := by
  linarith [hθ.pos, hθ.three_mul_lt_pi]

/-- Strict separation `π + a < 2 * (π - a)` ensuring dyadic nesting of Meyer subspaces. -/
theorem pi_add_lt_two_mul_pi_sub (hθ : IsGeneralizedMeyerCutoff a θ) :
    Real.pi + a < 2 * (Real.pi - a) := by linarith [hθ.three_mul_lt_pi]

/-- Bound `2 * a < π - a` derived from `a < π / 3`. -/
theorem two_mul_lt_pi_sub (hθ : IsGeneralizedMeyerCutoff a θ) : 2 * a < Real.pi - a := by
  linarith [hθ.three_mul_lt_pi]

end IsGeneralizedMeyerCutoff

/-- Explicit continuous sinusoidal ramp cutoff on `[-a, a]`:
`x ↦ (π / 4) * (1 + sin ((π / 2) * max (-1) (min 1 (x / a))))`. -/
def sinRampCutoff (a x : ℝ) : ℝ :=
  (Real.pi / 4) * (1 + Real.sin ((Real.pi / 2) * max (-1) (min 1 (x / a))))

/-- Definitional unfolding of `sinRampCutoff`. -/
theorem sinRampCutoff_def (a x : ℝ) :
    sinRampCutoff a x =
      (Real.pi / 4) * (1 + Real.sin ((Real.pi / 2) * max (-1) (min 1 (x / a)))) := by rfl

/-- Evaluation formula for `sinRampCutoff`. -/
@[simp, grind =]
theorem sinRampCutoff_apply (a x : ℝ) :
    sinRampCutoff a x =
      (Real.pi / 4) * (1 + Real.sin ((Real.pi / 2) * max (-1) (min 1 (x / a)))) := by rfl

/-- Continuity of `sinRampCutoff a` on `ℝ`. -/
theorem continuous_sinRampCutoff (a : ℝ) : Continuous (sinRampCutoff a) :=
  (continuous_const.mul (continuous_const.add (Real.continuous_sin.comp
    (continuous_const.mul (continuous_const.max (continuous_const.min
      (continuous_id.div_const a))))))).congr fun x ↦ (sinRampCutoff_apply a x).symm

private lemma max_neg_one_min_one_neg (t : ℝ) :
    max (-1) (min 1 (-t)) = -max (-1) (min 1 t) := by
  simp only [max_def, min_def]; split_ifs <;> linarith

/-- `sinRampCutoff a` satisfies `IsGeneralizedMeyerCutoff a` for any `0 < a < π / 3`. -/
theorem isGeneralizedMeyerCutoff_sinRampCutoff {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi / 3) :
    IsGeneralizedMeyerCutoff a (sinRampCutoff a) := by
  refine ⟨ha0, ha1, continuous_sinRampCutoff a, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hdiv : x / a ≤ -1 := (div_le_iff₀ ha0).mpr (by linarith)
    rw [sinRampCutoff_apply, min_eq_right (by linarith), max_eq_left hdiv, mul_neg_one,
      Real.sin_neg, Real.sin_pi_div_two]
    ring
  · have hdiv : 1 ≤ x / a := (one_le_div₀ ha0).mpr hx
    rw [sinRampCutoff_apply, min_eq_left hdiv, max_eq_right (by norm_num), mul_one,
      Real.sin_pi_div_two]
    ring
  · rw [sinRampCutoff_apply, sinRampCutoff_apply, neg_div, max_neg_one_min_one_neg, mul_neg,
      Real.sin_neg]
    ring

/-- Positive existence witness for `IsGeneralizedMeyerCutoff`. -/
theorem exists_isGeneralizedMeyerCutoff : ∃ a θ, IsGeneralizedMeyerCutoff a θ :=
  ⟨Real.pi / 4, sinRampCutoff (Real.pi / 4),
    isGeneralizedMeyerCutoff_sinRampCutoff (by positivity) (by linarith [Real.pi_pos])⟩

/-- Negative boundary witness: no cutoff satisfies `IsGeneralizedMeyerCutoff` when `a ≤ 0`. -/
theorem not_isGeneralizedMeyerCutoff_of_nonpos {a : ℝ} (ha : a ≤ 0) (θ : ℝ → ℝ) :
    ¬ IsGeneralizedMeyerCutoff a θ := fun h ↦ not_lt_of_ge ha h.pos

/-- Negative boundary witness: no cutoff satisfies `IsGeneralizedMeyerCutoff` when `π / 3 ≤ a`. -/
theorem not_isGeneralizedMeyerCutoff_of_pi_div_three_le {a : ℝ} (ha : Real.pi / 3 ≤ a)
    (θ : ℝ → ℝ) : ¬ IsGeneralizedMeyerCutoff a θ := fun h ↦ not_lt_of_ge ha h.lt_pi_div_three

end Cutoff

/-! ### 2. Generalized Meyer scaling profile and spectral partition of unity -/

section ScalingProfile

/-- The real-valued generalized Meyer frequency-domain scaling profile
`b_a(ξ) = cos (θ (|ξ| - π))` for `|ξ| ≤ π + a` and `0` for `|ξ| > π + a`. -/
def generalizedMeyerScalingProfile (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if |ξ| ≤ Real.pi + a then Real.cos (θ (|ξ| - Real.pi)) else 0

/-- Definitional unfolding of `generalizedMeyerScalingProfile`. -/
theorem generalizedMeyerScalingProfile_def (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    generalizedMeyerScalingProfile a θ ξ =
      if |ξ| ≤ Real.pi + a then Real.cos (θ (|ξ| - Real.pi)) else 0 := by rfl

/-- Evaluation formula for `generalizedMeyerScalingProfile`. -/
@[simp, grind =]
theorem generalizedMeyerScalingProfile_apply (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    generalizedMeyerScalingProfile a θ ξ =
      if |ξ| ≤ Real.pi + a then Real.cos (θ (|ξ| - Real.pi)) else 0 := by rfl

/-- Evenness of `generalizedMeyerScalingProfile a θ`. -/
theorem generalizedMeyerScalingProfile_even (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    generalizedMeyerScalingProfile a θ (-ξ) = generalizedMeyerScalingProfile a θ ξ := by
  simp only [generalizedMeyerScalingProfile_apply, abs_neg]

/-- Under `IsGeneralizedMeyerCutoff a θ`, `generalizedMeyerScalingProfile a θ ξ` equals
`cos (θ (|ξ| - π))` everywhere on `ℝ`. -/
theorem generalizedMeyerScalingProfile_eq_cos {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (ξ : ℝ) :
    generalizedMeyerScalingProfile a θ ξ = Real.cos (θ (|ξ| - Real.pi)) := by
  rw [generalizedMeyerScalingProfile_apply]
  split_ifs with h
  · rfl
  · rw [hθ.eq_pi_div_two_of_ge (by linarith), Real.cos_pi_div_two]

/-- On `[-(π - a), π - a]`, the scaling profile is identically `1`. -/
theorem generalizedMeyerScalingProfile_eq_one_of_abs_le {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ} (hξ : |ξ| ≤ Real.pi - a) :
    generalizedMeyerScalingProfile a θ ξ = 1 := by
  rw [generalizedMeyerScalingProfile_eq_cos hθ, hθ.eq_zero_of_le (by linarith), Real.cos_zero]

/-- On `{ξ : ℝ | π + a ≤ |ξ|}`, the scaling profile vanishes identically. -/
theorem generalizedMeyerScalingProfile_eq_zero_of_abs_ge {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ} (hξ : Real.pi + a ≤ |ξ|) :
    generalizedMeyerScalingProfile a θ ξ = 0 := by
  rw [generalizedMeyerScalingProfile_eq_cos hθ, hθ.eq_pi_div_two_of_ge (by linarith),
    Real.cos_pi_div_two]

/-- Outside `[-(π + a), π + a]`, `generalizedMeyerScalingProfile a θ` vanishes unconditionally. -/
theorem generalizedMeyerScalingProfile_eq_zero_of_abs_gt (a : ℝ) (θ : ℝ → ℝ) {ξ : ℝ}
    (hξ : Real.pi + a < |ξ|) : generalizedMeyerScalingProfile a θ ξ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hξ)

/-- Uniform bound `‖generalizedMeyerScalingProfile a θ ξ‖ ≤ 1`. -/
theorem norm_generalizedMeyerScalingProfile_le_one {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (ξ : ℝ) :
    ‖generalizedMeyerScalingProfile a θ ξ‖ ≤ 1 := by
  rw [generalizedMeyerScalingProfile_eq_cos hθ, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Continuity of `generalizedMeyerScalingProfile a θ` under `IsGeneralizedMeyerCutoff a θ`. -/
theorem continuous_generalizedMeyerScalingProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Continuous (generalizedMeyerScalingProfile a θ) := by
  rw [show generalizedMeyerScalingProfile a θ = fun ξ ↦ Real.cos (θ (|ξ| - Real.pi)) from
    funext (generalizedMeyerScalingProfile_eq_cos hθ)]
  exact Real.continuous_cos.comp (hθ.continuous.comp (continuous_abs.sub continuous_const))

/-- Integrability of `generalizedMeyerScalingProfile a θ` on `ℝ`. -/
theorem integrable_generalizedMeyerScalingProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Integrable (generalizedMeyerScalingProfile a θ) volume := by
  have hintOn : IntegrableOn (generalizedMeyerScalingProfile a θ)
      (Set.Icc (-(Real.pi + a)) (Real.pi + a)) volume :=
    (continuous_generalizedMeyerScalingProfile hθ).continuousOn.integrableOn_Icc
  refine (hintOn.integrable_indicator measurableSet_Icc).congr (.of_forall fun ξ ↦ ?_)
  by_cases hmem : ξ ∈ Set.Icc (-(Real.pi + a)) (Real.pi + a)
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem]
    exact (generalizedMeyerScalingProfile_eq_zero_of_abs_gt a θ
      (lt_of_not_ge fun hle ↦ hmem (abs_le.mp hle))).symm

/-- Square-integrability of `generalizedMeyerScalingProfile a θ` on `ℝ`. -/
theorem memLp_two_generalizedMeyerScalingProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    MemLp (generalizedMeyerScalingProfile a θ) 2 volume := by
  have hint := integrable_generalizedMeyerScalingProfile hθ
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  refine hint.norm.mono' (hint.aestronglyMeasurable.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_generalizedMeyerScalingProfile_le_one hθ ξ)

private lemma integrable_scaled_generalizedMeyerScalingProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Integrable (fun ξ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
      (generalizedMeyerScalingProfile a θ ξ : ℂ)) volume :=
  ((integrable_generalizedMeyerScalingProfile hθ).ofReal).const_mul _

private lemma memLp_two_scaled_generalizedMeyerScalingProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    MemLp (fun ξ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
      (generalizedMeyerScalingProfile a θ ξ : ℂ)) 2 volume :=
  (Complex.ofRealCLM.comp_memLp' (memLp_two_generalizedMeyerScalingProfile hθ)).const_mul _

/-- **Spectral partition of unity**: for every `ξ : ℝ`,
`∑' k : ℤ, (generalizedMeyerScalingProfile a θ (ξ + 2π k)) ^ 2 = 1`. -/
theorem spectralPeriodization_generalizedMeyerScalingProfile_eq_one {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (ξ : ℝ) :
    ∑' k : ℤ, (generalizedMeyerScalingProfile a θ (ξ + 2 * Real.pi * (k : ℝ))) ^ 2 = 1 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊(ξ + Real.pi) / (2 * Real.pi)⌋
  let η : ℝ := ξ - 2 * Real.pi * (m : ℝ)
  have hη_lo : -Real.pi ≤ η := by
    have := (le_div_iff₀ h2pi).mp (Int.floor_le ((ξ + Real.pi) / (2 * Real.pi)))
    dsimp only [η]; linarith
  have hη_hi : η < Real.pi := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((ξ + Real.pi) / (2 * Real.pi)))
    dsimp only [η]; linarith
  have hshift : (∑' k : ℤ, (generalizedMeyerScalingProfile a θ (ξ + 2 * Real.pi * (k : ℝ))) ^ 2) =
      ∑' k : ℤ, (generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (k : ℝ))) ^ 2 := by
    rw [← (Equiv.addRight (-m)).tsum_eq]; refine tsum_congr fun k ↦ ?_
    dsimp only [Equiv.coe_addRight, η]; congr 2; push_cast; ring
  have ha3 := hθ.three_mul_lt_pi
  have hsupp : ∀ k : ℤ, k ∉ ({-1, 0, 1} : Finset ℤ) →
      (generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (k : ℝ))) ^ 2 = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have habs : Real.pi + a ≤ |η + 2 * Real.pi * (k : ℝ)| := by
      rcases le_or_gt 2 k with hge | hle
      · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        exact (by nlinarith : Real.pi + a ≤ η + 2 * Real.pi * (k : ℝ)).trans (le_abs_self _)
      · have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
        exact (by nlinarith : Real.pi + a ≤ -(η + 2 * Real.pi * (k : ℝ))).trans (neg_le_abs _)
    rw [generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ habs, zero_pow two_ne_zero]
  rw [hshift, tsum_eq_sum hsupp, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
  have hcos_sin : ∀ x : ℝ, Real.cos (θ (-x)) = Real.sin (θ x) := fun x ↦ by
    rw [show θ (-x) = Real.pi / 2 - θ x by linarith [hθ.add_neg x], Real.cos_pi_div_two_sub]
  rcases lt_or_ge η (-Real.pi + a) with hL | hM
  · have hm1 : generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (-1 : ℤ)) = 0 :=
      generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ
        (by push_cast; exact le_trans (by linarith) (neg_le_abs _))
    have h0 : generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (0 : ℤ)) =
        Real.sin (θ (η + Real.pi)) := by
      push_cast; rw [mul_zero, add_zero, generalizedMeyerScalingProfile_eq_cos hθ,
        abs_of_nonpos (by linarith), show -η - Real.pi = -(η + Real.pi) by ring, hcos_sin]
    have hp1 : generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (1 : ℤ)) =
        Real.cos (θ (η + Real.pi)) := by
      push_cast; rw [mul_one, generalizedMeyerScalingProfile_eq_cos hθ,
        abs_of_nonneg (by linarith), show η + 2 * Real.pi - Real.pi = η + Real.pi by ring]
    rw [hm1, h0, hp1, zero_pow two_ne_zero, zero_add, Real.sin_sq_add_cos_sq]
  · have hp1 : generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (1 : ℤ)) = 0 :=
      generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ
        (by push_cast; exact le_trans (by linarith) (le_abs_self _))
    rcases le_or_gt η (Real.pi - a) with hC | hR
    · have hm1 : generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (-1 : ℤ)) = 0 :=
        generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ
          (by push_cast; exact le_trans (by linarith) (neg_le_abs _))
      have h0 : generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (0 : ℤ)) = 1 := by
        push_cast; rw [mul_zero, add_zero]
        exact generalizedMeyerScalingProfile_eq_one_of_abs_le hθ (abs_le.mpr ⟨by linarith, hC⟩)
      rw [hm1, h0, hp1]; norm_num
    · have hm1 : generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (-1 : ℤ)) =
          Real.sin (θ (η - Real.pi)) := by
        push_cast; rw [mul_neg_one, generalizedMeyerScalingProfile_eq_cos hθ,
          abs_of_nonpos (by linarith), show -(η + -(2 * Real.pi)) - Real.pi = -(η - Real.pi) by
            ring, hcos_sin]
      have h0 : generalizedMeyerScalingProfile a θ (η + 2 * Real.pi * (0 : ℤ)) =
          Real.cos (θ (η - Real.pi)) := by
        push_cast; rw [mul_zero, add_zero, generalizedMeyerScalingProfile_eq_cos hθ,
          abs_of_nonneg (by linarith)]
      rw [hm1, h0, hp1, zero_pow two_ne_zero, add_zero, Real.sin_sq_add_cos_sq]

end ScalingProfile

/-! ### 3. Generalized Meyer scaling function and shift orthonormality -/

section ScalingLp

/-- The generalized Meyer `L²` scaling function `φ`, defined via inverse Bochner–Plancherel
transform of `(√(2π))⁻¹ * b_a(ξ)` when `IsGeneralizedMeyerCutoff a θ`, and `0` otherwise. -/
def generalizedMeyerScalingLp (a : ℝ) (θ : ℝ → ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  @dite _ (IsGeneralizedMeyerCutoff a θ) (Classical.propDecidable _)
    (fun hθ ↦ (Lp.bochnerPlancherelEquiv ℝ ℂ).symm
      ((memLp_two_scaled_generalizedMeyerScalingProfile hθ).toLp
        (fun ξ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          (generalizedMeyerScalingProfile a θ ξ : ℂ))))
    (fun _ ↦ 0)

private lemma generalizedMeyerScalingLp_eq {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    generalizedMeyerScalingLp a θ =
      (Lp.bochnerPlancherelEquiv ℝ ℂ).symm
        ((memLp_two_scaled_generalizedMeyerScalingProfile hθ).toLp
          (fun ξ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
            (generalizedMeyerScalingProfile a θ ξ : ℂ))) := by
  dsimp only [generalizedMeyerScalingLp]; split_ifs; rfl

/-- Angular-frequency Bochner–Plancherel transform of `generalizedMeyerScalingLp a θ`:
`(𝓕_B φ)(ξ) = (√(2π))⁻¹ * generalizedMeyerScalingProfile a θ ξ` almost everywhere on `ℝ`. -/
theorem bochnerPlancherelEquiv_generalizedMeyerScalingLp {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    (Lp.bochnerPlancherelEquiv ℝ ℂ (generalizedMeyerScalingLp a θ) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (generalizedMeyerScalingProfile a θ ξ : ℂ) := by
  rw [generalizedMeyerScalingLp_eq hθ, (Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply]
  exact (memLp_two_scaled_generalizedMeyerScalingProfile hθ).coeFn_toLp

private lemma bochnerFourierInv_const_mul (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    bochnerFourierInv (fun ξ ↦ c * g ξ) x = c * bochnerFourierInv g x := by
  rw [bochnerFourierInv_def, bochnerFourierInv_def, Complex.real_smul, Complex.real_smul,
    mul_left_comm]
  congr 1; rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [smul_eq_mul, smul_eq_mul]; ring

private lemma inv_sqrt_two_pi_mul_cancel (X : ℂ) :
    (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * X =
      (2 * Real.pi : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℂ) * X) := by
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = (2 * Real.pi : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Complex.ofReal_inv, ← mul_assoc]; congr 1
  field_simp [hsqrt, h2pi]; exact hsq.symm

/-- Almost-everywhere spatial formula for the generalized Meyer scaling function:
`φ(x) = (2π)⁻¹ * angularInvFourier (b_a) x` almost everywhere on `ℝ`. -/
theorem coeFn_generalizedMeyerScalingLp {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    (generalizedMeyerScalingLp a θ : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ((2 * Real.pi : ℂ)⁻¹) *
        angularInvFourier (fun ξ ↦ (generalizedMeyerScalingProfile a θ ξ : ℂ)) x := by
  rw [generalizedMeyerScalingLp_eq hθ]
  filter_upwards [(integrable_scaled_generalizedMeyerScalingProfile
    hθ).coeFn_bochnerPlancherelEquiv_symm_toLp
    (memLp_two_scaled_generalizedMeyerScalingProfile hθ)] with x hx
  rw [hx, bochnerFourierInv_const_mul,
    angularInvFourier_ofReal_eq_sqrt_two_pi_mul_bochnerFourierInv]
  exact inv_sqrt_two_pi_mul_cancel _

private lemma ae_shift_scalingProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    ∀ᵐ ξ ∂volume, ∀ k : ℤ,
      (Lp.bochnerPlancherelEquiv ℝ ℂ (generalizedMeyerScalingLp a θ))
          (ξ + 2 * Real.pi * (k : ℝ)) =
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          (generalizedMeyerScalingProfile a θ (ξ + 2 * Real.pi * (k : ℝ)) : ℂ) :=
  ae_all_iff.mpr fun k ↦ (measurePreserving_add_right (volume : Measure ℝ)
    (2 * Real.pi * (k : ℝ))).quasiMeasurePreserving.ae_eq_comp
    (bochnerPlancherelEquiv_generalizedMeyerScalingLp hθ)

/-- **Shift orthonormality of the generalized Meyer scaling function**: the integer translates
`{T_n φ}_{n ∈ ℤ}` form an orthonormal system in `L²(ℝ, ℂ)`. -/
theorem orthonormal_translateLp_generalizedMeyerScalingLp {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Orthonormal ℂ (fun n : ℤ ↦ Gabor.translateLp (n : ℝ) (generalizedMeyerScalingLp a θ)) := by
  rw [orthonormal_translateLp_iff_spectralPeriodizationNormSq]
  filter_upwards [ae_shift_scalingProfile hθ] with ξ hξ
  rw [spectralPeriodizationNormSq_apply]
  have hterm : ∀ k : ℤ,
      ‖(Lp.bochnerPlancherelEquiv ℝ ℂ (generalizedMeyerScalingLp a θ))
          (ξ + 2 * Real.pi * (k : ℝ))‖ ^ 2 =
        (2 * Real.pi)⁻¹ *
          (generalizedMeyerScalingProfile a θ (ξ + 2 * Real.pi * (k : ℝ))) ^ 2 := fun k ↦ by
    rw [hξ k, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt Real.two_pi_pos.le, sq_abs]
  simp_rw [hterm]
  rw [tsum_mul_left, spectralPeriodization_generalizedMeyerScalingProfile_eq_one hθ ξ, mul_one]

end ScalingLp

/-! ### 4. Generalized Meyer MRA subspaces and band-limited sandwich -/

section MeyerMRA

/-- The level-`k` generalized Meyer approximation subspace `V_k ⊆ L²(ℝ, ℂ)`, defined as the closed
linear span of the dyadic atoms `{dyadicAtomLp φ k n}_{n ∈ ℤ}`. -/
def generalizedMeyerSubspace (a : ℝ) (θ : ℝ → ℝ) (k : ℤ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℂ
    (Set.range fun n : ℤ ↦ dyadicAtomLp (generalizedMeyerScalingLp a θ) k n)).topologicalClosure

/-- Definitional unfolding of `generalizedMeyerSubspace`. -/
theorem generalizedMeyerSubspace_def (a : ℝ) (θ : ℝ → ℝ) (k : ℤ) :
    generalizedMeyerSubspace a θ k =
      (Submodule.span ℂ
        (Set.range fun n : ℤ ↦
          dyadicAtomLp (generalizedMeyerScalingLp a θ) k n)).topologicalClosure := by rfl

/-- Every generalized Meyer subspace `generalizedMeyerSubspace a θ k` is closed in `L²(ℝ, ℂ)`. -/
theorem isClosed_generalizedMeyerSubspace (a : ℝ) (θ : ℝ → ℝ) (k : ℤ) :
    IsClosed (generalizedMeyerSubspace a θ k : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  Submodule.isClosed_topologicalClosure _

private lemma dyadicAtomLp_mem_generalizedMeyerSubspace (a : ℝ) (θ : ℝ → ℝ) (k n : ℤ) :
    dyadicAtomLp (generalizedMeyerScalingLp a θ) k n ∈ generalizedMeyerSubspace a θ k :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Dyadic dilation `D₂` maps `generalizedMeyerSubspace a θ k` onto
`generalizedMeyerSubspace a θ (k + 1)`. -/
theorem generalizedMeyerSubspace_dilate_iff (a : ℝ) (θ : ℝ → ℝ) (k : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ generalizedMeyerSubspace a θ k ↔
      Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num) f ∈
        generalizedMeyerSubspace a θ (k + 1) := by
  let D2 := Lp.dilateLinearIsometryEquiv ℝ ℂ 2 (by norm_num)
  constructor <;> intro hf
  · refine (Submodule.topologicalClosure_minimal _ (t :=
      (generalizedMeyerSubspace a θ (k + 1)).comap D2.toLinearMap) (Submodule.span_le.mpr ?_)
      ((isClosed_generalizedMeyerSubspace a θ (k + 1)).preimage D2.continuous)) hf
    rintro _ ⟨n, rfl⟩; dsimp only
    change D2 (dyadicAtomLp (generalizedMeyerScalingLp a θ) k n) ∈
      generalizedMeyerSubspace a θ (k + 1)
    rw [dilate2_dyadicAtomLp]; exact dyadicAtomLp_mem_generalizedMeyerSubspace a θ (k + 1) n
  · have hmem := (Submodule.topologicalClosure_minimal _ (t :=
      (generalizedMeyerSubspace a θ k).comap D2.symm.toLinearMap) (Submodule.span_le.mpr ?_)
      ((isClosed_generalizedMeyerSubspace a θ k).preimage D2.symm.continuous)) hf
    · change D2.symm (D2 f) ∈ generalizedMeyerSubspace a θ k at hmem
      rwa [D2.symm_apply_apply] at hmem
    · rintro _ ⟨n, rfl⟩; dsimp only
      change D2.symm (dyadicAtomLp (generalizedMeyerScalingLp a θ) (k + 1) n) ∈
        generalizedMeyerSubspace a θ k
      rw [← dilate2_dyadicAtomLp, D2.symm_apply_apply]
      exact dyadicAtomLp_mem_generalizedMeyerSubspace a θ k n

private lemma dilate_congr {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h : c₁ = c₂) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c₁ hc₁ = Lp.dilateLinearIsometryEquiv ℝ ℂ c₂ hc₂ := by
  subst h; rfl

private lemma generalizedMeyerSubspace_dilate_zpow_iff (a : ℝ) (θ : ℝ → ℝ) (k : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ generalizedMeyerSubspace a θ 0 ↔
      Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) (zpow_ne_zero k two_ne_zero) f ∈
        generalizedMeyerSubspace a θ k := by
  induction k using Int.induction_on with
  | zero =>
    rw [dilate_congr (zpow_ne_zero 0 two_ne_zero) one_ne_zero (zpow_zero 2),
      Lp.dilateLinearIsometryEquiv_one]; rfl
  | succ n ih =>
    rw [ih, generalizedMeyerSubspace_dilate_iff]
    have htr := Lp.dilateLinearIsometryEquiv_trans (E := ℝ) (H := ℂ)
      ((2 : ℝ) ^ (n : ℤ)) 2 (zpow_ne_zero (n : ℤ) two_ne_zero) (by norm_num)
    have hpow : (2 : ℝ) ^ (n : ℤ) * 2 = (2 : ℝ) ^ ((n : ℤ) + 1) :=
      (zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0) (n : ℤ)).symm
    exact Iff.of_eq (congrArg (· ∈ generalizedMeyerSubspace a θ ((n : ℤ) + 1)) (DFunLike.congr_fun
      (htr.trans (dilate_congr _ (zpow_ne_zero ((n : ℤ) + 1) two_ne_zero) hpow)) f))
  | pred n ih =>
    rw [ih, generalizedMeyerSubspace_dilate_iff a θ (-(n : ℤ) - 1)]
    have htr := Lp.dilateLinearIsometryEquiv_trans (E := ℝ) (H := ℂ)
      ((2 : ℝ) ^ (-(n : ℤ) - 1)) 2 (zpow_ne_zero (-(n : ℤ) - 1) two_ne_zero) (by norm_num)
    have hpow : (2 : ℝ) ^ (-(n : ℤ) - 1) * 2 = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), sub_add_cancel]
    rw [sub_add_cancel]
    exact (Iff.of_eq (congrArg (· ∈ generalizedMeyerSubspace a θ (-(n : ℤ))) (DFunLike.congr_fun
      (htr.trans (dilate_congr _ (zpow_ne_zero (-(n : ℤ)) two_ne_zero) hpow)) f))).symm

private lemma dilate_mem_bandLimitedSubspace_iff {c : ℝ} (hc : 0 < c) (Ω : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ Lp.bandLimitedSubspace ℝ ℂ Ω ↔
      Lp.dilateLinearIsometryEquiv ℝ ℂ c hc.ne' f ∈ Lp.bandLimitedSubspace ℝ ℂ (c * Ω) := by
  rw [Lp.mem_bandLimitedSubspace, Lp.mem_bandLimitedSubspace, Lp.isBandLimited_iff,
    Lp.isBandLimited_iff, bochnerPlancherelEquiv_dilateLinearIsometryEquiv]
  have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
  have hcoeff_ne : (((|c⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hc_inv) _).ne'
  have hcoe := Lp.coeFn_dilateLinearIsometryEquiv c⁻¹ hc_inv (Lp.bochnerPlancherelEquiv ℝ ℂ f)
  have hae_iff : ∀ {P : ℝ → Prop}, (∀ᵐ η ∂volume, P η) ↔ ∀ᵐ ξ ∂volume, P (c⁻¹ * ξ) := fun {P} ↦ by
    refine ⟨fun h ↦ by simpa only [smul_eq_mul] using
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc_inv).ae h, fun h ↦ ?_⟩
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc.ne').ae h] with
      η hη
    simpa only [smul_eq_mul, inv_mul_cancel_left₀ hc.ne'] using hη
  have hiff_norm : ∀ η : ℝ, c * Ω < ‖η‖ ↔ Ω < ‖c⁻¹ * η‖ := fun η ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
      inv_mul_eq_div, lt_div_iff₀ hc, mul_comm Ω c]
  refine ⟨fun hf ↦ ?_, fun hf ↦ hae_iff.mpr ?_⟩
  · filter_upwards [hcoe, hae_iff.mp hf] with η h1 h2 hlt
    rw [h1, Complex.real_smul, smul_eq_mul, h2 ((hiff_norm η).mp hlt), mul_zero]
  · filter_upwards [hcoe, hf] with η h1 h2 hlt
    have h0 := h2 ((hiff_norm η).mpr hlt)
    rw [h1, Complex.real_smul, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left hcoeff_ne

private lemma bandLimitedSubspace_le_generalizedMeyerSubspace_zero {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Lp.bandLimitedSubspace ℝ ℂ (Real.pi - a) ≤ generalizedMeyerSubspace a θ 0 := by
  have hcomp : CompleteSpace (generalizedMeyerSubspace a θ 0) :=
    (isClosed_generalizedMeyerSubspace a θ 0).completeSpace_coe
  have hproj : (generalizedMeyerSubspace a θ 0).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ _ hcomp
  rw [← @Submodule.orthogonal_orthogonal ℂ _ _ _ _ _ hproj]
  intro f hf; rw [Submodule.mem_orthogonal]; intro g hg
  let φ := generalizedMeyerScalingLp a θ
  have hspec0 : ∀ᵐ ξ ∂volume, spectralPeriodization φ g ξ = 0 :=
    (forall_inner_translateLp_eq_zero_iff φ g).mp fun n m ↦ by
      rw [inner_translateLp_translateLp]
      refine (Submodule.mem_orthogonal _ g).mp hg _ ?_
      simpa only [dyadicAtomLp_zero] using dyadicAtomLp_mem_generalizedMeyerSubspace a θ 0 (n - m)
  have hφ_shift : ∀ᵐ ξ ∂volume, ∀ k : ℤ,
      (Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + 2 * Real.pi * (k : ℝ)) =
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          (generalizedMeyerScalingProfile a θ (ξ + 2 * Real.pi * (k : ℝ)) : ℂ) :=
    ae_shift_scalingProfile hθ
  have hsqrt_ne : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
  have hg_zero : ∀ᵐ ξ ∂volume, |ξ| ≤ Real.pi - a → (Lp.bochnerPlancherelEquiv ℝ ℂ g) ξ = 0 := by
    filter_upwards [hspec0, hφ_shift] with ξ hsp hφk hξ
    rw [spectralPeriodization_apply] at hsp
    have hsingle : ∀ k : ℤ, k ≠ 0 →
        star ((Lp.bochnerPlancherelEquiv ℝ ℂ φ) (ξ + 2 * Real.pi * (k : ℝ))) *
          (Lp.bochnerPlancherelEquiv ℝ ℂ g) (ξ + 2 * Real.pi * (k : ℝ)) = 0 := fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · exact (by linarith [show (k : ℝ) ≤ -1 by exact_mod_cast (by omega : k ≤ -1)] :
            (1 : ℝ) ≤ -(k : ℝ)).trans (neg_le_abs _)
        · exact (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)).trans
            (le_abs_self _)
      have hk2pi : 2 * Real.pi ≤ |2 * Real.pi * (k : ℝ)| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
      have htri : |2 * Real.pi * (k : ℝ)| - |ξ| ≤ |ξ + 2 * Real.pi * (k : ℝ)| := by
        have hsub := norm_sub_le (ξ + 2 * Real.pi * (k : ℝ)) ξ
        rw [add_sub_cancel_left] at hsub
        simpa only [Real.norm_eq_abs] using sub_le_iff_le_add.mpr hsub
      rw [hφk k, generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ (by linarith),
        Complex.ofReal_zero, mul_zero, star_zero, zero_mul]
    have hφ0 := hφk 0; simp only [Int.cast_zero, mul_zero, add_zero] at hφ0
    rw [tsum_eq_single (0 : ℤ) hsingle, Int.cast_zero, mul_zero, add_zero, hφ0,
      generalizedMeyerScalingProfile_eq_one_of_abs_le hθ hξ, Complex.ofReal_one, mul_one,
      RCLike.star_def, Complex.conj_ofReal] at hsp
    exact (mul_eq_zero.mp hsp).resolve_left hsqrt_ne
  rw [← Lp.inner_bochnerPlancherelEquiv, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hg_zero, Lp.isBandLimited_iff.mp (Lp.mem_bandLimitedSubspace.mp hf)] with
    ξ hgξ hfξ
  by_cases hle : |ξ| ≤ Real.pi - a
  · rw [hgξ hle, inner_zero_left, Pi.zero_apply]
  · rw [hfξ (by rw [Real.norm_eq_abs]; exact lt_of_not_ge hle), inner_zero_right, Pi.zero_apply]

private lemma generalizedMeyerSubspace_le_bandLimitedSubspace_zero {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    generalizedMeyerSubspace a θ 0 ≤ Lp.bandLimitedSubspace ℝ ℂ (Real.pi + a) := by
  rw [generalizedMeyerSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_bandLimitedSubspace (Real.pi + a))
  rintro _ ⟨n, rfl⟩; dsimp only
  rw [SetLike.mem_coe, Lp.mem_bandLimitedSubspace, Lp.isBandLimited_iff, dyadicAtomLp_zero]
  filter_upwards [bochnerPlancherelEquiv_translateLp (n : ℝ) (generalizedMeyerScalingLp a θ),
    bochnerPlancherelEquiv_generalizedMeyerScalingLp hθ] with ξ htr hφ hlt
  rw [htr, hφ, generalizedMeyerScalingProfile_eq_zero_of_abs_gt a θ
    (by simpa only [Real.norm_eq_abs] using hlt), Complex.ofReal_zero, mul_zero, mul_zero]

/-- **Lower band-limited sandwich**: `B_{2^k (π - a)}(ℝ) ≤ generalizedMeyerSubspace a θ k`
for every scale `k : ℤ`. -/
theorem bandLimitedSubspace_le_generalizedMeyerSubspace {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (k : ℤ) :
    Lp.bandLimitedSubspace ℝ ℂ ((2 : ℝ) ^ k * (Real.pi - a)) ≤ generalizedMeyerSubspace a θ k := by
  intro f hf
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  let Dk := Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) h2k.ne'
  have hiff :=
    dilate_mem_bandLimitedSubspace_iff (inv_pos.mpr h2k) ((2 : ℝ) ^ k * (Real.pi - a)) f
  rw [show ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (Real.pi - a)) = Real.pi - a by
    field_simp [h2k.ne'], ← Lp.dilateLinearIsometryEquiv_symm ((2 : ℝ) ^ k) h2k.ne'] at hiff
  have hmem := (generalizedMeyerSubspace_dilate_zpow_iff a θ k (Dk.symm f)).mp
    (bandLimitedSubspace_le_generalizedMeyerSubspace_zero hθ (hiff.mp hf))
  rwa [Dk.apply_symm_apply] at hmem

/-- **Upper band-limited sandwich**: `generalizedMeyerSubspace a θ k ≤ B_{2^k (π + a)}(ℝ)`
for every scale `k : ℤ`. -/
theorem generalizedMeyerSubspace_le_bandLimitedSubspace {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (k : ℤ) :
    generalizedMeyerSubspace a θ k ≤ Lp.bandLimitedSubspace ℝ ℂ ((2 : ℝ) ^ k * (Real.pi + a)) := by
  intro f hf
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  let Dk := Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ k) h2k.ne'
  have hf0 : Dk.symm f ∈ generalizedMeyerSubspace a θ 0 :=
    (generalizedMeyerSubspace_dilate_zpow_iff a θ k (Dk.symm f)).mpr (by rwa [Dk.apply_symm_apply])
  have hblk := (dilate_mem_bandLimitedSubspace_iff h2k (Real.pi + a) (Dk.symm f)).mp
    (generalizedMeyerSubspace_le_bandLimitedSubspace_zero hθ hf0)
  rwa [Dk.apply_symm_apply] at hblk

/-- **Generalized Meyer MRA Theorem**: for any continuous cutoff satisfying
`IsGeneralizedMeyerCutoff a θ`, `(generalizedMeyerSubspace a θ, generalizedMeyerScalingLp a θ)`
forms a complex dyadic MRA in `L²(ℝ, ℂ)`. -/
theorem generalizedMeyerMRA {a : ℝ} {θ : ℝ → ℝ} (hθ : IsGeneralizedMeyerCutoff a θ) :
    IsComplexDyadicMRA (generalizedMeyerSubspace a θ) (generalizedMeyerScalingLp a θ) := by
  rw [isComplexDyadicMRA_def]
  refine ⟨isClosed_generalizedMeyerSubspace a θ, fun k ↦ ?_,
    generalizedMeyerSubspace_dilate_iff a θ, ?_, ?_, ?_⟩
  · have hle : (2 : ℝ) ^ k * (Real.pi + a) ≤ (2 : ℝ) ^ (k + 1) * (Real.pi - a) := by
      rw [zpow_add_one₀ two_ne_zero]; have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
      nlinarith [hθ.pi_add_lt_two_mul_pi_sub]
    exact (generalizedMeyerSubspace_le_bandLimitedSubspace hθ k).trans
      ((Lp.bandLimitedSubspace_mono hle).trans
        (bandLimitedSubspace_le_generalizedMeyerSubspace hθ (k + 1)))
  · ext f; simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hf ↦ ?_, fun h k ↦ h ▸ (generalizedMeyerSubspace a θ k).zero_mem⟩
    have hall : ∀ᵐ ξ ∂volume, ∀ k : ℤ,
        (2 : ℝ) ^ k * (Real.pi + a) < ‖ξ‖ → (Lp.bochnerPlancherelEquiv ℝ ℂ f) ξ = 0 :=
      ae_all_iff.mpr fun k ↦ Lp.isBandLimited_iff.mp (Lp.mem_bandLimitedSubspace.mp
        (generalizedMeyerSubspace_le_bandLimitedSubspace hθ k (hf k)))
    have hne0 : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ)
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ)) * (Real.pi + a)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n * (Real.pi + a))
          atTop (𝓝 (0 * (Real.pi + a))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
      rw [zero_mul] at h0
      exact h0.congr fun n ↦ by rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    have hfHat0 : (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hall, hne0] with ξ hξ hnz
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (norm_pos_iff.mpr hnz))).exists
      exact hξ (-(n : ℤ)) hn
    exact (Lp.bochnerPlancherelEquiv ℝ ℂ).injective
      (Lp.ext (hfHat0.trans (by
        rw [map_zero]; exact (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)))
  · refine Set.eq_univ_iff_forall.mpr fun f ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    let fHat := Lp.bochnerPlancherelEquiv ℝ ℂ f
    let r : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n * (Real.pi - a)
    let s : ℕ → Set ℝ := fun n ↦ Set.Icc (-(r n)) (r n)
    let gHat : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦
      ((Lp.memLp fHat).indicator measurableSet_Icc.nullMeasurableSet).toLp ((s n).indicator fHat)
    let g : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (gHat n)
    have hnorm_sq : ∀ n : ℕ,
        ‖f - g n‖ ^ 2 = ∫ ξ : ℝ, ‖fHat ξ - (s n).indicator fHat ξ‖ ^ 2 := fun n ↦ by
      rw [show ‖f - g n‖ = ‖fHat - gHat n‖ by
        rw [← Lp.norm_bochnerPlancherelEquiv (f - g n), map_sub,
          LinearIsometryEquiv.apply_symm_apply],
        show ‖fHat - gHat n‖ ^ 2 = RCLike.re ⟪fHat - gHat n, fHat - gHat n⟫_ℂ from
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub fHat (gHat n),
        ((Lp.memLp fHat).indicator measurableSet_Icc.nullMeasurableSet).coeFn_toLp] with ξ h1 h2
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), h1, Pi.sub_apply, h2]
    have htend_sq : Tendsto (fun n : ℕ ↦ ‖f - g n‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hnorm_sq]; rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖fHat ξ‖ ^ 2)
        (fun n ↦ ((Lp.aestronglyMeasurable fHat).sub
          ((Lp.aestronglyMeasurable fHat).indicator measurableSet_Icc)).norm.pow 2)
        (Lp.memLp fHat).norm.integrable_sq (fun n ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hmem : ξ ∈ s n <;> simp [hmem]
      · have hgrow : Tendsto r atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hθ.pi_sub_pos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hgrow.eventually (eventually_ge_atTop |ξ|)] with n hn
        rw [Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp hn)), sub_self, norm_zero,
          zero_pow two_ne_zero]
    obtain ⟨n, hn⟩ := (htend_sq.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
    refine ⟨g n, Set.mem_iUnion.mpr ⟨(n : ℤ), bandLimitedSubspace_le_generalizedMeyerSubspace hθ n
      ?_⟩, ?_⟩
    · rw [Lp.mem_bandLimitedSubspace, Lp.isBandLimited_iff, LinearIsometryEquiv.apply_symm_apply]
      filter_upwards [((Lp.memLp fHat).indicator measurableSet_Icc.nullMeasurableSet).coeFn_toLp]
        with ξ hξ hlt
      rw [hξ, Set.indicator_of_notMem]; intro hmem
      linarith [show ‖ξ‖ ≤ (2 : ℝ) ^ (n : ℤ) * (Real.pi - a) by
        rw [Real.norm_eq_abs, zpow_natCast]; exact abs_le.mpr hmem]
    · rw [dist_eq_norm]; have hsq : ‖f - g n‖ ^ 2 < ε ^ 2 := hn
      nlinarith [norm_nonneg (f - g n), hε]
  · have hcomp : CompleteSpace (generalizedMeyerSubspace a θ 0) :=
      (isClosed_generalizedMeyerSubspace a θ 0).completeSpace_coe
    let v : ℤ → generalizedMeyerSubspace a θ 0 := fun n ↦
      ⟨Gabor.translateLp (n : ℝ) (generalizedMeyerScalingLp a θ), by
        simpa only [dyadicAtomLp_zero] using dyadicAtomLp_mem_generalizedMeyerSubspace a θ 0 n⟩
    have hv : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]; intro m n
      exact orthonormal_iff_ite.mp (orthonormal_translateLp_generalizedMeyerScalingLp hθ) m n
    have hbot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro f hf
      have horth_V0 : (f : Lp ℂ 2 (volume : Measure ℝ)) ∈ (generalizedMeyerSubspace a θ 0)ᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        refine (isClosed_eq (continuous_id.inner continuous_const)
          continuous_const).closure_subset_iff.mpr ?_ hu
        intro w hw; change ⟪w, (f : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ = 0
        refine Submodule.span_induction ?_ (inner_zero_left _)
          (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
          (fun c _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hw
        rintro _ ⟨n, rfl⟩; dsimp only; rw [dyadicAtomLp_zero]
        exact (Submodule.mem_orthogonal _ f).mp hf (v n) (Submodule.subset_span ⟨n, rfl⟩)
      ext1; exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp horth_V0 _ f.property)
    exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv hbot, fun n ↦ by
      simp only [HilbertBasis.coe_mkOfOrthogonalEqBot, v]⟩

end MeyerMRA

/-! ### 5. Low-pass scaling filter and generalized Meyer wavelet profile -/

section LowPassAndWaveletProfile

/-- The `2π`-periodic generalized Meyer low-pass filter
`m₀(ξ) = ∑' k : ℤ, generalizedMeyerScalingProfile a θ (2 * (ξ + 2π k))`. -/
def generalizedMeyerLowPassFilter (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∑' k : ℤ, (generalizedMeyerScalingProfile a θ (2 * (ξ + 2 * Real.pi * (k : ℝ))) : ℂ)

/-- Definitional unfolding of `generalizedMeyerLowPassFilter`. -/
theorem generalizedMeyerLowPassFilter_def (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    generalizedMeyerLowPassFilter a θ ξ =
      ∑' k : ℤ, (generalizedMeyerScalingProfile a θ (2 * (ξ + 2 * Real.pi * (k : ℝ))) : ℂ) := by
  rfl

/-- Evaluation formula for `generalizedMeyerLowPassFilter`. -/
@[simp, grind =]
theorem generalizedMeyerLowPassFilter_apply (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    generalizedMeyerLowPassFilter a θ ξ =
      ∑' k : ℤ, (generalizedMeyerScalingProfile a θ (2 * (ξ + 2 * Real.pi * (k : ℝ))) : ℂ) := by
  rfl

/-- `generalizedMeyerLowPassFilter a θ` is `2π`-periodic on `ℝ`. -/
theorem generalizedMeyerLowPassFilter_periodic (a : ℝ) (θ : ℝ → ℝ) :
    Function.Periodic (generalizedMeyerLowPassFilter a θ) (2 * Real.pi) := fun ξ ↦ by
  rw [generalizedMeyerLowPassFilter_apply, generalizedMeyerLowPassFilter_apply,
    ← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Equiv.coe_addRight]; congr 3; push_cast; ring

/-- On `[-π, π]`, only the `k = 0` term contributes to `generalizedMeyerLowPassFilter a θ ξ`. -/
theorem generalizedMeyerLowPassFilter_eq_of_abs_le {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ} (hξ : |ξ| ≤ Real.pi) :
    generalizedMeyerLowPassFilter a θ ξ =
      (generalizedMeyerScalingProfile a θ (2 * ξ) : ℂ) := by
  rw [generalizedMeyerLowPassFilter_apply, tsum_eq_single (0 : ℤ)]
  · push_cast; rw [mul_zero, add_zero]
  · intro k hk
    have ha3 := hθ.three_mul_lt_pi
    have hlo : -Real.pi ≤ ξ := (abs_le.mp hξ).1
    have hhi : ξ ≤ Real.pi := (abs_le.mp hξ).2
    have habs : Real.pi + a ≤ |2 * (ξ + 2 * Real.pi * (k : ℝ))| := by
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        exact (by nlinarith : Real.pi + a ≤ -(2 * (ξ + 2 * Real.pi * (k : ℝ)))).trans
          (neg_le_abs _)
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        exact (by nlinarith : Real.pi + a ≤ 2 * (ξ + 2 * Real.pi * (k : ℝ))).trans
          (le_abs_self _)
    rw [generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ habs, Complex.ofReal_zero]

private lemma ae_iff_ae_comp_mul_two {P : ℝ → Prop} :
    (∀ᵐ η ∂volume, P η) ↔ ∀ᵐ ξ ∂volume, P (2 * ξ) := by
  refine ⟨fun h ↦ by simpa only [smul_eq_mul] using
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (two_ne_zero : (2 : ℝ) ≠ 0)).ae h,
    fun h ↦ ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0))).ae h] with η hη
  simpa only [smul_eq_mul, mul_inv_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using hη

private lemma ae_of_ae_restrict_Ioc_neg_pi_pi {P : ℝ → Prop}
    (hper : ∀ (ξ : ℝ) (m : ℤ), P (ξ + 2 * Real.pi * (m : ℝ)) ↔ P ξ)
    (hI : ∀ᵐ ξ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), P ξ) :
    ∀ᵐ ξ ∂volume, P ξ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcover :
      (⋃ m : ℤ, Set.Ioc (-Real.pi + 2 * Real.pi * (m : ℝ)) (Real.pi + 2 * Real.pi * (m : ℝ))) =
        Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
    refine ⟨⌈(x - Real.pi) / (2 * Real.pi)⌉, ?_, ?_⟩
    · linarith [(lt_div_iff₀ h2pi).mp
        (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one ((x - Real.pi) / (2 * Real.pi))))]
    · linarith [(div_le_iff₀ h2pi).mp (Int.le_ceil ((x - Real.pi) / (2 * Real.pi)))]
  rw [ae_iff] at hI ⊢
  rw [show {ξ : ℝ | ¬ P ξ} = ⋃ m : ℤ, ({ξ : ℝ | ¬ P ξ} ∩
      Set.Ioc (-Real.pi + 2 * Real.pi * (m : ℝ)) (Real.pi + 2 * Real.pi * (m : ℝ))) by
    rw [← Set.inter_iUnion, hcover, Set.inter_univ]]
  refine measure_iUnion_null fun m ↦ ?_
  have hpre : (fun ξ : ℝ ↦ ξ + 2 * Real.pi * (m : ℝ)) ⁻¹' ({ξ : ℝ | ¬ P ξ} ∩
        Set.Ioc (-Real.pi + 2 * Real.pi * (m : ℝ)) (Real.pi + 2 * Real.pi * (m : ℝ))) =
      {ξ : ℝ | ¬ P ξ} ∩ Set.Ioc (-Real.pi) Real.pi := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    exact ⟨fun ⟨hn, h1, h2⟩ ↦ ⟨fun h ↦ hn ((hper ξ m).mpr h), by linarith, by linarith⟩,
      fun ⟨hn, h1, h2⟩ ↦ ⟨fun h ↦ hn ((hper ξ m).mp h), by linarith, by linarith⟩⟩
  rw [← measure_preimage_add_right (volume : Measure ℝ) (2 * Real.pi * (m : ℝ)), hpre,
    ← Measure.restrict_apply' measurableSet_Ioc]
  exact hI

/-- Exact identification of the MRA low-pass filter of `generalizedMeyerMRA hθ` with
`generalizedMeyerLowPassFilter a θ` almost everywhere on `ℝ`. -/
theorem mraLowPassFilter_generalizedMeyerMRA_ae_eq {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    ∀ᵐ ξ ∂volume,
      mraLowPassFilter (generalizedMeyerMRA hθ) ξ = generalizedMeyerLowPassFilter a θ ξ := by
  have hm_per := mraLowPassFilter_periodic (generalizedMeyerMRA hθ)
  have hm₀_per := generalizedMeyerLowPassFilter_periodic a θ
  have hsqrt_ne : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
  have hcore : ∀ᵐ ξ ∂volume, |ξ| ≤ Real.pi - a →
      mraLowPassFilter (generalizedMeyerMRA hθ) ξ =
        (generalizedMeyerScalingProfile a θ (2 * ξ) : ℂ) := by
    have h2 := ae_iff_ae_comp_mul_two.mp (bochnerPlancherelEquiv_generalizedMeyerScalingLp hθ)
    filter_upwards [ae_bochnerPlancherelEquiv_two_mul_scaling (generalizedMeyerMRA hθ), h2,
      bochnerPlancherelEquiv_generalizedMeyerScalingLp hθ] with ξ href hφ2 hφ hξ
    rw [hφ2, hφ, generalizedMeyerScalingProfile_eq_one_of_abs_le hθ hξ, Complex.ofReal_one,
      mul_one] at href
    rw [mul_comm (mraLowPassFilter (generalizedMeyerMRA hθ) ξ)] at href
    exact mul_left_cancel₀ hsqrt_ne href.symm
  have hcore_pi_add := (measurePreserving_add_right (volume : Measure ℝ)
    Real.pi).quasiMeasurePreserving.ae hcore
  have hcore_pi_sub : ∀ᵐ ξ ∂volume, |ξ - Real.pi| ≤ Real.pi - a →
      mraLowPassFilter (generalizedMeyerMRA hθ) (ξ - Real.pi) =
        (generalizedMeyerScalingProfile a θ (2 * (ξ - Real.pi)) : ℂ) := by
    filter_upwards [(measurePreserving_add_right (volume : Measure ℝ)
      (-Real.pi)).quasiMeasurePreserving.ae hcore] with ξ hξ
    simpa only [← sub_eq_add_neg] using hξ
  have hqmf_sub : ∀ᵐ ξ ∂volume,
      ‖mraLowPassFilter (generalizedMeyerMRA hθ) (ξ - Real.pi)‖ ^ 2 +
        ‖mraLowPassFilter (generalizedMeyerMRA hθ) ξ‖ ^ 2 = 1 := by
    filter_upwards [(measurePreserving_add_right (volume : Measure ℝ)
      (-Real.pi)).quasiMeasurePreserving.ae (mraLowPassFilter_qmf (generalizedMeyerMRA hθ))] with
      ξ hξ
    simpa only [← sub_eq_add_neg, sub_add_cancel] using hξ
  have hIoc : ∀ᵐ ξ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      mraLowPassFilter (generalizedMeyerMRA hθ) ξ = generalizedMeyerLowPassFilter a θ ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hcore,
      ae_restrict_of_ae hcore_pi_add, ae_restrict_of_ae hcore_pi_sub,
      ae_restrict_of_ae (mraLowPassFilter_qmf (generalizedMeyerMRA hθ)),
      ae_restrict_of_ae hqmf_sub] with ξ ⟨hlo, hhi⟩ hc hc_add hc_sub hqmf hqmf_s
    rw [generalizedMeyerLowPassFilter_eq_of_abs_le hθ (abs_le.mpr ⟨by linarith, hhi⟩)]
    have ha2 := hθ.two_mul_lt_pi_sub
    have ha3 := hθ.three_mul_lt_pi
    rcases le_or_gt |ξ| (Real.pi - a) with hmid | hout
    · exact hc hmid
    · rw [generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith), Complex.ofReal_zero]
      rcases le_or_gt 0 ξ with hpos | hneg
      · rw [abs_of_nonneg hpos] at hout
        have hpi_sub : |ξ - Real.pi| ≤ Real.pi - a := by rw [abs_of_nonpos (by linarith)]; linarith
        have h2pi_sub : |2 * (ξ - Real.pi)| ≤ Real.pi - a := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonpos (by linarith)]
          linarith
        have hm1 : mraLowPassFilter (generalizedMeyerMRA hθ) (ξ - Real.pi) = 1 := by
          rw [hc_sub hpi_sub, generalizedMeyerScalingProfile_eq_one_of_abs_le hθ h2pi_sub,
            Complex.ofReal_one]
        rw [hm1, norm_one, one_pow] at hqmf_s
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      · rw [abs_of_neg hneg] at hout
        have hpi_add : |ξ + Real.pi| ≤ Real.pi - a := by rw [abs_of_nonneg (by linarith)]; linarith
        have h2pi_add : |2 * (ξ + Real.pi)| ≤ Real.pi - a := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith)]
          linarith
        have hm1 : mraLowPassFilter (generalizedMeyerMRA hθ) (ξ + Real.pi) = 1 := by
          rw [hc_add hpi_add, generalizedMeyerScalingProfile_eq_one_of_abs_le hθ h2pi_add,
            Complex.ofReal_one]
        rw [hm1, norm_one, one_pow] at hqmf
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  refine ae_of_ae_restrict_Ioc_neg_pi_pi (fun ξ k ↦ ?_) hIoc
  rw [show mraLowPassFilter (generalizedMeyerMRA hθ) (ξ + 2 * Real.pi * (k : ℝ)) =
        mraLowPassFilter (generalizedMeyerMRA hθ) ξ by
      simpa only [mul_comm (k : ℝ) (2 * Real.pi)] using hm_per.int_mul k ξ,
    show generalizedMeyerLowPassFilter a θ (ξ + 2 * Real.pi * (k : ℝ)) =
        generalizedMeyerLowPassFilter a θ ξ by
      simpa only [mul_comm (k : ℝ) (2 * Real.pi)] using hm₀_per.int_mul k ξ]

/-- The real-valued generalized Meyer wavelet spectral profile
`b_wavelet(ξ) = sin (θ (|ξ| - π)) * generalizedMeyerScalingProfile a θ (ξ / 2)`. -/
def generalizedMeyerWaveletProfile (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.sin (θ (|ξ| - Real.pi)) * generalizedMeyerScalingProfile a θ (ξ / 2)

/-- Definitional unfolding of `generalizedMeyerWaveletProfile`. -/
theorem generalizedMeyerWaveletProfile_def (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    generalizedMeyerWaveletProfile a θ ξ =
      Real.sin (θ (|ξ| - Real.pi)) * generalizedMeyerScalingProfile a θ (ξ / 2) := by rfl

/-- Evaluation formula for `generalizedMeyerWaveletProfile`. -/
@[simp, grind =]
theorem generalizedMeyerWaveletProfile_apply (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    generalizedMeyerWaveletProfile a θ ξ =
      Real.sin (θ (|ξ| - Real.pi)) * generalizedMeyerScalingProfile a θ (ξ / 2) := by rfl

/-- Evenness of `generalizedMeyerWaveletProfile a θ`. -/
theorem generalizedMeyerWaveletProfile_even (a : ℝ) (θ : ℝ → ℝ) (ξ : ℝ) :
    generalizedMeyerWaveletProfile a θ (-ξ) = generalizedMeyerWaveletProfile a θ ξ := by
  simp only [generalizedMeyerWaveletProfile_apply, abs_neg, neg_div,
    generalizedMeyerScalingProfile_even]

/-- Rising transition band: for `|ξ| ≤ π + a`, the wavelet profile equals
`sin (θ (|ξ| - π))`. -/
theorem generalizedMeyerWaveletProfile_eq_sin_of_le {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ} (h2 : |ξ| ≤ Real.pi + a) :
    generalizedMeyerWaveletProfile a θ ξ = Real.sin (θ (|ξ| - Real.pi)) := by
  have ha3 := hθ.three_mul_lt_pi
  have hhalf : |ξ / 2| ≤ Real.pi - a := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [generalizedMeyerWaveletProfile_apply,
    generalizedMeyerScalingProfile_eq_one_of_abs_le hθ hhalf, mul_one]

/-- Flat unit plateau: on `π + a ≤ |ξ| ≤ 2 * (π - a)`, the wavelet profile is `1`. -/
theorem generalizedMeyerWaveletProfile_eq_one_of_between {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ} (h1 : Real.pi + a ≤ |ξ|)
    (h2 : |ξ| ≤ 2 * (Real.pi - a)) :
    generalizedMeyerWaveletProfile a θ ξ = 1 := by
  have hhalf : |ξ / 2| ≤ Real.pi - a := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [generalizedMeyerWaveletProfile_apply, hθ.eq_pi_div_two_of_ge (by linarith),
    Real.sin_pi_div_two, generalizedMeyerScalingProfile_eq_one_of_abs_le hθ hhalf, mul_one]

/-- Falling transition band: for `2 * (π - a) ≤ |ξ|`, the wavelet profile equals
`cos (θ (|ξ| / 2 - π))`. -/
theorem generalizedMeyerWaveletProfile_eq_cos_of_ge {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ} (h1 : 2 * (Real.pi - a) ≤ |ξ|) :
    generalizedMeyerWaveletProfile a θ ξ = Real.cos (θ (|ξ| / 2 - Real.pi)) := by
  have ha3 := hθ.three_mul_lt_pi
  rw [generalizedMeyerWaveletProfile_apply, hθ.eq_pi_div_two_of_ge (by linarith),
    Real.sin_pi_div_two, one_mul, generalizedMeyerScalingProfile_eq_cos hθ,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The wavelet profile vanishes for `|ξ| ≤ π - a`. -/
theorem generalizedMeyerWaveletProfile_eq_zero_of_abs_le {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ} (hξ : |ξ| ≤ Real.pi - a) :
    generalizedMeyerWaveletProfile a θ ξ = 0 := by
  rw [generalizedMeyerWaveletProfile_apply, hθ.eq_zero_of_le (by linarith), Real.sin_zero, zero_mul]

/-- The wavelet profile vanishes for `2 * (π + a) ≤ |ξ|`. -/
theorem generalizedMeyerWaveletProfile_eq_zero_of_abs_ge {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ} (hξ : 2 * (Real.pi + a) ≤ |ξ|) :
    generalizedMeyerWaveletProfile a θ ξ = 0 := by
  have hhalf : Real.pi + a ≤ |ξ / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [generalizedMeyerWaveletProfile_apply,
    generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ hhalf, mul_zero]

/-- Compact spectral annulus support: the wavelet profile vanishes outside
`π - a ≤ |ξ| ≤ 2 * (π + a)`. -/
theorem generalizedMeyerWaveletProfile_support {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) {ξ : ℝ}
    (hξ : |ξ| < Real.pi - a ∨ 2 * (Real.pi + a) < |ξ|) :
    generalizedMeyerWaveletProfile a θ ξ = 0 := by
  rcases hξ with hlo | hhi
  · exact generalizedMeyerWaveletProfile_eq_zero_of_abs_le hθ hlo.le
  · exact generalizedMeyerWaveletProfile_eq_zero_of_abs_ge hθ hhi.le

/-- Continuity of `generalizedMeyerWaveletProfile a θ` under `IsGeneralizedMeyerCutoff a θ`. -/
theorem continuous_generalizedMeyerWaveletProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Continuous (generalizedMeyerWaveletProfile a θ) :=
  (Real.continuous_sin.comp (hθ.continuous.comp (continuous_abs.sub continuous_const))).mul
    ((continuous_generalizedMeyerScalingProfile hθ).comp (continuous_id.div_const 2))

/-- Uniform bound `‖generalizedMeyerWaveletProfile a θ ξ‖ ≤ 1`. -/
theorem norm_generalizedMeyerWaveletProfile_le_one {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (ξ : ℝ) :
    ‖generalizedMeyerWaveletProfile a θ ξ‖ ≤ 1 := by
  rw [Real.norm_eq_abs, generalizedMeyerWaveletProfile_apply, abs_mul]
  have hb := norm_generalizedMeyerScalingProfile_le_one hθ (ξ / 2)
  rw [Real.norm_eq_abs] at hb
  calc |Real.sin (θ (|ξ| - Real.pi))| * |generalizedMeyerScalingProfile a θ (ξ / 2)|
      ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Integrability of `generalizedMeyerWaveletProfile a θ` on `ℝ`. -/
theorem integrable_generalizedMeyerWaveletProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Integrable (generalizedMeyerWaveletProfile a θ) volume := by
  have hintOn : IntegrableOn (generalizedMeyerWaveletProfile a θ)
      (Set.Icc (-(2 * (Real.pi + a))) (2 * (Real.pi + a))) volume :=
    (continuous_generalizedMeyerWaveletProfile hθ).continuousOn.integrableOn_Icc
  refine (hintOn.integrable_indicator measurableSet_Icc).congr (.of_forall fun ξ ↦ ?_)
  by_cases hmem : ξ ∈ Set.Icc (-(2 * (Real.pi + a))) (2 * (Real.pi + a))
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem]
    exact (generalizedMeyerWaveletProfile_eq_zero_of_abs_ge hθ
      (lt_of_not_ge fun hle ↦ hmem (abs_le.mp hle)).le).symm

/-- Square-integrability of `generalizedMeyerWaveletProfile a θ` on `ℝ`. -/
theorem memLp_two_generalizedMeyerWaveletProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    MemLp (generalizedMeyerWaveletProfile a θ) 2 volume := by
  have hint := integrable_generalizedMeyerWaveletProfile hθ
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  refine hint.norm.mono' (hint.aestronglyMeasurable.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_generalizedMeyerWaveletProfile_le_one hθ ξ)

end LowPassAndWaveletProfile

/-! ### 6. Generalized Meyer mother wavelet, Hilbert basis, and Fourier identities -/

section MotherWavelet

/-- The canonical generalized Meyer mother wavelet `ψ ∈ L²(ℝ, ℂ)`, obtained from
`mallatMotherWavelet (generalizedMeyerMRA hθ)`. -/
def generalizedMeyerMotherWavelet {a : ℝ} {θ : ℝ → ℝ} (hθ : IsGeneralizedMeyerCutoff a θ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  mallatMotherWavelet (generalizedMeyerMRA hθ)

/-- Definitional unfolding of `generalizedMeyerMotherWavelet`. -/
theorem generalizedMeyerMotherWavelet_def {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    generalizedMeyerMotherWavelet hθ = mallatMotherWavelet (generalizedMeyerMRA hθ) := by rfl

/-- The **generalized Meyer wavelet Hilbert basis** of `L²(ℝ, ℂ)` indexed by `(k, n) : ℤ × ℤ`. -/
def generalizedMeyerWaveletHilbertBasis {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  mallatWaveletHilbertBasis (generalizedMeyerMRA hθ)

/-- Definitional unfolding of `generalizedMeyerWaveletHilbertBasis`. -/
theorem generalizedMeyerWaveletHilbertBasis_def {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    generalizedMeyerWaveletHilbertBasis hθ =
      mallatWaveletHilbertBasis (generalizedMeyerMRA hθ) := by rfl

/-- Evaluation of `generalizedMeyerWaveletHilbertBasis hθ` at `(k, n) : ℤ × ℤ` is
`dyadicAtomLp (generalizedMeyerMotherWavelet hθ) k n`. -/
@[simp, grind =]
theorem coe_generalizedMeyerWaveletHilbertBasis {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (k n : ℤ) :
    generalizedMeyerWaveletHilbertBasis hθ (k, n) =
      dyadicAtomLp (generalizedMeyerMotherWavelet hθ) k n :=
  coe_mallatWaveletHilbertBasis (generalizedMeyerMRA hθ) k n

/-- The dyadic wavelet family `{(k, n) ↦ dyadicAtomLp (generalizedMeyerMotherWavelet hθ) k n}`
is orthonormal in `L²(ℝ, ℂ)`. -/
theorem orthonormal_dyadicAtomLp_generalizedMeyerMotherWavelet {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Orthonormal ℂ (fun kn : ℤ × ℤ ↦ dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) := by
  rw [orthonormal_iff_ite]; intro u v
  rw [← coe_generalizedMeyerWaveletHilbertBasis hθ u.1 u.2,
    ← coe_generalizedMeyerWaveletHilbertBasis hθ v.1 v.2]
  exact orthonormal_iff_ite.mp (generalizedMeyerWaveletHilbertBasis hθ).orthonormal u v

/-- **Generalized Meyer wavelet expansion**: every `f ∈ L²(ℝ, ℂ)` admits the unconditional `L²`
series expansion in `dyadicAtomLp (generalizedMeyerMotherWavelet hθ) k n`. -/
theorem hasSum_generalizedMeyerWaveletHilbertBasis {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun kn : ℤ × ℤ ↦
      ⟪dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2, f⟫_ℂ •
        dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) f := by
  refine ((generalizedMeyerWaveletHilbertBasis hθ).hasSum_repr f).congr_fun fun kn ↦ ?_
  rw [HilbertBasis.repr_apply_apply, coe_generalizedMeyerWaveletHilbertBasis hθ kn.1 kn.2]

private lemma star_lowPass_mul_scalingProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (η : ℝ) :
    star (generalizedMeyerLowPassFilter a θ (η / 2 + Real.pi)) *
        (generalizedMeyerScalingProfile a θ (η / 2) : ℂ) =
      (generalizedMeyerWaveletProfile a θ η : ℂ) := by
  rcases lt_or_ge (2 * (Real.pi + a)) |η| with hbig | hle
  · have hhalf : Real.pi + a < |η / 2| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    rw [generalizedMeyerScalingProfile_eq_zero_of_abs_gt a θ hhalf, Complex.ofReal_zero, mul_zero,
      generalizedMeyerWaveletProfile_eq_zero_of_abs_ge hθ hbig.le, Complex.ofReal_zero]
  · have hsum_two : generalizedMeyerLowPassFilter a θ (η / 2 + Real.pi) =
        ((generalizedMeyerScalingProfile a θ (η - 2 * Real.pi) +
          generalizedMeyerScalingProfile a θ (η + 2 * Real.pi) : ℝ) : ℂ) := by
      rw [generalizedMeyerLowPassFilter_apply]
      have hrewrite : ∀ k : ℤ,
          2 * (η / 2 + Real.pi + 2 * Real.pi * (k : ℝ)) =
            η + 2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ) := fun k ↦ by push_cast; ring
      have hvan : ∀ k : ℤ, k ∉ ({-1, 0} : Finset ℤ) →
          (generalizedMeyerScalingProfile a θ (2 * (η / 2 + Real.pi + 2 * Real.pi * (k : ℝ))) :
            ℂ) = 0 := fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; rw [hrewrite k]
        have ha3 := hθ.three_mul_lt_pi
        have hlo : -(2 * (Real.pi + a)) ≤ η := (abs_le.mp hle).1
        have hhi : η ≤ 2 * (Real.pi + a) := (abs_le.mp hle).2
        have habs : Real.pi + a ≤ |η + 2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ)| := by
          rcases lt_or_gt_of_ne hk.1 with hk_lt | hk_gt
          · have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
            push_cast
            exact (by nlinarith :
              Real.pi + a ≤ -(η + 2 * Real.pi * (2 * (k : ℝ) + 1))).trans (neg_le_abs _)
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
            push_cast
            exact (by nlinarith :
              Real.pi + a ≤ η + 2 * Real.pi * (2 * (k : ℝ) + 1)).trans (le_abs_self _)
        rw [generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ habs, Complex.ofReal_zero]
      rw [tsum_eq_sum hvan, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0} : Finset ℤ)),
        Finset.sum_singleton, hrewrite (-1), hrewrite 0, Complex.ofReal_add]
      congr 2 <;> push_cast <;> ring_nf
    rw [hsum_two, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 1
    have ha3 := hθ.three_mul_lt_pi
    have hcos_sin : ∀ x : ℝ, Real.cos (θ (-x)) = Real.sin (θ x) := fun x ↦ by
      rw [show θ (-x) = Real.pi / 2 - θ x by linarith [hθ.add_neg x], Real.cos_pi_div_two_sub]
    suffices hnonneg : ∀ r : ℝ, 0 ≤ r → r ≤ 2 * (Real.pi + a) →
        (generalizedMeyerScalingProfile a θ (r - 2 * Real.pi) +
          generalizedMeyerScalingProfile a θ (r + 2 * Real.pi)) *
          generalizedMeyerScalingProfile a θ (r / 2) =
            generalizedMeyerWaveletProfile a θ r by
      rcases le_total 0 η with hpos | hneg
      · exact hnonneg η hpos (le_of_abs_le hle)
      · rw [show η - 2 * Real.pi = -(-η + 2 * Real.pi) by ring,
          show η + 2 * Real.pi = -(-η - 2 * Real.pi) by ring,
          show η / 2 = -(-η / 2) by ring,
          generalizedMeyerScalingProfile_even, generalizedMeyerScalingProfile_even,
          generalizedMeyerScalingProfile_even, add_comm,
          hnonneg (-η) (neg_nonneg.mpr hneg) (by simpa only [abs_of_nonpos hneg] using hle),
          generalizedMeyerWaveletProfile_even]
    intro r hr0 hr2
    rw [generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ
      ((by linarith : Real.pi + a ≤ r + 2 * Real.pi).trans (le_abs_self _)), add_zero]
    rcases le_or_gt r (Real.pi - a) with hr1 | hr1
    · rw [generalizedMeyerScalingProfile_eq_zero_of_abs_ge hθ
        ((by linarith : Real.pi + a ≤ -(r - 2 * Real.pi)).trans (neg_le_abs _)), zero_mul,
        generalizedMeyerWaveletProfile_eq_zero_of_abs_le hθ (by rw [abs_of_nonneg hr0]; exact hr1)]
    · rcases le_or_gt r (Real.pi + a) with hr_mid | hr_hi
      · have hbrm : generalizedMeyerScalingProfile a θ (r - 2 * Real.pi) =
            Real.sin (θ (r - Real.pi)) := by
          rw [generalizedMeyerScalingProfile_eq_cos hθ, abs_of_nonpos (by linarith),
            show -(r - 2 * Real.pi) - Real.pi = -(r - Real.pi) by ring, hcos_sin]
        have hbh : generalizedMeyerScalingProfile a θ (r / 2) = 1 :=
          generalizedMeyerScalingProfile_eq_one_of_abs_le hθ
            (by rw [abs_of_nonneg (by positivity)]; linarith)
        rw [hbrm, hbh, mul_one, generalizedMeyerWaveletProfile_eq_sin_of_le hθ
          (by rw [abs_of_nonneg hr0]; exact hr_mid), abs_of_nonneg hr0]
      · rw [generalizedMeyerScalingProfile_eq_one_of_abs_le hθ
          (abs_le.mpr ⟨by linarith, by linarith⟩), one_mul,
          generalizedMeyerWaveletProfile_apply, abs_of_nonneg hr0,
          hθ.eq_pi_div_two_of_ge (by linarith), Real.sin_pi_div_two, one_mul]

/-- Angular-frequency Bochner–Plancherel transform of the generalized Meyer mother wavelet:
`(𝓕_B ψ)(η) = (√(2π))⁻¹ * exp (-i η / 2) * generalizedMeyerWaveletProfile a θ η` a.e. -/
theorem bochnerPlancherelEquiv_generalizedMeyerMotherWavelet {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    ∀ᵐ η ∂volume,
      (Lp.bochnerPlancherelEquiv ℝ ℂ (generalizedMeyerMotherWavelet hθ)) η =
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(η : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile a θ η : ℂ) := by
  let M := generalizedMeyerMRA hθ
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0))
  have h1 := (measurePreserving_add_right (volume : Measure ℝ) Real.pi).quasiMeasurePreserving.ae
    (mraLowPassFilter_generalizedMeyerMRA_ae_eq hθ)
  filter_upwards [hq.ae (ae_bochnerPlancherelEquiv_two_mul_wavelet M),
    hq.ae (mraHighPassFilter_ae_eq_canonicalHighPass M), hq.ae h1,
    hq.ae_eq_comp (bochnerPlancherelEquiv_generalizedMeyerScalingLp hθ)] with
    η h2 hc hm hφ
  simp only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div,
    mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h2 hc hm hφ
  rw [generalizedMeyerMotherWavelet_def, h2, hc, canonicalHighPass_apply, hm, hφ,
    show -((η / 2 : ℝ) : ℂ) * Complex.I = -(η : ℂ) * Complex.I / 2 by push_cast; ring]
  calc Complex.exp (-(η : ℂ) * Complex.I / 2) *
        star (generalizedMeyerLowPassFilter a θ (η / 2 + Real.pi)) *
        ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          (generalizedMeyerScalingProfile a θ (η / 2) : ℂ))
      = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * Complex.exp (-(η : ℂ) * Complex.I / 2) *
          (star (generalizedMeyerLowPassFilter a θ (η / 2 + Real.pi)) *
            (generalizedMeyerScalingProfile a θ (η / 2) : ℂ)) := by ring
    _ = _ := by rw [star_lowPass_mul_scalingProfile hθ]

/-- Explicit inverse-Fourier formula for the generalized Meyer mother wavelet on `ℝ`:
`ψ(x) = (2π)⁻¹ * angularInvFourier (η ↦ exp (-i η / 2) * b_wavelet(η)) x`. -/
def generalizedMeyerMotherFun (a : ℝ) (θ : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) * angularInvFourier
    (fun η ↦ Complex.exp (-(η : ℂ) * Complex.I / 2) * (generalizedMeyerWaveletProfile a θ η : ℂ))
    (x : ℂ)

/-- Definitional unfolding of `generalizedMeyerMotherFun`. -/
theorem generalizedMeyerMotherFun_def (a : ℝ) (θ : ℝ → ℝ) (x : ℝ) :
    generalizedMeyerMotherFun a θ x =
      ((2 * Real.pi : ℂ)⁻¹) * angularInvFourier
        (fun η ↦ Complex.exp (-(η : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile a θ η : ℂ))
        (x : ℂ) := by rfl

/-- Evaluation formula for `generalizedMeyerMotherFun`. -/
@[simp, grind =]
theorem generalizedMeyerMotherFun_apply (a : ℝ) (θ : ℝ → ℝ) (x : ℝ) :
    generalizedMeyerMotherFun a θ x =
      ((2 * Real.pi : ℂ)⁻¹) * angularInvFourier
        (fun η ↦ Complex.exp (-(η : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile a θ η : ℂ))
        (x : ℂ) := by rfl

private lemma integrable_generalizedMeyerMotherKernel {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Integrable (fun η : ℝ ↦
      Complex.exp (-(η : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ η : ℂ)) volume := by
  have hmeas : AEStronglyMeasurable (fun η : ℝ ↦
      Complex.exp (-(η : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ η : ℂ)) volume :=
    ((Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp
        (continuous_generalizedMeyerWaveletProfile hθ))).aestronglyMeasurable
  refine (integrable_generalizedMeyerWaveletProfile hθ).norm.mono' hmeas (.of_forall fun η ↦ ?_)
  rw [norm_mul, show -(η : ℂ) * Complex.I / 2 = ((-η / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

private lemma integrable_generalizedMeyerMotherSpectrum {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    Integrable (fun η : ℝ ↦
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (Complex.exp (-(η : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ η : ℂ))) volume :=
  (integrable_generalizedMeyerMotherKernel hθ).const_mul _

private lemma memLp_two_generalizedMeyerMotherSpectrum {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    MemLp (fun η : ℝ ↦
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (Complex.exp (-(η : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ η : ℂ))) 2 volume := by
  have hint := integrable_generalizedMeyerMotherSpectrum hθ
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  have hsq : Integrable (fun η : ℝ ↦
      (2 * Real.pi)⁻¹ * ‖generalizedMeyerWaveletProfile a θ η‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm
      (memLp_two_generalizedMeyerWaveletProfile hθ).aestronglyMeasurable).mp
      (memLp_two_generalizedMeyerWaveletProfile hθ)).const_mul _
  refine hsq.congr (.of_forall fun η ↦ ?_); dsimp only
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    show -(η : ℂ) * Complex.I / 2 = ((-η / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, mul_pow, inv_pow,
    Real.sq_sqrt Real.two_pi_pos.le]

/-- Continuity of `generalizedMeyerMotherFun a θ` on `ℝ`. -/
theorem continuous_generalizedMeyerMotherFun {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) : Continuous (generalizedMeyerMotherFun a θ) := by
  have hsupp : ∀ᵐ η ∂volume, 2 * (Real.pi + a) < |η| →
      Complex.exp (-(η : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ η : ℂ) = 0 := .of_forall fun η hlt ↦ by
    simp only [generalizedMeyerWaveletProfile_eq_zero_of_abs_ge hθ hlt.le,
      Complex.ofReal_zero, mul_zero]
  exact continuous_const.mul
    ((differentiable_angularInvFourier_of_support
      (integrable_generalizedMeyerMotherKernel hθ) hsupp).continuous.comp
      Complex.continuous_ofReal)

/-- Almost-everywhere representative of the generalized Meyer mother wavelet:
`generalizedMeyerMotherWavelet hθ` agrees a.e. with `generalizedMeyerMotherFun a θ`. -/
theorem coeFn_generalizedMeyerMotherWavelet {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    (generalizedMeyerMotherWavelet hθ : ℝ → ℂ) =ᵐ[volume] generalizedMeyerMotherFun a θ := by
  have hS_int := integrable_generalizedMeyerMotherSpectrum hθ
  have hS_mem := memLp_two_generalizedMeyerMotherSpectrum hθ
  have hlp_eq : Lp.bochnerPlancherelEquiv ℝ ℂ (generalizedMeyerMotherWavelet hθ) =
      hS_mem.toLp (fun η : ℝ ↦
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * (Complex.exp (-(η : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile a θ η : ℂ))) := by
    refine Lp.ext (Filter.EventuallyEq.trans ?_ hS_mem.coeFn_toLp.symm)
    filter_upwards [bochnerPlancherelEquiv_generalizedMeyerMotherWavelet hθ] with η hη
    simpa only [mul_assoc] using hη
  have hψ_eq : generalizedMeyerMotherWavelet hθ =
      (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hS_mem.toLp _) := by
    rw [← hlp_eq, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm_apply_apply]
  rw [hψ_eq]
  filter_upwards [hS_int.coeFn_bochnerPlancherelEquiv_symm_toLp hS_mem] with x hx
  rw [hx, bochnerFourierInv_const_mul, generalizedMeyerMotherFun_apply,
    angularInvFourier_ofReal_eq_sqrt_two_pi_mul_bochnerFourierInv]
  exact inv_sqrt_two_pi_mul_cancel _

/-- `generalizedMeyerMotherFun a θ` belongs to `L²(ℝ, ℂ)` when `IsGeneralizedMeyerCutoff a θ`. -/
theorem memLp_two_generalizedMeyerMotherFun {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    MemLp (generalizedMeyerMotherFun a θ) 2 volume :=
  (Lp.memLp (generalizedMeyerMotherWavelet hθ)).ae_eq (coeFn_generalizedMeyerMotherWavelet hθ)

/-- The `L²` equivalence class of `generalizedMeyerMotherFun a θ` equals
`generalizedMeyerMotherWavelet hθ`. -/
theorem toLp_generalizedMeyerMotherFun {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) :
    (memLp_two_generalizedMeyerMotherFun hθ).toLp (generalizedMeyerMotherFun a θ) =
      generalizedMeyerMotherWavelet hθ :=
  Lp.ext ((memLp_two_generalizedMeyerMotherFun hθ).coeFn_toLp.trans
    (coeFn_generalizedMeyerMotherWavelet hθ).symm)

/-- Equivalent `angularFourierScaled` representation of `generalizedMeyerMotherFun`:
`generalizedMeyerMotherFun a θ x = angularFourierScaled (ξ ↦ exp (i ξ / 2) * b_wavelet(ξ)) x`. -/
theorem generalizedMeyerMotherFun_eq_angularFourierScaled (a : ℝ) (θ : ℝ → ℝ) (x : ℝ) :
    generalizedMeyerMotherFun a θ x =
      angularFourierScaled
        (fun ξ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile a θ ξ : ℂ)) x := by
  rw [generalizedMeyerMotherFun_apply, angularInvFourier_apply, angularFourierScaled_apply]
  congr 1; rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [Complex.ofReal_neg, neg_neg, generalizedMeyerWaveletProfile_even]
  congr 2; ring

/-- The generalized Meyer mother wavelet function `generalizedMeyerMotherFun a θ` is real-valued
everywhere on `ℝ`. -/
theorem generalizedMeyerMotherFun_im_eq_zero (a : ℝ) (θ : ℝ → ℝ) (x : ℝ) :
    (generalizedMeyerMotherFun a θ x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, generalizedMeyerMotherFun_apply, angularInvFourier_apply,
    map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, ← integral_conj]
  congr 1; rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  have h1 : (starRingEnd ℂ) (Complex.exp (-((-η : ℝ) : ℂ) * Complex.I / 2)) =
      Complex.exp (-(η : ℂ) * Complex.I / 2) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast; ring
  have h2 : (starRingEnd ℂ) (Complex.exp (Complex.I * ((-η : ℝ) : ℂ) * (x : ℂ))) =
      Complex.exp (Complex.I * (η : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  simp only [map_mul, Complex.conj_ofReal, generalizedMeyerWaveletProfile_even, h1, h2]

private lemma inv_sqrt_two_pi_sq :
    ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ := by
  rw [Complex.ofReal_inv, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt Real.two_pi_pos.le, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Pointwise `angularFourierScaled` inversion for the generalized Meyer mother wavelet whenever
`generalizedMeyerMotherFun a θ` is integrable on `ℝ`. -/
theorem angularFourierScaled_generalizedMeyerMotherFun {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (hψ₁ : Integrable (generalizedMeyerMotherFun a θ) volume)
    (η : ℝ) :
    angularFourierScaled (generalizedMeyerMotherFun a θ) η =
      ((2 * Real.pi : ℂ)⁻¹) *
        (Complex.exp (-(η : ℂ) * Complex.I / 2) * (generalizedMeyerWaveletProfile a θ η : ℂ)) := by
  have hae_L2 : (⇑(angularFourierL2 ((memLp_two_generalizedMeyerMotherFun hθ).toLp
      (generalizedMeyerMotherFun a θ))) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ ((2 * Real.pi : ℂ)⁻¹) *
        (Complex.exp (-(t : ℂ) * Complex.I / 2) * (generalizedMeyerWaveletProfile a θ t : ℂ)) := by
    rw [toLp_generalizedMeyerMotherFun hθ, angularFourierL2_apply]
    filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
      (Lp.bochnerPlancherelEquiv ℝ ℂ (generalizedMeyerMotherWavelet hθ)),
      bochnerPlancherelEquiv_generalizedMeyerMotherWavelet hθ] with t ht1 ht2
    rw [ht1, Pi.smul_apply, smul_eq_mul, ht2, ← mul_assoc, ← mul_assoc,
      inv_sqrt_two_pi_sq, mul_assoc]
  have hae := (coeFn_angularFourierL2_toLp hψ₁ (memLp_two_generalizedMeyerMotherFun hθ)).symm.trans
    hae_L2
  have hcont_lhs : Continuous (angularFourierScaled (generalizedMeyerMotherFun a θ)) := by
    rw [show angularFourierScaled (generalizedMeyerMotherFun a θ) =
        fun t ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          (((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
            (𝓕 (generalizedMeyerMotherFun a θ) ((2 * Real.pi)⁻¹ • t))) from funext fun t ↦ by
      rw [angularFourierScaled_eq_inv_sqrt_two_pi_mul_bochnerFourier,
        bochnerFourier_eq_smul_fourier]]
    have hcont_f : Continuous
        (fun t : ℝ ↦ 𝓕 (generalizedMeyerMotherFun a θ) ((2 * Real.pi)⁻¹ • t)) :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hψ₁).comp (continuous_id.const_smul ((2 * Real.pi)⁻¹ : ℝ))
    exact continuous_const.mul
      (hcont_f.const_smul ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ))
  have hcont_rhs : Continuous (fun t : ℝ ↦ ((2 * Real.pi : ℂ)⁻¹) *
      (Complex.exp (-(t : ℂ) * Complex.I / 2) * (generalizedMeyerWaveletProfile a θ t : ℂ))) :=
    continuous_const.mul ((Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_generalizedMeyerWaveletProfile hθ)))
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hae hcont_lhs hcont_rhs) η

/-- Pointwise `angularInvFourier` formula for the generalized Meyer mother wavelet whenever
`generalizedMeyerMotherFun a θ` is integrable on `ℝ`:
`angularInvFourier (generalizedMeyerMotherFun a θ) ξ = exp (i ξ / 2) * b_wavelet(ξ)`. -/
theorem angularInvFourier_generalizedMeyerMotherFun {a : ℝ} {θ : ℝ → ℝ}
    (hθ : IsGeneralizedMeyerCutoff a θ) (hψ₁ : Integrable (generalizedMeyerMotherFun a θ) volume)
    (ξ : ℝ) :
    angularInvFourier (generalizedMeyerMotherFun a θ) (ξ : ℂ) =
      Complex.exp ((ξ : ℂ) * Complex.I / 2) * (generalizedMeyerWaveletProfile a θ ξ : ℂ) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hrel : angularInvFourier (generalizedMeyerMotherFun a θ) (ξ : ℂ) =
      (2 * Real.pi : ℂ) * angularFourierScaled (generalizedMeyerMotherFun a θ) (-ξ) := by
    rw [angularInvFourier_apply, angularFourierScaled_apply, ← mul_assoc,
      mul_inv_cancel₀ h2pi, one_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]; congr 2; ring
  rw [hrel, angularFourierScaled_generalizedMeyerMotherFun hθ hψ₁ (-ξ), ← mul_assoc,
    mul_inv_cancel₀ h2pi, one_mul, Complex.ofReal_neg, neg_neg,
    generalizedMeyerWaveletProfile_even]

end MotherWavelet

end MeasureTheory
