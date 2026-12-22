module

public import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.Basic

import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.Sufficiency
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted $L^s(\mu)$-Averaging Domains: Exponent Monotonicity, Local $A_r$, and Connected Unions

This module introduces the domain-restricted Muckenhoupt $A_p(\Omega)$ characteristic and weight
predicate (`MeasureTheory.muckenhouptConstOn`, `MeasureTheory.IsMuckenhouptWeightOn`), proves
general-measure exponent monotonicity (`MeasureTheory.IsLsAveraging.mono_exponent`, $1 \le t \le s$,
requiring no $A_r$ weight assumption) and overlapping union closure under positive intersection
measure (`MeasureTheory.isLsAveraging_union_of_measure_inter_pos`), establishes binary, finite, and
mixed-exponent connected union closure for domain-local $A_r$ weights, and retains the global-$A_r$
and unweighted Haar counterparts.

## Main declarations

- `MeasureTheory.muckenhouptConstOn`, `MeasureTheory.muckenhouptConstOn_def`,
  `MeasureTheory.mul_rpow_setLAverage_le_muckenhouptConstOn`,
  `MeasureTheory.muckenhouptConstOn_le_iff`, `MeasureTheory.muckenhouptConstOn_mono`,
  `MeasureTheory.muckenhouptConstOn_le_muckenhouptConst`,
  `MeasureTheory.muckenhouptConstOn_congr_ae`: domain-restricted Muckenhoupt characteristic
  $[w]_{A_p(\mu, \Omega)}$ and API.
- `MeasureTheory.IsMuckenhouptWeightOn`, `MeasureTheory.isMuckenhouptWeightOn_def`,
  `MeasureTheory.isMuckenhouptWeightOn_iff`, `MeasureTheory.IsMuckenhouptWeightOn.one_lt`,
  `MeasureTheory.IsMuckenhouptWeightOn.mono`,
  `MeasureTheory.IsMuckenhouptWeight.isMuckenhouptWeightOn`,
  `MeasureTheory.IsMuckenhouptWeightOn.congr_ae`, `MeasureTheory.isMuckenhouptWeightOn_const`,
  `MeasureTheory.IsMuckenhouptWeightOn.withDensity_ball_pos`: domain-restricted $A_p(\Omega)$
  weight predicate (`1 < p`) and API.
- `MeasureTheory.IsLsAveraging.mono_exponent`: general-measure exponent monotonicity
  ($L^s(\nu) \subseteq L^t(\nu)$ for $1 \le t \le s$).
- `MeasureTheory.isLsAveraging_union_of_measure_inter_pos`: general-measure binary union closure
  when $0 < \nu(G_1 \cap G_2)$.
- `MeasureTheory.isLsAveraging_union_of_isMuckenhouptWeightOn`,
  `MeasureTheory.isLsAveraging_biUnion_of_isMuckenhouptWeightOn`,
  `MeasureTheory.isLsAveraging_biUnion_min_of_isMuckenhouptWeightOn`: binary, finite, and
  mixed-exponent connected union closure for domain-local $A_r(\bigcup G_i)$ weights (`1 < r`).
- `MeasureTheory.IsLsAveraging.mono_exponent_of_isMuckenhouptWeight`,
  `MeasureTheory.IsLsAveraging.mono_exponent_haar`,
  `MeasureTheory.isLsAveraging_union_of_nonempty_inter`,
  `MeasureTheory.isLsAveraging_biUnion_of_isConnected`,
  `MeasureTheory.isLsAveraging_biUnion_min_of_isConnected`: global-$A_r$ and unweighted Haar
  statements on finite-dimensional real normed spaces.

## References

* Shusen Ding, Dylan Helliwell, Gavin Pandya, Arya Yae, *Further Study on Domains and
  Quasihyperbolic Distances*, arXiv:2207.08039 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Domain-Restricted Muckenhoupt $A_p(\Omega)$ Characteristics and Weights -/

section LocalMuckenhoupt

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The domain-restricted Muckenhoupt $A_p(\mu, \Omega)$ characteristic `[w]_{A_p(μ, Ω)}` of
`w : X → ℝ≥0∞`, taking the supremum over all open balls `ball x r ⊆ Ω` (`0 < r`). -/
@[expose]
noncomputable def muckenhouptConstOn (μ : Measure X) (p : ℝ) (Ω : Set X) (w : X → ℝ≥0∞) :
    ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r) (_ : ball x r ⊆ Ω),
    (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)

/-- Definitional unfolding of `MeasureTheory.muckenhouptConstOn`. -/
theorem muckenhouptConstOn_def (μ : Measure X) (p : ℝ) (Ω : Set X) (w : X → ℝ≥0∞) :
    muckenhouptConstOn μ p Ω w = ⨆ (x : X) (r : ℝ) (_ : 0 < r) (_ : ball x r ⊆ Ω),
      (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
  rfl

/-- Every open ball `ball x r ⊆ Ω` (`0 < r`) has $A_p$ average product at most
`muckenhouptConstOn μ p Ω w`. -/
theorem mul_rpow_setLAverage_le_muckenhouptConstOn (μ : Measure X) (p : ℝ) (Ω : Set X)
    (w : X → ℝ≥0∞) {x : X} {r : ℝ} (hr : 0 < r) (hB : ball x r ⊆ Ω) :
    (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤
      muckenhouptConstOn μ p Ω w :=
  le_iSup_of_le x (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hB le_rfl)))

/-- Universal ball-product bound characterization of `MeasureTheory.muckenhouptConstOn`. -/
theorem muckenhouptConstOn_le_iff {μ : Measure X} {p : ℝ} {Ω : Set X} {w : X → ℝ≥0∞}
    {K : ℝ≥0∞} :
    muckenhouptConstOn μ p Ω w ≤ K ↔ ∀ (x : X) {r : ℝ}, 0 < r → ball x r ⊆ Ω →
      (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤ K :=
  ⟨fun h _ _ hr hB ↦ (mul_rpow_setLAverage_le_muckenhouptConstOn μ p Ω w hr hB).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup₂_le fun hr hB ↦ h x hr hB⟩

/-- Subset monotonicity of `muckenhouptConstOn` (`G ⊆ Ω`). -/
theorem muckenhouptConstOn_mono (μ : Measure X) (p : ℝ) {G Ω : Set X} (hsub : G ⊆ Ω)
    (w : X → ℝ≥0∞) :
    muckenhouptConstOn μ p G w ≤ muckenhouptConstOn μ p Ω w :=
  muckenhouptConstOn_le_iff.mpr fun _ _ hr hB ↦
    mul_rpow_setLAverage_le_muckenhouptConstOn μ p Ω w hr (hB.trans hsub)

/-- Every domain-restricted Muckenhoupt characteristic `muckenhouptConstOn μ p Ω w` is bounded
above by the global characteristic `muckenhouptConst μ p w`. -/
theorem muckenhouptConstOn_le_muckenhouptConst (μ : Measure X) (p : ℝ) (Ω : Set X)
    (w : X → ℝ≥0∞) :
    muckenhouptConstOn μ p Ω w ≤ muckenhouptConst μ p w :=
  muckenhouptConstOn_le_iff.mpr fun x _ hr _ ↦
    mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr

/-- Almost-everywhere congruence of `muckenhouptConstOn` on `μ.restrict Ω`. -/
theorem muckenhouptConstOn_congr_ae {μ : Measure X} {p : ℝ} {Ω : Set X} {w₁ w₂ : X → ℝ≥0∞}
    (h : w₁ =ᵐ[μ.restrict Ω] w₂) :
    muckenhouptConstOn μ p Ω w₁ = muckenhouptConstOn μ p Ω w₂ := by
  rw [muckenhouptConstOn_def, muckenhouptConstOn_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr fun hB ↦ ?_
  have hr : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_mono (Measure.restrict_mono hB le_rfl) h
  have hrp : (fun y ↦ w₁ y ^ (-(1 / (p - 1)))) =ᵐ[μ.restrict (ball x r)]
      (fun y ↦ w₂ y ^ (-(1 / (p - 1)))) := hr.mono fun y hy ↦ by dsimp; rw [hy]
  rw [laverage_congr hr, laverage_congr hrp]

/-- A weight `w : X → ℝ≥0∞` satisfies the domain-restricted Muckenhoupt $A_p(\Omega)$ condition
with respect to `μ` if `1 < p`, `w` is `(μ.restrict Ω)`-almost everywhere measurable,
`0 < w x < ∞` `(μ.restrict Ω)`-almost everywhere, and `muckenhouptConstOn μ p Ω w < ∞`. -/
@[expose]
def IsMuckenhouptWeightOn (μ : Measure X) (p : ℝ) (Ω : Set X) (w : X → ℝ≥0∞) : Prop :=
  1 < p ∧ AEMeasurable w (μ.restrict Ω) ∧ (∀ᵐ x ∂μ.restrict Ω, 0 < w x ∧ w x < ∞) ∧
    muckenhouptConstOn μ p Ω w < ∞

/-- Definitional unfolding of `MeasureTheory.IsMuckenhouptWeightOn`. -/
theorem isMuckenhouptWeightOn_def (μ : Measure X) (p : ℝ) (Ω : Set X) (w : X → ℝ≥0∞) :
    IsMuckenhouptWeightOn μ p Ω w = (1 < p ∧ AEMeasurable w (μ.restrict Ω) ∧
      (∀ᵐ x ∂μ.restrict Ω, 0 < w x ∧ w x < ∞) ∧ muckenhouptConstOn μ p Ω w < ∞) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsMuckenhouptWeightOn`. -/
theorem isMuckenhouptWeightOn_iff {μ : Measure X} {p : ℝ} {Ω : Set X} {w : X → ℝ≥0∞} :
    IsMuckenhouptWeightOn μ p Ω w ↔ 1 < p ∧ AEMeasurable w (μ.restrict Ω) ∧
      (∀ᵐ x ∂μ.restrict Ω, 0 < w x ∧ w x < ∞) ∧ muckenhouptConstOn μ p Ω w < ∞ :=
  Iff.rfl

/-- Every domain-restricted Muckenhoupt weight exponent satisfies `1 < p`. -/
theorem IsMuckenhouptWeightOn.one_lt {μ : Measure X} {p : ℝ} {Ω : Set X} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptWeightOn μ p Ω w) : 1 < p :=
  h.1

/-- Subset restriction of `IsMuckenhouptWeightOn` (`G ⊆ Ω`). -/
theorem IsMuckenhouptWeightOn.mono {μ : Measure X} {p : ℝ} {G Ω : Set X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeightOn μ p Ω w) (hsub : G ⊆ Ω) :
    IsMuckenhouptWeightOn μ p G w :=
  ⟨hw.1, hw.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    ae_mono (Measure.restrict_mono hsub le_rfl) hw.2.2.1,
    (muckenhouptConstOn_mono μ p hsub w).trans_lt hw.2.2.2⟩

/-- Every global $A_p(\mu)$ weight (`1 < p`) restricts to an $A_p(\Omega)$ weight on every subset
`Ω`. -/
theorem IsMuckenhouptWeight.isMuckenhouptWeightOn {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) (Ω : Set X) :
    IsMuckenhouptWeightOn μ p Ω w :=
  ⟨hp, hw.1.restrict, ae_restrict_of_ae hw.2.1,
    (muckenhouptConstOn_le_muckenhouptConst μ p Ω w).trans_lt hw.2.2⟩

/-- Almost-everywhere congruence of `IsMuckenhouptWeightOn` on `μ.restrict Ω`. -/
theorem IsMuckenhouptWeightOn.congr_ae {μ : Measure X} {p : ℝ} {Ω : Set X} {w₁ w₂ : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeightOn μ p Ω w₁) (heq : w₁ =ᵐ[μ.restrict Ω] w₂) :
    IsMuckenhouptWeightOn μ p Ω w₂ :=
  ⟨hw.1, hw.2.1.congr heq, by filter_upwards [hw.2.2.1, heq] with x hx hxw; rwa [← hxw],
    muckenhouptConstOn_congr_ae heq ▸ hw.2.2.2⟩

/-- Every positive finite constant `c : ℝ≥0∞` (`0 < c < ∞`) defines a domain-restricted
$A_p(\Omega)$ weight (`1 < p`) on any set `Ω`. -/
theorem isMuckenhouptWeightOn_const (μ : Measure X) [OpensMeasurableSpace X] {p : ℝ} (hp : 1 < p)
    (Ω : Set X) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptWeightOn μ p Ω (fun _ ↦ c) :=
  (isMuckenhouptWeight_const μ hp hc₀ hc_top).isMuckenhouptWeightOn hp Ω

/-- For `w ∈ A_p(Ω)`, every open ball `ball x r ⊆ Ω` of positive `μ`-measure has positive
`μ.withDensity w` mass. -/
theorem IsMuckenhouptWeightOn.withDensity_ball_pos [OpensMeasurableSpace X] {μ : Measure X}
    {p : ℝ} {Ω : Set X} {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeightOn μ p Ω w) {x : X} {r : ℝ}
    (hB : ball x r ⊆ Ω) (hB₀ : 0 < μ (ball x r)) :
    0 < (μ.withDensity w) (ball x r) := by
  have hsub_meas : (μ.restrict Ω).restrict (ball x r) = μ.restrict (ball x r) := by
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hB]
  have hB₀' : 0 < (μ.restrict Ω) (ball x r) := by
    rwa [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hB]
  have hpos := MeasureTheory.withDensity_ball_pos hw.2.1 (hw.2.2.1.mono fun _ h ↦ h.1) hB₀'
  rw [withDensity_apply w measurableSet_ball] at hpos ⊢
  rwa [hsub_meas] at hpos

end LocalMuckenhoupt

/-! ### 2. General-Measure Exponent Monotonicity ($1 \le t \le s$) -/

section GeneralMonotonicity

private noncomputable def signedRpow (θ y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ θ else -((-y) ^ θ)

private lemma continuous_signedRpow {θ : ℝ} (hθ : 0 < θ) : Continuous (signedRpow θ) := by
  refine Continuous.if_le
    (continuous_id.rpow_const fun _ ↦ Or.inr hθ.le)
    ((continuous_neg.rpow_const fun _ ↦ Or.inr hθ.le).neg)
    continuous_const continuous_id fun x hx ↦ ?_
  have hx0 : x = 0 := hx.symm
  subst hx0
  simp [Real.zero_rpow hθ.ne']

private lemma abs_signedRpow (θ y : ℝ) :
    |signedRpow θ y| = |y| ^ θ := by
  dsimp [signedRpow]
  split_ifs with hy
  · rw [abs_of_nonneg (Real.rpow_nonneg hy θ), abs_of_nonneg hy]
  · have hny : 0 ≤ -y := by linarith
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hny θ), abs_of_neg (not_le.mp hy)]

private lemma enorm_signedRpow {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    ‖signedRpow θ y‖ₑ = ‖y‖ₑ ^ θ := by
  rw [Real.eNorm_eq_ofReal_abs, abs_signedRpow θ, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) hθ.le]

private lemma signedRpow_mul_pos {c θ : ℝ} (hc : 0 < c) (y : ℝ) :
    signedRpow θ (c * y) = c ^ θ * signedRpow θ y := by
  dsimp [signedRpow]
  by_cases hy : 0 ≤ y
  · have hcy : 0 ≤ c * y := mul_nonneg hc.le hy
    rw [ite_eq_left hcy, ite_eq_left hy, Real.mul_rpow hc.le hy]
  · have hcy : ¬ 0 ≤ c * y := fun h ↦ hy (nonneg_of_mul_nonneg_right h hc)
    rw [ite_eq_right hcy, ite_eq_right hy, ← mul_neg c y,
      Real.mul_rpow hc.le (by linarith), mul_neg]

private lemma abs_signedRpow_sub_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (a b : ℝ) :
    |signedRpow θ a - signedRpow θ b| ≤ 2 * |a - b| ^ θ := by
  have hrpow_sub : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ^ θ - x ^ θ ≤ (y - x) ^ θ := fun hx hxy ↦ by
    have hadd := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hxy) hθ0.le hθ1
    rw [add_sub_cancel] at hadd
    linarith
  have hhalf : ∀ {x y : ℝ}, x < 0 → 0 ≤ y → |signedRpow θ x - signedRpow θ y| ≤ 2 * |x - y| ^ θ :=
    fun {x y} hx hy ↦ by
      have hnx : 0 ≤ -x := by linarith
      have h1 : (-x) ^ θ ≤ |x - y| ^ θ :=
        Real.rpow_le_rpow hnx (by rw [abs_of_nonpos (by linarith : x - y ≤ 0)]; linarith) hθ0.le
      have h2 : y ^ θ ≤ |x - y| ^ θ :=
        Real.rpow_le_rpow hy (by rw [abs_of_nonpos (by linarith : x - y ≤ 0)]; linarith) hθ0.le
      dsimp [signedRpow]
      rw [ite_eq_right (not_le.mpr hx), ite_eq_left hy,
        abs_of_nonpos (by linarith [Real.rpow_nonneg hnx θ, Real.rpow_nonneg hy θ])]
      linarith
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · dsimp [signedRpow]
    rw [ite_eq_left ha, ite_eq_left hb]
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm a b, abs_sub_comm (a ^ θ) (b ^ θ),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hθ0.le)),
        abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith [hrpow_sub ha hab, Real.rpow_nonneg (sub_nonneg.mpr hab) θ]
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hθ0.le)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith [hrpow_sub hb hba, Real.rpow_nonneg (sub_nonneg.mpr hba) θ]
  · rw [abs_sub_comm (signedRpow θ a) (signedRpow θ b), abs_sub_comm a b]
    exact hhalf (not_le.mp hb) ha
  · exact hhalf (not_le.mp ha) hb
  · dsimp [signedRpow]
    rw [ite_eq_right ha, ite_eq_right hb]
    have hna : 0 ≤ -a := by linarith
    have hnb : 0 ≤ -b := by linarith
    rw [show -((-a) ^ θ) - -((-b) ^ θ) = (-b) ^ θ - (-a) ^ θ by ring,
      show a - b = (-b) - (-a) by ring]
    rcases le_total (-a) (-b) with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hna hab hθ0.le)),
        abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith [hrpow_sub hna hab, Real.rpow_nonneg (sub_nonneg.mpr hab) θ]
    · rw [abs_sub_comm (-b) (-a), abs_sub_comm ((-b) ^ θ) ((-a) ^ θ),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hnb hba hθ0.le)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith [hrpow_sub hnb hba, Real.rpow_nonneg (sub_nonneg.mpr hba) θ]

private lemma rpow_le_one_add_self {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    r ^ θ ≤ 1 + r := by
  rcases le_total r 1 with hr1 | hr1
  · exact (Real.rpow_le_one hr hr1 hθ0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hr1 hθ1).trans (by rw [Real.rpow_one]; linarith)

/-- **General exponent monotonicity ($L^s(\nu) \subseteq L^t(\nu)$ for $1 \le t \le s$)**:
on any second-countable pseudometric measure space, every $L^s(\nu)$-averaging set $\Omega$ is
also $L^t(\nu)$-averaging whenever $1 \le t \le s$, with no weight or domain assumptions. -/
theorem IsLsAveraging.mono_exponent {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {ν : Measure X} {Ω : Set X} {s t : ℝ} (ht : 1 ≤ t) (hts : t ≤ s)
    (havg : IsLsAveraging ν Ω s) :
    IsLsAveraging ν Ω t := by
  rcases hts.eq_or_lt with rfl | hts_lt
  · exact havg
  rcases havg with ⟨hs, hΩ_top, C, hC_pos, hC⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  let θ : ℝ := t / s
  have hθ_pos : 0 < θ := div_pos ht_pos hs_pos
  have hθ_le : θ ≤ 1 := (div_le_one hs_pos).mpr hts_lt.le
  let C' : ℝ≥0 := 2 * (4 * C) ^ (s / t)
  have hC'_pos : 0 < C' := mul_pos two_pos (NNReal.rpow_pos (mul_pos (by norm_num) hC_pos))
  refine ⟨ht, hΩ_top, C', hC'_pos, fun u hu_loc ↦ ?_⟩
  let M_t : ℝ≥0∞ := ⨆ (c : X) (r : ℝ) (_ : 0 < r) (_ : ball c r ⊆ Ω),
    (⨍⁻ z in ball c r, ‖u z - ⨍ y in ball c r, u y ∂ν‖ₑ ^ t ∂ν) ^ (1 / t)
  change (⨍⁻ z in Ω, ‖u z - ⨍ y in Ω, u y ∂ν‖ₑ ^ t ∂ν) ^ (1 / t) ≤ (C' : ℝ≥0∞) * M_t
  rcases eq_or_ne (ν Ω) 0 with hΩ0 | hΩ0
  · simp [Measure.restrict_eq_zero.2 hΩ0, one_div,
      ENNReal.zero_rpow_of_pos (by positivity : 0 < t⁻¹)]
  rcases eq_or_ne M_t ⊤ with hM_top | hM_fin
  · rw [hM_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC'_pos.ne')]
    exact le_top
  have hu_Ω_meas : AEStronglyMeasurable u (ν.restrict Ω) := hu_loc.aestronglyMeasurable
  let v : ℝ → X → ℝ := fun m z ↦ signedRpow θ (u z - m)
  have hv_meas : ∀ m : ℝ, AEStronglyMeasurable (v m) (ν.restrict Ω) := fun m ↦
    (continuous_signedRpow hθ_pos).comp_aestronglyMeasurable
      (hu_Ω_meas.sub aestronglyMeasurable_const)
  have hv_loc : ∀ m : ℝ, LocallyIntegrableOn (v m) Ω ν := fun m x hx ↦ by
    obtain ⟨S, hS_nhds, hS_int⟩ := hu_loc x hx
    refine ⟨S ∩ Ω, inter_mem hS_nhds self_mem_nhdsWithin, ?_⟩
    have hS'_int : IntegrableOn u (S ∩ Ω) ν := hS_int.mono_set inter_subset_left
    have hS'_top : ν (S ∩ Ω) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hΩ_top)).ne
    have hbd_int : IntegrableOn (fun z ↦ 1 + ‖u z‖ + |m|) (S ∩ Ω) ν :=
      ((integrableOn_const hS'_top).add hS'_int.norm).add (integrableOn_const hS'_top)
    refine hbd_int.mono' ((hv_meas m).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_signedRpow θ]
    calc |u z - m| ^ θ
      _ ≤ 1 + |u z - m| := rpow_le_one_add_self (abs_nonneg _) hθ_pos.le hθ_le
      _ ≤ 1 + (‖u z‖ + |m|) := by rw [Real.norm_eq_abs]; linarith [abs_sub (u z) m]
      _ = 1 + ‖u z‖ + |m| := by ring
  have hv_ball : ∀ (m : ℝ) (x₀ : X) {r : ℝ}, 0 < r → ball x₀ r ⊆ Ω →
      (⨍⁻ z in ball x₀ r, ‖v m z - ⨍ y in ball x₀ r, v m y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) ≤
        4 * M_t ^ θ := fun m x₀ {r} hr hB ↦ by
    let B := ball x₀ r
    rcases eq_or_ne (ν B) 0 with hB0 | hB0
    · have hB0' : ν (ball x₀ r) = 0 := hB0
      have h0 : (0 : ℝ≥0∞) ^ s⁻¹ = 0 := ENNReal.zero_rpow_of_pos (by positivity)
      simp [Measure.restrict_eq_zero.2 hB0', h0]
    have hB_top : ν B ≠ ∞ := ((measure_mono hB).trans_lt (lt_top_iff_ne_top.mpr hΩ_top)).ne
    have hu_B_meas : AEStronglyMeasurable u (ν.restrict B) :=
      hu_Ω_meas.mono_measure (Measure.restrict_mono hB le_rfl)
    have hB_osc : (⨍⁻ z in B, ‖u z - ⨍ y in B, u y ∂ν‖ₑ ^ t ∂ν) ^ (1 / t) ≤ M_t :=
      le_iSup_of_le x₀ (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hB le_rfl)))
    have hu_B_int : IntegrableOn u B ν := by
      by_contra hnot
      have havg0 : ⨍ y in B, u y ∂ν = 0 := by rw [setAverage_eq, integral_undef hnot, smul_zero]
      have hinf : ∫⁻ z in B, ‖u z‖ₑ ^ t ∂ν = ⊤ := by
        by_contra hfin
        have hlt : ∫⁻ z in B, ‖u z‖ₑ ^ t ∂ν < ⊤ := lt_top_iff_ne_top.mpr hfin
        have hmem : MemLp u (ENNReal.ofReal t) (ν.restrict B) :=
          (memLp_iff_lintegral_rpow_eNorm_lt_top
            (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top hu_B_meas).mpr
            (by rwa [ENNReal.toReal_ofReal ht_pos.le])
        have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.2 hB_top
        exact hnot (hmem.integrable (ENNReal.one_le_ofReal.mpr ht))
      rw [havg0] at hB_osc
      simp only [sub_zero] at hB_osc
      rw [setLAverage_eq, hinf, ENNReal.top_div_of_ne_top hB_top,
        ENNReal.top_rpow_of_pos (by positivity)] at hB_osc
      exact hM_fin (top_unique hB_osc)
    let u_B : ℝ := ⨍ y in B, u y ∂ν
    have hmean := rpow_setLAverage_sub_setAverage_le ν B hB_top hs (v m)
      ((hv_meas m).mono_measure (Measure.restrict_mono hB le_rfl)) (signedRpow θ (u_B - m))
    have hpt : ∀ z : X, ‖v m z - signedRpow θ (u_B - m)‖ₑ ^ s ≤
        (2 : ℝ≥0∞) ^ s * ‖u z - u_B‖ₑ ^ t := fun z ↦ by
      have habs : ‖v m z - signedRpow θ (u_B - m)‖ₑ ≤ 2 * ‖u z - u_B‖ₑ ^ θ := by
        have h1 := abs_signedRpow_sub_le hθ_pos hθ_le (u z - m) (u_B - m)
        rw [show (u z - m) - (u_B - m) = u z - u_B by ring] at h1
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        calc ENNReal.ofReal |signedRpow θ (u z - m) - signedRpow θ (u_B - m)|
          _ ≤ ENNReal.ofReal (2 * |u z - u_B| ^ θ) := ENNReal.ofReal_le_ofReal h1
          _ = 2 * ENNReal.ofReal (|u z - u_B| ^ θ) := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          _ = 2 * ENNReal.ofReal |u z - u_B| ^ θ := by
              rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hθ_pos.le]
      calc ‖v m z - signedRpow θ (u_B - m)‖ₑ ^ s
        _ ≤ (2 * ‖u z - u_B‖ₑ ^ θ) ^ s := ENNReal.rpow_le_rpow habs hs_pos.le
        _ = (2 : ℝ≥0∞) ^ s * (‖u z - u_B‖ₑ ^ θ) ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le
        _ = (2 : ℝ≥0∞) ^ s * ‖u z - u_B‖ₑ ^ t := by
            rw [← ENNReal.rpow_mul, show θ * s = t by dsimp [θ]; exact div_mul_cancel₀ _ hs_pos.ne']
    have hsub_le : (⨍⁻ z in B, ‖v m z - signedRpow θ (u_B - m)‖ₑ ^ s ∂ν) ^ (1 / s) ≤
        2 * M_t ^ θ := by
      calc (⨍⁻ z in B, ‖v m z - signedRpow θ (u_B - m)‖ₑ ^ s ∂ν) ^ (1 / s)
        _ ≤ (⨍⁻ z in B, (2 : ℝ≥0∞) ^ s * ‖u z - u_B‖ₑ ^ t ∂ν) ^ (1 / s) :=
            ENNReal.rpow_le_rpow (laverage_mono_ae (.of_forall hpt)) (by positivity)
        _ = 2 * (⨍⁻ z in B, ‖u z - u_B‖ₑ ^ t ∂ν) ^ (1 / s) := by
            rw [TauCeti.laverage_const_mul (ENNReal.rpow_ne_top_of_nonneg hs_pos.le
                ENNReal.ofNat_ne_top),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]
        _ = 2 * ((⨍⁻ z in B, ‖u z - u_B‖ₑ ^ t ∂ν) ^ (1 / t)) ^ θ := by
            rw [← ENNReal.rpow_mul, show (1 / t) * θ = 1 / s by
              dsimp [θ]; field_simp [ht_pos.ne', hs_pos.ne']]
        _ ≤ 2 * M_t ^ θ := by gcongr
    exact hmean.trans ((by gcongr : 2 * (⨍⁻ z in B, ‖v m z - signedRpow θ (u_B - m)‖ₑ ^ s ∂ν) ^
      (1 / s) ≤ 2 * (2 * M_t ^ θ)).trans_eq (by ring))
  have hv_Ω : ∀ m : ℝ, (⨍⁻ z in Ω, ‖v m z - ⨍ y in Ω, v m y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) ≤
      (4 * (C : ℝ≥0∞)) * M_t ^ θ := fun m ↦ by
    have hsup : (⨍⁻ z in Ω, ‖v m z - ⨍ y in Ω, v m y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) ≤
        (C : ℝ≥0∞) * (4 * M_t ^ θ) := by
      refine (hC (v m) (hv_loc m)).trans ?_
      gcongr
      exact iSup₂_le fun c r ↦ iSup₂_le fun hr hB ↦ hv_ball m c hr hB
    exact hsup.trans_eq (by ring)
  have hv0_int : IntegrableOn (v 0) Ω ν := by
    let a₀ : ℝ := ⨍ y in Ω, v 0 y ∂ν
    have hK_top : (4 * (C : ℝ≥0∞)) * M_t ^ θ < ⊤ := ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.coe_lt_top)
      (ENNReal.rpow_lt_top_of_nonneg hθ_pos.le hM_fin)
    have havg_s : ⨍⁻ z in Ω, ‖v 0 z - a₀‖ₑ ^ s ∂ν ≤ ((4 * (C : ℝ≥0∞)) * M_t ^ θ) ^ s := by
      have h1 := ENNReal.rpow_le_rpow (hv_Ω 0) hs_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one] at h1
    have hint_s : ∫⁻ z in Ω, ‖v 0 z - a₀‖ₑ ^ s ∂ν < ⊤ := by
      rw [← measure_mul_setLAverage _ hΩ_top]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hΩ_top)
        (havg_s.trans_lt (ENNReal.rpow_lt_top_of_nonneg hs_pos.le hK_top.ne))
    have hm_sub : AEStronglyMeasurable (fun z ↦ v 0 z - a₀) (ν.restrict Ω) :=
      (hv_meas 0).sub aestronglyMeasurable_const
    have hmem : MemLp (fun z ↦ v 0 z - a₀) (ENNReal.ofReal s) (ν.restrict Ω) :=
      (memLp_iff_lintegral_rpow_eNorm_lt_top
        (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top hm_sub).mpr
        (by rwa [ENNReal.toReal_ofReal hs_pos.le])
    have : IsFiniteMeasure (ν.restrict Ω) := isFiniteMeasure_restrict.2 hΩ_top
    have hint_sub : Integrable (fun z ↦ v 0 z - a₀) (ν.restrict Ω) :=
      hmem.integrable (ENNReal.one_le_ofReal.mpr hs)
    exact (hint_sub.add (integrableOn_const (C := a₀) (hs := hΩ_top))).congr
      (.of_forall fun z ↦ by dsimp; ring)
  have hv_int : ∀ m : ℝ, IntegrableOn (v m) Ω ν := fun m ↦ by
    have hbd_int : IntegrableOn (fun z ↦ ‖v 0 z‖ + |m| ^ θ) Ω ν :=
      hv0_int.norm.add (integrableOn_const hΩ_top)
    refine hbd_int.mono' (hv_meas m) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_signedRpow θ, Real.norm_eq_abs, abs_signedRpow θ, sub_zero]
    calc |u z - m| ^ θ
      _ ≤ (|u z| + |m|) ^ θ :=
          Real.rpow_le_rpow (abs_nonneg _) (by simpa [sub_eq_add_neg] using abs_add_le (u z) (-m))
            hθ_pos.le
      _ ≤ |u z| ^ θ + |m| ^ θ := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hθ_pos.le
          hθ_le
  let F : ℝ → ℝ := fun m ↦ ∫ z in Ω, v m z ∂ν
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro m₀
    have hbound_int : Integrable (fun z ↦ ‖v 0 z‖ + (|m₀| + 1) ^ θ) (ν.restrict Ω) :=
      hv0_int.norm.add (integrableOn_const hΩ_top)
    refine continuousAt_of_dominated
      (.of_forall hv_meas) (Eventually.mono (Metric.ball_mem_nhds m₀ one_pos) fun m hm ↦
        .of_forall fun z ↦ ?_) hbound_int (.of_forall fun z ↦ ?_)
    · have hm_abs : |m| ≤ |m₀| + 1 := by
        rw [Real.dist_eq] at hm
        linarith [abs_sub_abs_le_abs_sub m m₀]
      rw [Real.norm_eq_abs, abs_signedRpow θ, Real.norm_eq_abs, abs_signedRpow θ, sub_zero]
      calc |u z - m| ^ θ
        _ ≤ (|u z| + |m|) ^ θ := Real.rpow_le_rpow (abs_nonneg _)
            (by simpa [sub_eq_add_neg] using abs_add_le (u z) (-m)) hθ_pos.le
        _ ≤ |u z| ^ θ + |m| ^ θ := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _)
            hθ_pos.le hθ_le
        _ ≤ |u z| ^ θ + (|m₀| + 1) ^ θ := by gcongr
    · exact ((continuous_signedRpow hθ_pos).comp (continuous_const.sub continuous_id)).continuousAt
  have hν_real_pos : 0 < ν.real Ω := ENNReal.toReal_pos hΩ0 hΩ_top
  have hbound1 : Integrable (fun z ↦ ‖v 0 z‖ + 1) (ν.restrict Ω) :=
    hv0_int.norm.add (integrableOn_const hΩ_top)
  have hpos_sign : ∃ N₁ : ℕ, F (N₁ + 1 : ℝ) < 0 := by
    let g : ℕ → X → ℝ := fun n z ↦ signedRpow θ (u z / ((n : ℝ) + 1) - 1)
    have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (ν.restrict Ω) := fun n ↦
      (continuous_signedRpow hθ_pos).comp_aestronglyMeasurable
        ((hu_Ω_meas.div₀ aestronglyMeasurable_const).sub aestronglyMeasurable_const)
    have hg_bd : ∀ n : ℕ, ∀ᵐ z ∂ν.restrict Ω, ‖g n z‖ ≤ ‖v 0 z‖ + 1 := fun n ↦ .of_forall fun z ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_eq_abs, abs_signedRpow θ, Real.norm_eq_abs, abs_signedRpow θ, sub_zero]
      calc |u z / ((n : ℝ) + 1) - 1| ^ θ
        _ ≤ (|u z| / ((n : ℝ) + 1) + 1) ^ θ := Real.rpow_le_rpow (abs_nonneg _) (by
            simpa [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), sub_eq_add_neg]
              using abs_add_le (u z / ((n : ℝ) + 1)) (-1)) hθ_pos.le
        _ ≤ (|u z| + 1) ^ θ := Real.rpow_le_rpow (by positivity)
            (by gcongr; exact div_le_self (abs_nonneg _) hn1) hθ_pos.le
        _ ≤ |u z| ^ θ + 1 ^ θ := Real.rpow_add_le_add_rpow (abs_nonneg _) zero_le_one
            hθ_pos.le hθ_le
        _ = |u z| ^ θ + 1 := by simp
    have hg_lim : ∀ᵐ z ∂ν.restrict Ω, Tendsto (fun n : ℕ ↦ g n z) atTop (𝓝 (-1 : ℝ)) :=
      .of_forall fun z ↦ by
        have h1 : Tendsto (fun n : ℕ ↦ u z / ((n : ℝ) + 1) - 1) atTop (𝓝 (0 - 1 : ℝ)) := by
          simpa [Nat.cast_add_one] using
            ((tendsto_const_div_atTop_nhds_zero_nat (u z)).comp (tendsto_add_atTop_nat 1)).sub
              (tendsto_const_nhds (x := (1 : ℝ)))
        rw [zero_sub] at h1
        have hsign : signedRpow θ (-1) = -1 := by simp [signedRpow]
        have hcomp : (fun n : ℕ ↦ g n z) =
            signedRpow θ ∘ fun n : ℕ ↦ u z / ((n : ℝ) + 1) - 1 := rfl
        rw [hcomp, ← hsign]
        exact ((continuous_signedRpow hθ_pos).tendsto (-1)).comp h1
    have htend := tendsto_integral_of_dominated_convergence (fun z ↦ ‖v 0 z‖ + 1) hg_meas
      hbound1 hg_bd hg_lim
    have hint_neg : ∫ _ in Ω, (-1 : ℝ) ∂ν = -(ν.real Ω) := by
      simp [smul_eq_mul]
    rw [hint_neg] at htend
    obtain ⟨N₁, hN₁⟩ := (htend.eventually (gt_mem_nhds (by linarith : -(ν.real Ω) < 0))).exists
    refine ⟨N₁, ?_⟩
    have hN1_pos : (0 : ℝ) < (N₁ : ℝ) + 1 := by positivity
    have hv_eq : v ((N₁ : ℝ) + 1) = fun z ↦ ((N₁ : ℝ) + 1) ^ θ * g N₁ z := by
      ext z
      dsimp [v, g]
      rw [← signedRpow_mul_pos hN1_pos, mul_sub, mul_div_cancel₀ _ hN1_pos.ne', mul_one]
    change ∫ z in Ω, v ((N₁ : ℝ) + 1) z ∂ν < 0
    rw [hv_eq, integral_const_mul]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hN1_pos θ) hN₁
  have hneg_sign : ∃ N₂ : ℕ, 0 < F (-((N₂ : ℝ) + 1)) := by
    let g : ℕ → X → ℝ := fun n z ↦ signedRpow θ (u z / ((n : ℝ) + 1) + 1)
    have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (ν.restrict Ω) := fun n ↦
      (continuous_signedRpow hθ_pos).comp_aestronglyMeasurable
        ((hu_Ω_meas.div₀ aestronglyMeasurable_const).add aestronglyMeasurable_const)
    have hg_bd : ∀ n : ℕ, ∀ᵐ z ∂ν.restrict Ω, ‖g n z‖ ≤ ‖v 0 z‖ + 1 := fun n ↦ .of_forall fun z ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_eq_abs, abs_signedRpow θ, Real.norm_eq_abs, abs_signedRpow θ, sub_zero]
      calc |u z / ((n : ℝ) + 1) + 1| ^ θ
        _ ≤ (|u z| / ((n : ℝ) + 1) + 1) ^ θ := Real.rpow_le_rpow (abs_nonneg _) (by
            simpa [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              using abs_add_le (u z / ((n : ℝ) + 1)) 1) hθ_pos.le
        _ ≤ (|u z| + 1) ^ θ := Real.rpow_le_rpow (by positivity)
            (by gcongr; exact div_le_self (abs_nonneg _) hn1) hθ_pos.le
        _ ≤ |u z| ^ θ + 1 ^ θ := Real.rpow_add_le_add_rpow (abs_nonneg _) zero_le_one
            hθ_pos.le hθ_le
        _ = |u z| ^ θ + 1 := by simp
    have hg_lim : ∀ᵐ z ∂ν.restrict Ω, Tendsto (fun n : ℕ ↦ g n z) atTop (𝓝 (1 : ℝ)) :=
      .of_forall fun z ↦ by
        have h1 : Tendsto (fun n : ℕ ↦ u z / ((n : ℝ) + 1) + 1) atTop (𝓝 (0 + 1 : ℝ)) := by
          simpa [Nat.cast_add_one] using
            ((tendsto_const_div_atTop_nhds_zero_nat (u z)).comp (tendsto_add_atTop_nat 1)).add
              (tendsto_const_nhds (x := (1 : ℝ)))
        rw [zero_add] at h1
        have hsign : signedRpow θ 1 = 1 := by simp [signedRpow]
        have hcomp : (fun n : ℕ ↦ g n z) =
            signedRpow θ ∘ fun n : ℕ ↦ u z / ((n : ℝ) + 1) + 1 := rfl
        rw [hcomp]
        convert ((continuous_signedRpow hθ_pos).tendsto 1).comp h1 using 2
        exact hsign.symm
    have htend := tendsto_integral_of_dominated_convergence (fun z ↦ ‖v 0 z‖ + 1) hg_meas
      hbound1 hg_bd hg_lim
    have hint_pos : ∫ _ in Ω, (1 : ℝ) ∂ν = ν.real Ω := by
      simp [smul_eq_mul]
    rw [hint_pos] at htend
    obtain ⟨N₂, hN₂⟩ := (htend.eventually (lt_mem_nhds hν_real_pos)).exists
    refine ⟨N₂, ?_⟩
    have hN2_pos : (0 : ℝ) < (N₂ : ℝ) + 1 := by positivity
    have hv_eq : v (-((N₂ : ℝ) + 1)) = fun z ↦ ((N₂ : ℝ) + 1) ^ θ * g N₂ z := by
      ext z
      dsimp [v, g]
      rw [← signedRpow_mul_pos hN2_pos, mul_add, mul_div_cancel₀ _ hN2_pos.ne', mul_one,
        sub_neg_eq_add]
    change 0 < ∫ z in Ω, v (-((N₂ : ℝ) + 1)) z ∂ν
    rw [hv_eq, integral_const_mul]
    exact mul_pos (Real.rpow_pos_of_pos hN2_pos θ) hN₂
  obtain ⟨N₁, hF_neg⟩ := hpos_sign
  obtain ⟨N₂, hF_pos⟩ := hneg_sign
  have hle_ends : -((N₂ : ℝ) + 1) ≤ (N₁ : ℝ) + 1 := by linarith
  obtain ⟨m₀, _, hm₀⟩ := intermediate_value_Icc' hle_ends hF_cont.continuousOn
    ⟨hF_neg.le, hF_pos.le⟩
  have havg_m0 : ⨍ y in Ω, v m₀ y ∂ν = 0 := by
    rw [setAverage_eq]
    change (ν.real Ω)⁻¹ • F m₀ = 0
    rw [hm₀, smul_zero]
  have hv_m0 := hv_Ω m₀
  rw [havg_m0] at hv_m0
  simp only [sub_zero] at hv_m0
  have hpow_eq : (fun z ↦ ‖v m₀ z‖ₑ ^ s) = fun z ↦ ‖u z - m₀‖ₑ ^ t := by
    ext z
    dsimp [v]
    rw [enorm_signedRpow hθ_pos, ← ENNReal.rpow_mul,
      show θ * s = t by dsimp [θ]; exact div_mul_cancel₀ _ hs_pos.ne']
  rw [hpow_eq] at hv_m0
  have hst_pos : 0 < s / t := div_pos hs_pos ht_pos
  have hm0_t : (⨍⁻ z in Ω, ‖u z - m₀‖ₑ ^ t ∂ν) ^ (1 / t) ≤
      (4 * (C : ℝ≥0∞)) ^ (s / t) * M_t := by
    have hpow := ENNReal.rpow_le_rpow hv_m0 hst_pos.le
    rwa [← ENNReal.rpow_mul,
      show (1 / s) * (s / t) = 1 / t by field_simp [hs_pos.ne', ht_pos.ne'],
      ENNReal.mul_rpow_of_nonneg _ _ hst_pos.le, ← ENNReal.rpow_mul,
      show θ * (s / t) = 1 by dsimp [θ]; field_simp [hs_pos.ne', ht_pos.ne'],
      ENNReal.rpow_one] at hpow
  refine (rpow_setLAverage_sub_setAverage_le ν Ω hΩ_top ht u hu_Ω_meas m₀).trans ?_
  calc 2 * (⨍⁻ z in Ω, ‖u z - m₀‖ₑ ^ t ∂ν) ^ (1 / t)
    _ ≤ 2 * ((4 * (C : ℝ≥0∞)) ^ (s / t) * M_t) := by gcongr
    _ = (C' : ℝ≥0∞) * M_t := by
        dsimp [C']
        push_cast [ENNReal.coe_rpow_of_nonneg _ hst_pos.le]
        rw [mul_assoc]

end GeneralMonotonicity

/-! ### 3. General-Measure and Local-$A_r$ Connected Union Theorems -/

section GeneralAndLocalUnions

/-- **General overlapping union of $L^s(\nu)$-averaging sets**: if `G₁` and `G₂` are
$L^s(\nu)$-averaging and `0 < ν (G₁ ∩ G₂)`, then `G₁ ∪ G₂` is $L^s(\nu)$-averaging. -/
theorem isLsAveraging_union_of_measure_inter_pos {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {ν : Measure X} {G₁ G₂ : Set X} {s : ℝ}
    (h1 : IsLsAveraging ν G₁ s) (h2 : IsLsAveraging ν G₂ s) (hinter : 0 < ν (G₁ ∩ G₂)) :
    IsLsAveraging ν (G₁ ∪ G₂) s := by
  let U : Set X := G₁ ∪ G₂
  rcases h1 with ⟨hs, hG₁_top, C₁, hC₁_pos, hC₁⟩
  rcases h2 with ⟨_, hG₂_top, C₂, hC₂_pos, hC₂⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hU_pos : 0 < ν U :=
    hinter.trans_le (measure_mono (inter_subset_left.trans subset_union_left))
  have hU_top : ν U ≠ ∞ :=
    ((measure_union_le G₁ G₂).trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr hG₁_top, lt_top_iff_ne_top.mpr hG₂_top⟩)).ne
  let A₁ : ℝ≥0 := (ν G₁ / ν (G₁ ∩ G₂)).toNNReal
  let A₂ : ℝ≥0 := (ν G₂ / ν (G₁ ∩ G₂)).toNNReal
  have hA₁_eq : (A₁ : ℝ≥0∞) = ν G₁ / ν (G₁ ∩ G₂) :=
    ENNReal.coe_toNNReal (ENNReal.div_ne_top hG₁_top hinter.ne')
  have hA₂_eq : (A₂ : ℝ≥0∞) = ν G₂ / ν (G₁ ∩ G₂) :=
    ENNReal.coe_toNNReal (ENNReal.div_ne_top hG₂_top hinter.ne')
  let K_diff : ℝ≥0 := A₁ * C₁ + A₂ * C₂
  let C_U : ℝ≥0 := 2 * (C₁ + 2 * C₂ + 2 * K_diff)
  have hC_U_pos : 0 < C_U := by
    dsimp [C_U]
    have hpos : 0 < C₁ + 2 * C₂ + 2 * K_diff :=
      lt_of_lt_of_le (lt_of_lt_of_le hC₁_pos le_self_add) le_self_add
    positivity
  refine ⟨hs, hU_top, C_U, hC_U_pos, fun u hu_loc ↦ ?_⟩
  let M : ℝ≥0∞ := ⨆ (c : X) (r : ℝ) (_ : 0 < r) (_ : ball c r ⊆ U),
    (⨍⁻ z in ball c r, ‖u z - ⨍ y in ball c r, u y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s)
  change (⨍⁻ z in U, ‖u z - ⨍ y in U, u y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) ≤ (C_U : ℝ≥0∞) * M
  rcases eq_or_ne M ⊤ with hM_top | _
  · rw [hM_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_U_pos.ne')]
    exact le_top
  have hu_U_meas : AEStronglyMeasurable u (ν.restrict U) := hu_loc.aestronglyMeasurable
  let u₁ : ℝ := ⨍ y in G₁, u y ∂ν
  let u₂ : ℝ := ⨍ y in G₂, u y ∂ν
  let u₀ : ℝ := ⨍ y in G₁ ∩ G₂, u y ∂ν
  have hO₁ : (⨍⁻ z in G₁, ‖u z - u₁‖ₑ ^ s ∂ν) ^ (1 / s) ≤ (C₁ : ℝ≥0∞) * M := by
    refine (hC₁ u (hu_loc.mono_set subset_union_left)).trans ?_
    gcongr
    exact iSup₂_le fun c r ↦ iSup₂_le fun hr hB ↦ le_iSup_of_le c (le_iSup_of_le r
      (le_iSup_of_le hr (le_iSup_of_le (hB.trans subset_union_left) le_rfl)))
  have hO₂ : (⨍⁻ z in G₂, ‖u z - u₂‖ₑ ^ s ∂ν) ^ (1 / s) ≤ (C₂ : ℝ≥0∞) * M := by
    refine (hC₂ u (hu_loc.mono_set subset_union_right)).trans ?_
    gcongr
    exact iSup₂_le fun c r ↦ iSup₂_le fun hr hB ↦ le_iSup_of_le c (le_iSup_of_le r
      (le_iSup_of_le hr (le_iSup_of_le (hB.trans subset_union_right) le_rfl)))
  have hu_inter_meas : AEStronglyMeasurable u (ν.restrict (G₁ ∩ G₂)) :=
    hu_U_meas.mono_measure
      (Measure.restrict_mono (inter_subset_left.trans subset_union_left) le_rfl)
  have hjens : ∀ (G : Set X) (a : ℝ), ⨍⁻ z in G, ‖u z - a‖ₑ ∂ν ≤
      (⨍⁻ z in G, ‖u z - a‖ₑ ^ s ∂ν) ^ (1 / s) := fun G a ↦ by
    have hrpow := TauCeti.rpow_laverage_le_laverage_rpow (μ := ν.restrict G)
      (u := fun z ↦ ‖u z - a‖ₑ) hs
    calc ⨍⁻ z in G, ‖u z - a‖ₑ ∂ν
      _ = ((⨍⁻ z in G, ‖u z - a‖ₑ ∂ν) ^ s) ^ (1 / s) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
      _ ≤ (⨍⁻ z in G, ‖u z - a‖ₑ ^ s ∂ν) ^ (1 / s) := ENNReal.rpow_le_rpow hrpow (by positivity)
  have hd₁ : ‖u₀ - u₁‖ₑ ≤ (A₁ : ℝ≥0∞) * ((C₁ : ℝ≥0∞) * M) := by
    rw [hA₁_eq]
    refine (TauCeti.enorm_setAverage_sub_le_of_subset inter_subset_left hinter.ne' hG₁_top
      hu_inter_meas u₁).trans ?_
    have h1 := (hjens G₁ u₁).trans hO₁
    gcongr
  have hd₂ : ‖u₀ - u₂‖ₑ ≤ (A₂ : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * M) := by
    rw [hA₂_eq]
    refine (TauCeti.enorm_setAverage_sub_le_of_subset inter_subset_right hinter.ne' hG₂_top
      hu_inter_meas u₂).trans ?_
    have h2 := (hjens G₂ u₂).trans hO₂
    gcongr
  have hdiff : ‖u₁ - u₂‖ₑ ≤ (K_diff : ℝ≥0∞) * M := by
    calc ‖u₁ - u₂‖ₑ
      _ = ‖(u₀ - u₂) - (u₀ - u₁)‖ₑ := by congr 1; ring
      _ ≤ ‖u₀ - u₂‖ₑ + ‖u₀ - u₁‖ₑ := eNorm_sub_le
      _ ≤ (A₂ : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * M) + (A₁ : ℝ≥0∞) * ((C₁ : ℝ≥0∞) * M) :=
          add_le_add hd₂ hd₁
      _ = (K_diff : ℝ≥0∞) * M := by dsimp [K_diff]; ring
  have hint_G₁ : ∫⁻ z in G₁, ‖u z - u₁‖ₑ ^ s ∂ν ≤ ν U * ((C₁ : ℝ≥0∞) ^ s * M ^ s) := by
    have hr := ENNReal.rpow_le_rpow hO₁ hs0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hs0.le, setLAverage_eq] at hr
    have hmul : ∫⁻ z in G₁, ‖u z - u₁‖ₑ ^ s ∂ν ≤ ((C₁ : ℝ≥0∞) ^ s * M ^ s) * ν G₁ := by
      rcases eq_or_ne (ν G₁) 0 with h0 | h0
      · simp [Measure.restrict_eq_zero.2 h0]
      · exact (ENNReal.div_le_iff_le_mul (.inl h0) (.inl hG₁_top)).mp hr
    calc ∫⁻ z in G₁, ‖u z - u₁‖ₑ ^ s ∂ν
      _ ≤ ((C₁ : ℝ≥0∞) ^ s * M ^ s) * ν G₁ := hmul
      _ ≤ ((C₁ : ℝ≥0∞) ^ s * M ^ s) * ν U := by gcongr; exact subset_union_left
      _ = ν U * ((C₁ : ℝ≥0∞) ^ s * M ^ s) := mul_comm _ _
  have hint_G₂ : ∫⁻ z in G₂, ‖u z - u₁‖ₑ ^ s ∂ν ≤
      ν U * (((2 * (C₂ : ℝ≥0∞)) ^ s + (2 * (K_diff : ℝ≥0∞)) ^ s) * M ^ s) := by
    have hpt : ∀ z : X, ‖u z - u₁‖ₑ ^ s ≤
        (2 : ℝ≥0∞) ^ s * (‖u z - u₂‖ₑ ^ s + ‖u₁ - u₂‖ₑ ^ s) := fun z ↦ by
      have htri : ‖u z - u₁‖ₑ ≤ ‖u z - u₂‖ₑ + ‖u₁ - u₂‖ₑ := by
        calc ‖u z - u₁‖ₑ
          _ = ‖(u z - u₂) - (u₁ - u₂)‖ₑ := by congr 1; ring
          _ ≤ _ := eNorm_sub_le
      exact (ENNReal.rpow_le_rpow htri hs0.le).trans
        (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs0.le)
    have hO₂_int : ∫⁻ z in G₂, ‖u z - u₂‖ₑ ^ s ∂ν ≤ ν G₂ * ((C₂ : ℝ≥0∞) ^ s * M ^ s) := by
      have hr := ENNReal.rpow_le_rpow hO₂ hs0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hs0.le, setLAverage_eq] at hr
      rcases eq_or_ne (ν G₂) 0 with h0 | h0
      · simp [Measure.restrict_eq_zero.2 h0]
      · exact ((ENNReal.div_le_iff_le_mul (.inl h0) (.inl hG₂_top)).mp hr).trans_eq (mul_comm _ _)
    calc ∫⁻ z in G₂, ‖u z - u₁‖ₑ ^ s ∂ν
      _ ≤ ∫⁻ z in G₂, (2 : ℝ≥0∞) ^ s * (‖u z - u₂‖ₑ ^ s + ‖u₁ - u₂‖ₑ ^ s) ∂ν :=
          lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ s * (∫⁻ z in G₂, ‖u z - u₂‖ₑ ^ s ∂ν + ν G₂ * ‖u₁ - u₂‖ₑ ^ s) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top),
            lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm _ (ν G₂)]
      _ ≤ (2 : ℝ≥0∞) ^ s * (ν G₂ * ((C₂ : ℝ≥0∞) ^ s * M ^ s) +
            ν G₂ * ((K_diff : ℝ≥0∞) * M) ^ s) := by
          gcongr
      _ = ν G₂ * (((2 * (C₂ : ℝ≥0∞)) ^ s + (2 * (K_diff : ℝ≥0∞)) ^ s) * M ^ s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
            ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
          ring
      _ ≤ ν U * (((2 * (C₂ : ℝ≥0∞)) ^ s + (2 * (K_diff : ℝ≥0∞)) ^ s) * M ^ s) := by
          gcongr; exact subset_union_right
  let K_0 : ℝ≥0∞ := (C₁ : ℝ≥0∞) + 2 * (C₂ : ℝ≥0∞) + 2 * (K_diff : ℝ≥0∞)
  have hsum_pow : (C₁ : ℝ≥0∞) ^ s + (2 * (C₂ : ℝ≥0∞)) ^ s + (2 * (K_diff : ℝ≥0∞)) ^ s ≤
      K_0 ^ s := by
    have h12 : (C₁ : ℝ≥0∞) ^ s + (2 * (C₂ : ℝ≥0∞)) ^ s ≤
        ((C₁ : ℝ≥0∞) + 2 * (C₂ : ℝ≥0∞)) ^ s :=
      ENNReal.add_rpow_le_rpow_add _ _ hs
    have h23 : ((C₁ : ℝ≥0∞) + 2 * (C₂ : ℝ≥0∞)) ^ s + (2 * (K_diff : ℝ≥0∞)) ^ s ≤ K_0 ^ s :=
      ENNReal.add_rpow_le_rpow_add _ _ hs
    exact (add_le_add h12 le_rfl).trans h23
  have hint_U : ∫⁻ z in U, ‖u z - u₁‖ₑ ^ s ∂ν ≤ ν U * (K_0 * M) ^ s := by
    calc ∫⁻ z in U, ‖u z - u₁‖ₑ ^ s ∂ν
      _ ≤ ∫⁻ z in G₁, ‖u z - u₁‖ₑ ^ s ∂ν + ∫⁻ z in G₂, ‖u z - u₁‖ₑ ^ s ∂ν :=
          lintegral_union_le _ _ _
      _ ≤ ν U * ((C₁ : ℝ≥0∞) ^ s * M ^ s) +
            ν U * (((2 * (C₂ : ℝ≥0∞)) ^ s + (2 * (K_diff : ℝ≥0∞)) ^ s) * M ^ s) :=
          add_le_add hint_G₁ hint_G₂
      _ = ν U * (((C₁ : ℝ≥0∞) ^ s + (2 * (C₂ : ℝ≥0∞)) ^ s + (2 * (K_diff : ℝ≥0∞)) ^ s) *
            M ^ s) := by ring
      _ ≤ ν U * (K_0 ^ s * M ^ s) := by gcongr
      _ = ν U * (K_0 * M) ^ s := by rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
  have havg_u1 : (⨍⁻ z in U, ‖u z - u₁‖ₑ ^ s ∂ν) ^ (1 / s) ≤ K_0 * M := by
    have hdiv : ⨍⁻ z in U, ‖u z - u₁‖ₑ ^ s ∂ν ≤ (K_0 * M) ^ s := by
      rw [setLAverage_eq]
      exact (ENNReal.div_le_iff_le_mul (.inl hU_pos.ne') (.inl hU_top)).mpr
        (hint_U.trans_eq (mul_comm _ _))
    calc (⨍⁻ z in U, ‖u z - u₁‖ₑ ^ s ∂ν) ^ (1 / s)
      _ ≤ ((K_0 * M) ^ s) ^ (1 / s) := ENNReal.rpow_le_rpow hdiv (by positivity)
      _ = K_0 * M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
  refine (rpow_setLAverage_sub_setAverage_le ν U hU_top hs u hu_U_meas u₁).trans ?_
  calc 2 * (⨍⁻ z in U, ‖u z - u₁‖ₑ ^ s ∂ν) ^ (1 / s)
    _ ≤ 2 * (K_0 * M) := by gcongr
    _ = (C_U : ℝ≥0∞) * M := by
        dsimp [C_U, K_0]
        ring

/-- **Binary overlapping union with domain-local $A_r(G_1 \cup G_2)$ weight**: if `G₁` and `G₂` are
open $L^s(\nu)$-averaging sets with `(G₁ ∩ G₂).Nonempty`, where $\nu = w\,\mathrm{d}\mu$ and
`IsMuckenhouptWeightOn μ r (G₁ ∪ G₂) w`, then `G₁ ∪ G₂` is $L^s(\nu)$-averaging. -/
theorem isLsAveraging_union_of_isMuckenhouptWeightOn {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] {G₁ G₂ : Set X} {s r : ℝ} {w : X → ℝ≥0∞} (hG₁_open : IsOpen G₁)
    (hG₂_open : IsOpen G₂) (hinter : (G₁ ∩ G₂).Nonempty)
    (hw : IsMuckenhouptWeightOn μ r (G₁ ∪ G₂) w)
    (h1 : IsLsAveraging (μ.withDensity w) G₁ s) (h2 : IsLsAveraging (μ.withDensity w) G₂ s) :
    IsLsAveraging (μ.withDensity w) (G₁ ∪ G₂) s := by
  obtain ⟨x, hx⟩ := hinter
  obtain ⟨ρ, hρ, hB_sub⟩ := Metric.isOpen_iff.mp (hG₁_open.inter hG₂_open) x hx
  have hB_pos : 0 < (μ.withDensity w) (ball x ρ) :=
    hw.withDensity_ball_pos (hB_sub.trans (inter_subset_left.trans subset_union_left))
      (measure_ball_pos μ x hρ)
  exact isLsAveraging_union_of_measure_inter_pos h1 h2 (hB_pos.trans_le (measure_mono hB_sub))

/-- **Finite connected union with domain-local $A_r(\bigcup_{i \in I} G_i)$ weight**: if
`{G i | i ∈ I}` is a finite family of open $L^s(\nu)$-averaging sets whose union is connected,
where $\nu = w\,\mathrm{d}\mu$ and `IsMuckenhouptWeightOn μ r (⋃ i ∈ I, G i) w`, then
`⋃ i ∈ I, G i` is $L^s(\nu)$-averaging. -/
theorem isLsAveraging_biUnion_of_isMuckenhouptWeightOn {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {ι : Type*}
    {I : Finset ι} {G : ι → Set X} {μ : Measure X} [μ.IsOpenPosMeasure] {s r : ℝ}
    {w : X → ℝ≥0∞} (hG_open : ∀ i ∈ I, IsOpen (G i))
    (hU_conn : IsConnected (⋃ i ∈ I, G i))
    (hw : IsMuckenhouptWeightOn μ r (⋃ i ∈ I, G i) w)
    (hG_avg : ∀ i ∈ I, IsLsAveraging (μ.withDensity w) (G i) s) :
    IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) s := by
  classical
  let J : Finset ι := I.filter fun i ↦ (G i).Nonempty
  have hJ_sub : J ⊆ I := Finset.filter_subset _ _
  have hJ_ne : ∀ i ∈ J, (G i).Nonempty := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hJU : (⋃ i ∈ J, G i) = ⋃ i ∈ I, G i := by
    ext x
    simp only [mem_iUnion, exists_prop, J, Finset.mem_filter]
    exact ⟨fun ⟨i, ⟨hi, _⟩, hxi⟩ ↦ ⟨i, hi, hxi⟩,
      fun ⟨i, hi, hxi⟩ ↦ ⟨i, ⟨hi, ⟨x, hxi⟩⟩, hxi⟩⟩
  obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty
  obtain ⟨i₀, hi₀I, hx₀i₀⟩ := mem_iUnion₂.mp hx₀
  have hi₀J : i₀ ∈ J := Finset.mem_filter.mpr ⟨hi₀I, ⟨x₀, hx₀i₀⟩⟩
  have hstep : ∀ (d : ℕ) (S : Finset ι), S.Nonempty → S ⊆ J → (J \ S).card = d →
      IsLsAveraging (μ.withDensity w) (⋃ i ∈ S, G i) s →
      IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) s := by
    intro d
    induction d with
    | zero =>
      intro S _ hSJ hcard hS_avg
      have hJS : J \ S = ∅ := Finset.card_eq_zero.mp hcard
      have hSJ_eq : S = J := Finset.Subset.antisymm hSJ (Finset.sdiff_eq_empty_iff_subset.mp hJS)
      rwa [← hJU, ← hSJ_eq]
    | succ d ih =>
      intro S hS_ne hSJ hcard hS_avg
      have hdiff_ne : (J \ S).Nonempty := Finset.card_pos.mp (by omega)
      let A : Set X := ⋃ i ∈ S, G i
      let B : Set X := ⋃ i ∈ J \ S, G i
      have hA_open : IsOpen A := isOpen_biUnion fun i hi ↦ hG_open i (hJ_sub (hSJ hi))
      have hB_open : IsOpen B :=
        isOpen_biUnion fun i hi ↦ hG_open i (hJ_sub (Finset.sdiff_subset hi))
      have hU_sub : (⋃ i ∈ I, G i) ⊆ A ∪ B := by
        rw [← hJU]
        intro x hx
        obtain ⟨i, hiJ, hxi⟩ := mem_iUnion₂.mp hx
        by_cases hiS : i ∈ S
        · exact Or.inl (mem_biUnion hiS hxi)
        · exact Or.inr (mem_biUnion (Finset.mem_sdiff.mpr ⟨hiJ, hiS⟩) hxi)
      have hUA_ne : ((⋃ i ∈ I, G i) ∩ A).Nonempty := by
        obtain ⟨i, hiS⟩ := hS_ne
        obtain ⟨x, hx⟩ := hJ_ne i (hSJ hiS)
        exact ⟨x, mem_biUnion (hJ_sub (hSJ hiS)) hx, mem_biUnion hiS hx⟩
      have hUB_ne : ((⋃ i ∈ I, G i) ∩ B).Nonempty := by
        obtain ⟨i, hiD⟩ := hdiff_ne
        obtain ⟨x, hx⟩ := hJ_ne i (Finset.sdiff_subset hiD)
        exact ⟨x, mem_biUnion (hJ_sub (Finset.sdiff_subset hiD)) hx, mem_biUnion hiD hx⟩
      obtain ⟨x, _, hxA, hxB⟩ := hU_conn.isPreconnected A B hA_open hB_open hU_sub hUA_ne hUB_ne
      obtain ⟨k, hkD, hxk⟩ := mem_iUnion₂.mp hxB
      have hkJ : k ∈ J := Finset.sdiff_subset hkD
      have hkI : k ∈ I := hJ_sub hkJ
      have hAG_sub : A ∪ G k ⊆ ⋃ i ∈ I, G i :=
        union_subset (iUnion₂_subset fun i hi ↦ subset_biUnion_of_mem (hJ_sub (hSJ hi)))
          (subset_biUnion_of_mem hkI)
      have hAG_avg : IsLsAveraging (μ.withDensity w) (A ∪ G k) s :=
        isLsAveraging_union_of_isMuckenhouptWeightOn hA_open (hG_open k hkI) ⟨x, hxA, hxk⟩
          (hw.mono hAG_sub) hS_avg (hG_avg k hkI)
      have hins_eq : (⋃ i ∈ insert k S, G i) = A ∪ G k := by
        rw [Finset.set_biUnion_insert, union_comm]
      have hdiff_eq : J \ insert k S = (J \ S).erase k := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      have hcard' : (J \ insert k S).card = d := by
        rw [hdiff_eq, Finset.card_erase_of_mem hkD, hcard, Nat.add_sub_cancel]
      exact ih (insert k S) (Finset.insert_nonempty k S) (Finset.insert_subset_iff.mpr ⟨hkJ, hSJ⟩)
        hcard' (hins_eq ▸ hAG_avg)
  refine hstep (J \ {i₀}).card {i₀} ⟨i₀, Finset.mem_singleton_self i₀⟩
    (Finset.singleton_subset_iff.mpr hi₀J) rfl ?_
  simpa using hG_avg i₀ hi₀I

/-- **Mixed-exponent finite connected union with domain-local $A_r(\bigcup_{i \in I} G_i)$ weight**:
if `I` is nonempty, each `G i` (`i ∈ I`) is an open $L^{t_i}(\nu)$-averaging set, `⋃ i ∈ I, G i`
is connected, and `IsMuckenhouptWeightOn μ r (⋃ i ∈ I, G i) w`, then `⋃ i ∈ I, G i` is
$L^s(\nu)$-averaging for $s = \min_{i \in I} t_i$. -/
theorem isLsAveraging_biUnion_min_of_isMuckenhouptWeightOn {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {ι : Type*}
    {I : Finset ι} (hI : I.Nonempty) {G : ι → Set X} {t : ι → ℝ} {μ : Measure X}
    [μ.IsOpenPosMeasure] {r : ℝ} {w : X → ℝ≥0∞} (hG_open : ∀ i ∈ I, IsOpen (G i))
    (hU_conn : IsConnected (⋃ i ∈ I, G i))
    (hw : IsMuckenhouptWeightOn μ r (⋃ i ∈ I, G i) w)
    (hG_avg : ∀ i ∈ I, IsLsAveraging (μ.withDensity w) (G i) (t i)) :
    IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) (I.inf' hI t) := by
  have hs_ge1 : 1 ≤ I.inf' hI t := Finset.le_inf' hI _ fun i hi ↦ (hG_avg i hi).one_le
  exact isLsAveraging_biUnion_of_isMuckenhouptWeightOn hG_open hU_conn hw
    fun i hi ↦ (hG_avg i hi).mono_exponent hs_ge1 (Finset.inf'_le t hi)

end GeneralAndLocalUnions

/-! ### 4. Global-$A_r$ and Haar Statements on Finite-Dimensional Normed Spaces -/

section MonotonicityAndUnions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exponent monotonicity ($L^s(\nu) \subseteq L^t(\nu)$ for $1 \le t \le s$)** for weighted
averaging domains with $w \in A_r(\mu)$ ($1 < r$). -/
theorem IsLsAveraging.mono_exponent_of_isMuckenhouptWeight {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {s t r : ℝ} {w : E → ℝ≥0∞} (ht : 1 ≤ t) (hts : t ≤ s) (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_compl : Ωᶜ.Nonempty)
    (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (havg : IsLsAveraging (μ.withDensity w) Ω s) :
    IsLsAveraging (μ.withDensity w) Ω t := by
  obtain ⟨z₀, hz₀⟩ := hΩ_conn.nonempty
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hk_s := lintegral_quasihyperbolicDist_rpow_lt_top_of_isLsAveraging (ht.trans hts) hΩ_open
    hΩ_conn hΩ_bdd hΩ_compl hr hw hz₀ havg
  obtain ⟨_, hνΩ_top⟩ := set_ball_subset_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_compl hr hw hz₀
  have hle : ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ t ∂(μ.withDensity w) ≤
      (μ.withDensity w) Ω +
        ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂(μ.withDensity w) := by
    calc ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ t ∂(μ.withDensity w)
      _ ≤ ∫⁻ z in Ω, ((1 : ℝ≥0∞) + ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s)
            ∂(μ.withDensity w) := setLIntegral_mono_ae' hΩ_open.measurableSet
          (.of_forall fun z _ ↦ by
            rcases le_total (ENNReal.ofReal (quasihyperbolicDist Ω z z₀)) 1 with h1 | h1
            · exact (ENNReal.rpow_le_rpow h1 ht0.le).trans (by simp)
            · exact (ENNReal.rpow_le_rpow_of_exponent_le h1 hts).trans le_add_self)
      _ = _ := by rw [lintegral_add_left' aemeasurable_const, setLIntegral_one]
  exact isLsAveraging_of_lintegral_quasihyperbolicDist_rpow_lt_top ht hΩ_open hΩ_conn hΩ_bdd
    hΩ_compl hr hw hz₀ (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hνΩ_top, hk_s⟩))

/-- **Exponent monotonicity for unweighted Haar measure**: if $\Omega \subsetneq E$ is
$L^s(\mu)$-averaging and $1 \le t \le s$, then $\Omega$ is $L^t(\mu)$-averaging. -/
theorem IsLsAveraging.mono_exponent_haar {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
    {s t : ℝ} (ht : 1 ≤ t) (hts : t ≤ s) (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_compl : Ωᶜ.Nonempty) (havg : IsLsAveraging μ Ω s) :
    IsLsAveraging μ Ω t := by
  have hw := isMuckenhouptWeight_const μ one_lt_two one_pos ENNReal.one_lt_top
  have h1 : (fun _ : E ↦ (1 : ℝ≥0∞)) = 1 := rfl
  rw [← withDensity_one (μ := μ), ← h1] at havg ⊢
  exact havg.mono_exponent_of_isMuckenhouptWeight ht hts hΩ_open hΩ_conn hΩ_bdd hΩ_compl
    one_lt_two hw

/-- **Binary union of overlapping $L^s(\nu)$-averaging domains**: if $G_1, G_2 \subsetneq E$ are
bounded connected open $L^s(\nu)$-averaging domains with $G_1 \cap G_2 \neq \emptyset$ and
$(G_1 \cup G_2)^c \neq \emptyset$, then $G_1 \cup G_2$ is $L^s(\nu)$-averaging. -/
theorem isLsAveraging_union_of_nonempty_inter {μ : Measure E} [μ.IsAddHaarMeasure]
    {G₁ G₂ : Set E} {s r : ℝ} {w : E → ℝ≥0∞} (hs : 1 ≤ s) (hG₁_open : IsOpen G₁)
    (hG₁_conn : IsConnected G₁) (hG₁_bdd : Bornology.IsBounded G₁) (hG₂_open : IsOpen G₂)
    (hG₂_conn : IsConnected G₂) (hG₂_bdd : Bornology.IsBounded G₂)
    (hinter : (G₁ ∩ G₂).Nonempty) (hcompl : (G₁ ∪ G₂)ᶜ.Nonempty) (hr : 1 < r)
    (hw : IsMuckenhouptWeight μ r w) (h1 : IsLsAveraging (μ.withDensity w) G₁ s)
    (h2 : IsLsAveraging (μ.withDensity w) G₂ s) :
    IsLsAveraging (μ.withDensity w) (G₁ ∪ G₂) s := by
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := hinter
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hU_open := hG₁_open.union hG₂_open
  have hU_conn : IsConnected (G₁ ∪ G₂) :=
    ⟨⟨z₀, Or.inl hz₀₁⟩, hG₁_conn.isPreconnected.union' ⟨z₀, hz₀₁, hz₀₂⟩ hG₂_conn.isPreconnected⟩
  have hk1 := lintegral_quasihyperbolicDist_rpow_lt_top_of_isLsAveraging hs hG₁_open hG₁_conn
    hG₁_bdd (hcompl.mono (compl_subset_compl.mpr subset_union_left)) hr hw hz₀₁ h1
  have hk2 := lintegral_quasihyperbolicDist_rpow_lt_top_of_isLsAveraging hs hG₂_open hG₂_conn
    hG₂_bdd (hcompl.mono (compl_subset_compl.mpr subset_union_right)) hr hw hz₀₂ h2
  have hm1 : ∫⁻ z in G₁, ENNReal.ofReal (quasihyperbolicDist (G₁ ∪ G₂) z z₀) ^ s
      ∂(μ.withDensity w) ≤
      ∫⁻ z in G₁, ENNReal.ofReal (quasihyperbolicDist G₁ z z₀) ^ s ∂(μ.withDensity w) :=
    setLIntegral_mono_ae' hG₁_open.measurableSet (.of_forall fun z hz ↦ ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (Metric.quasihyperbolicDist_mono_of_subset_of_isConnected
        hG₁_open hG₁_conn hU_open hcompl subset_union_left hz hz₀₁)) hs0.le)
  have hm2 : ∫⁻ z in G₂, ENNReal.ofReal (quasihyperbolicDist (G₁ ∪ G₂) z z₀) ^ s
      ∂(μ.withDensity w) ≤
      ∫⁻ z in G₂, ENNReal.ofReal (quasihyperbolicDist G₂ z z₀) ^ s ∂(μ.withDensity w) :=
    setLIntegral_mono_ae' hG₂_open.measurableSet (.of_forall fun z hz ↦ ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (Metric.quasihyperbolicDist_mono_of_subset_of_isConnected
        hG₂_open hG₂_conn hU_open hcompl subset_union_right hz hz₀₂)) hs0.le)
  exact isLsAveraging_of_lintegral_quasihyperbolicDist_rpow_lt_top hs hU_open hU_conn
    (hG₁_bdd.union hG₂_bdd) hcompl hr hw (mem_union_left _ hz₀₁)
    ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hm1.trans_lt hk1,
      hm2.trans_lt hk2⟩))

/-- **Finite connected union of $L^s(\nu)$-averaging domains**: if $\{G_i\}_{i \in I}$ is a finite
family of bounded connected open $L^s(\nu)$-averaging domains whose union
$U = \bigcup_{i \in I} G_i$ is connected and proper ($U^c \neq \emptyset$), then $U$ is
$L^s(\nu)$-averaging. -/
theorem isLsAveraging_biUnion_of_isConnected {ι : Type*} {I : Finset ι} {G : ι → Set E}
    {μ : Measure E} [μ.IsAddHaarMeasure] {s r : ℝ} {w : E → ℝ≥0∞} (hs : 1 ≤ s)
    (hG_open : ∀ i ∈ I, IsOpen (G i)) (hG_conn : ∀ i ∈ I, IsConnected (G i))
    (hG_bdd : ∀ i ∈ I, Bornology.IsBounded (G i)) (hU_conn : IsConnected (⋃ i ∈ I, G i))
    (hU_compl : (⋃ i ∈ I, G i)ᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (hG_avg : ∀ i ∈ I, IsLsAveraging (μ.withDensity w) (G i) s) :
    IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) s := by
  let U : Set E := ⋃ i ∈ I, G i
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty
  obtain ⟨i₀, hi₀, _⟩ := mem_iUnion₂.mp hz₀
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hU_open : IsOpen U := isOpen_biUnion hG_open
  have hU_bdd : Bornology.IsBounded U := (Bornology.isBounded_biUnion_finset I).2 hG_bdd
  have hG_int : ∀ i ∈ I,
      ∫⁻ z in G i, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s ∂(μ.withDensity w) < ⊤ := by
    intro i hi
    have hGc : (G i)ᶜ.Nonempty := hU_compl.mono (compl_subset_compl.mpr (subset_biUnion_of_mem hi))
    obtain ⟨xᵢ, hxᵢ⟩ := (hG_conn i hi).nonempty
    have hk_xi := lintegral_quasihyperbolicDist_rpow_lt_top_of_isLsAveraging hs (hG_open i hi)
      (hG_conn i hi) (hG_bdd i hi) hGc hr hw hxᵢ (hG_avg i hi)
    obtain ⟨_, hνG_top⟩ := set_ball_subset_of_isOpen_isBounded (hG_open i hi) (hG_bdd i hi)
      hGc hr hw hxᵢ
    let C₀ : ℝ := quasihyperbolicDist U xᵢ z₀
    have hm_g : AEMeasurable (fun z ↦ ENNReal.ofReal (quasihyperbolicDist (G i) z xᵢ) ^ s)
        ((μ.withDensity w).restrict (G i)) := by
      have haes : AEStronglyMeasurable (fun z ↦ quasihyperbolicDist (G i) z xᵢ)
          ((μ.withDensity w).restrict (G i)) :=
        (continuousOn_quasihyperbolicDist_right (hG_open i hi) (hG_conn i hi) hGc
          hxᵢ).aestronglyMeasurable (μ := μ.withDensity w) (hG_open i hi).measurableSet
      exact haes.aemeasurable.ennreal_ofReal.pow_const s
    have hle : ∫⁻ z in G i, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s ∂(μ.withDensity w) ≤
        (2 : ℝ≥0∞) ^ s * (∫⁻ z in G i, ENNReal.ofReal (quasihyperbolicDist (G i) z xᵢ) ^ s
            ∂(μ.withDensity w) +
          ENNReal.ofReal C₀ ^ s * (μ.withDensity w) (G i)) := by
      calc ∫⁻ z in G i, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s ∂(μ.withDensity w)
        _ ≤ ∫⁻ z in G i, (2 : ℝ≥0∞) ^ s *
              (ENNReal.ofReal (quasihyperbolicDist (G i) z xᵢ) ^ s + ENNReal.ofReal C₀ ^ s)
              ∂(μ.withDensity w) := setLIntegral_mono_ae' (hG_open i hi).measurableSet
            (.of_forall fun z hz ↦ by
              have htri := quasihyperbolicDist_triangle hU_open hU_conn hU_compl
                (mem_biUnion hi hz) (mem_biUnion hi hxᵢ) hz₀
              have hmono := Metric.quasihyperbolicDist_mono_of_subset_of_isConnected (hG_open i hi)
                (hG_conn i hi) hU_open hU_compl (subset_biUnion_of_mem hi) hz hxᵢ
              have hsum : ENNReal.ofReal (quasihyperbolicDist U z z₀) ≤
                  ENNReal.ofReal (quasihyperbolicDist (G i) z xᵢ) + ENNReal.ofReal C₀ := by
                rw [← ENNReal.ofReal_add (quasihyperbolicDist_nonneg _ _ _)
                  (quasihyperbolicDist_nonneg _ _ _)]
                exact ENNReal.ofReal_le_ofReal (htri.trans (add_le_add hmono le_rfl))
              exact (ENNReal.rpow_le_rpow hsum hs0.le).trans
                (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs0.le))
        _ = _ := by
            have htop2 : (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top
            rw [lintegral_const_mul' _ _ htop2,
              lintegral_add_right _ measurable_const, setLIntegral_const,
              mul_comm _ ((μ.withDensity w) (G i))]
    exact hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofNat_ne_top)
      (ENNReal.add_lt_top.mpr ⟨hk_xi, ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofReal_ne_top) hνG_top⟩))
  have hU_int : ∫⁻ z in U, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s ∂(μ.withDensity w) < ⊤ :=
    (calc ∫⁻ z in U, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s ∂(μ.withDensity w)
      _ ≤ ∫⁻ z in ⋃ i : I, G i.val, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s
            ∂(μ.withDensity w) := lintegral_mono_set (by intro z hz; simpa [U] using hz)
      _ ≤ ∑' i : I, ∫⁻ z in G i.val, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s
            ∂(μ.withDensity w) := lintegral_iUnion_le _ _
      _ = ∑ i ∈ I, ∫⁻ z in G i, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s
            ∂(μ.withDensity w) := Finset.tsum_subtype' I (fun i ↦
              ∫⁻ z in G i, ENNReal.ofReal (quasihyperbolicDist U z z₀) ^ s
                ∂(μ.withDensity w))).trans_lt
      (ENNReal.sum_lt_top.mpr fun i hi ↦ hG_int i hi)
  exact isLsAveraging_of_lintegral_quasihyperbolicDist_rpow_lt_top hs hU_open hU_conn hU_bdd
    hU_compl hr hw hz₀ hU_int

/-- **Finite connected union with mixed exponents**: if each $G_i$ ($i \in I$, $I$ nonempty) is a
bounded connected open $L^{t_i}(\nu)$-averaging domain and $U = \bigcup_{i \in I} G_i$ is
connected and proper, then $U$ is $L^s(\nu)$-averaging for $s = \min_{i \in I} t_i$. -/
theorem isLsAveraging_biUnion_min_of_isConnected {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {G : ι → Set E} {t : ι → ℝ} {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ} {w : E → ℝ≥0∞}
    (hG_open : ∀ i ∈ I, IsOpen (G i)) (hG_conn : ∀ i ∈ I, IsConnected (G i))
    (hG_bdd : ∀ i ∈ I, Bornology.IsBounded (G i)) (hU_conn : IsConnected (⋃ i ∈ I, G i))
    (hU_compl : (⋃ i ∈ I, G i)ᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w)
    (hG_avg : ∀ i ∈ I, IsLsAveraging (μ.withDensity w) (G i) (t i)) :
    IsLsAveraging (μ.withDensity w) (⋃ i ∈ I, G i) (I.inf' hI t) := by
  have hs_ge1 : 1 ≤ I.inf' hI t := Finset.le_inf' hI _ fun i hi ↦ (hG_avg i hi).one_le
  refine isLsAveraging_biUnion_of_isConnected hs_ge1 hG_open hG_conn hG_bdd hU_conn hU_compl hr hw
    fun i hi ↦ ?_
  have hGc : (G i)ᶜ.Nonempty := hU_compl.mono (compl_subset_compl.mpr (subset_biUnion_of_mem hi))
  exact (hG_avg i hi).mono_exponent_of_isMuckenhouptWeight hs_ge1 (Finset.inf'_le t hi)
    (hG_open i hi) (hG_conn i hi) (hG_bdd i hi) hGc hr hw

end MonotonicityAndUnions

end MeasureTheory
