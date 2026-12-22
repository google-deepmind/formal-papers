module

public import Mathlib.MeasureTheory.Integral.Average

/-!
# Muckenhoupt `A₁` and `Aₚ` Characteristics and Weight Classes

This module defines the Muckenhoupt $A_1$ and $A_p$ ($1 < p < \infty$) characteristics and weight
classes on pseudometric measure spaces, together with their essential-infimum and
almost-everywhere congruence API.

## Main declarations

* `MeasureTheory.muckenhouptA1Char`, `MeasureTheory.muckenhouptA1Char_eq_iSup_essInf`,
  `MeasureTheory.muckenhouptA1Char_le_iff_essInf`, `MeasureTheory.muckenhouptA1Char_le_iff`,
  `MeasureTheory.muckenhouptA1Char_congr_ae`: Muckenhoupt $A_1$ characteristic and essential-infimum
  representation.
* `MeasureTheory.IsMuckenhouptA1With`, `MeasureTheory.isMuckenhouptA1With_iff_muckenhouptA1Char_le`,
  `MeasureTheory.IsMuckenhouptA1`, `MeasureTheory.isMuckenhouptA1_iff_muckenhouptA1Char_lt_top`:
  quantitative and qualitative $A_1$ weight predicates.
* `MeasureTheory.muckenhouptApChar`, `MeasureTheory.muckenhouptApChar_le_iff`,
  `MeasureTheory.mul_setLAverage_rpow_le_muckenhouptApChar`,
  `MeasureTheory.muckenhouptApChar_congr_ae`: Muckenhoupt $A_p$ characteristic and pairing bounds.
* `MeasureTheory.IsMuckenhouptApWith`, `MeasureTheory.IsMuckenhouptAp`,
  `MeasureTheory.isMuckenhouptAp_iff_exists_isMuckenhouptApWith`: quantitative and qualitative $A_p$
  weight predicates.

## References

* Cong Hoang, Kabe Moen, Carlos Pérez, *A new look at subrepresentation formulas*,
  arXiv:2406.13772 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric
open scoped ENNReal NNReal

namespace MeasureTheory

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The Muckenhoupt $A_1$ characteristic $[w]_{A_1(\mu)} \in [0, \infty]$ of a weight
`w : X → ℝ≥0∞` on a pseudometric measure space `(X, μ)`: the infimum of all thresholds `K : ℝ≥0∞`
such that on every open ball `B = ball x r` (`0 < r`) of finite nonzero `μ`-measure,
`⨍⁻ z in B, w z ∂μ ≤ K * w y` holds for `μ`-almost every `y ∈ B`. -/
noncomputable def muckenhouptA1Char (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {K : ℝ≥0∞ | ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
    ∀ᵐ y ∂μ.restrict (ball x r), ⨍⁻ z in ball x r, w z ∂μ ≤ K * w y}

theorem muckenhouptA1Char_def (μ : Measure X) (w : X → ℝ≥0∞) :
    muckenhouptA1Char μ w =
      sInf {K : ℝ≥0∞ | ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
        ∀ᵐ y ∂μ.restrict (ball x r), ⨍⁻ z in ball x r, w z ∂μ ≤ K * w y} :=
  rfl

/-- Exact representation of `muckenhouptA1Char` via essential infima on open balls of finite
positive measure:
`[w]_{A_1(μ)} = ⨆_{x, r > 0, 0 < μ(B(x, r)) < ∞} (⨍⁻_{B(x, r)} w ∂μ) * (essInf_{B(x, r)} w)⁻¹`. -/
theorem muckenhouptA1Char_eq_iSup_essInf (μ : Measure X) (w : X → ℝ≥0∞) :
    muckenhouptA1Char μ w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r) (_ : μ (ball x r) ≠ 0) (_ : μ (ball x r) ≠ ∞),
        (⨍⁻ z in ball x r, w z ∂μ) * (essInf w (μ.restrict (ball x r)))⁻¹ := by
  set M : ℝ≥0∞ :=
    ⨆ (x : X) (r : ℝ) (_ : 0 < r) (_ : μ (ball x r) ≠ 0) (_ : μ (ball x r) ≠ ∞),
      (⨍⁻ z in ball x r, w z ∂μ) * (essInf w (μ.restrict (ball x r)))⁻¹
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne M ∞ with hM | hM
    · simp [hM]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ sInf_le fun x r hr h0 htop ↦ ?_
    set A := ⨍⁻ z in ball x r, w z ∂μ
    set I := essInf w (μ.restrict (ball x r))
    have hK0 : M + ε ≠ 0 := (ENNReal.coe_pos.mpr hε).trans_le le_add_self |>.ne'
    have hKtop : M + ε ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hM, ENNReal.coe_ne_top⟩
    have hAI : A * I⁻¹ ≤ M + ε :=
      (le_iSup₂_of_le x r <| le_iSup₂_of_le hr h0 <| le_iSup (fun _ ↦ A * I⁻¹) htop).trans
        le_self_add
    have hAKI : A ≤ (M + ε) * I :=
      (ENNReal.div_le_iff_le_mul (.inr hKtop) (.inr hK0)).mp (div_eq_mul_inv A I ▸ hAI)
    filter_upwards [ae_essInf_le (μ := μ.restrict (ball x r)) (f := w)] with y hy
    exact hAKI.trans (mul_le_mul_right hy _)
  · refine le_sInf fun K hK ↦ iSup₂_le fun x r ↦ iSup₂_le fun hr h0 ↦ iSup_le fun htop ↦ ?_
    rcases eq_or_ne K ∞ with rfl | hKtop
    · exact le_top
    set ν := μ.restrict (ball x r)
    have hν : NeZero ν := ⟨Measure.measure_univ_ne_zero.mp (by simpa [ν] using h0)⟩
    set A := ⨍⁻ z in ball x r, w z ∂μ
    set I := essInf w ν
    rcases eq_or_ne A 0 with hA0 | hA0
    · simp [hA0]
    have hK0 : K ≠ 0 := by
      rintro rfl
      obtain ⟨y, hy⟩ := (hK x r hr h0 htop).exists
      exact hA0 (nonpos_iff_eq_zero.mp (by simpa using hy))
    have hAK_le_I : A / K ≤ I := le_essInf_of_ae_le (A / K) <|
      (hK x r hr h0 htop).mono fun _ hy ↦ ENNReal.div_le_of_le_mul' hy
    have hA_le : A ≤ K * I := mul_comm I K ▸
      (ENNReal.div_le_iff_le_mul (.inl hK0) (.inl hKtop)).mp hAK_le_I
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul hA_le

/-- Unconditional upper-bound characterization of `muckenhouptA1Char` via ball essential infima. -/
theorem muckenhouptA1Char_le_iff_essInf {μ : Measure X} {w : X → ℝ≥0∞} {K : ℝ≥0∞} :
    muckenhouptA1Char μ w ≤ K ↔
      ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
        (⨍⁻ z in ball x r, w z ∂μ) * (essInf w (μ.restrict (ball x r)))⁻¹ ≤ K := by
  rw [muckenhouptA1Char_eq_iSup_essInf]
  simp only [iSup_le_iff]

/-- For any weight satisfying `0 < w x < ∞` `μ`-almost everywhere and any threshold `K : ℝ≥0∞`
(including `0` and `∞`), `muckenhouptA1Char μ w ≤ K` holds if and only if the pointwise $A_1$
inequality with constant `K` holds almost everywhere on every ball of finite positive measure. -/
theorem muckenhouptA1Char_le_iff {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {K : ℝ≥0∞} :
    muckenhouptA1Char μ w ≤ K ↔
      ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
        ∀ᵐ y ∂μ.restrict (ball x r), ⨍⁻ z in ball x r, w z ∂μ ≤ K * w y := by
  rcases eq_or_ne K ∞ with rfl | hKtop
  · refine ⟨fun _ x r _ _ _ ↦ ?_, fun h ↦ sInf_le h⟩
    filter_upwards [ae_restrict_of_ae hw] with y hy
    simp [ENNReal.top_mul hy.1.ne']
  rcases eq_or_ne K 0 with rfl | hK0
  · refine ⟨fun h x r hr h0 htop ↦ ?_, fun h ↦ sInf_le h⟩
    set ν := μ.restrict (ball x r)
    have hν : NeZero ν := ⟨Measure.measure_univ_ne_zero.mp (by simpa [ν] using h0)⟩
    have hAI := muckenhouptA1Char_le_iff_essInf.mp h x r hr h0 htop
    obtain ⟨y, hyI, hyw⟩ := ((ae_essInf_le (μ := ν) (f := w)).and (ae_restrict_of_ae hw)).exists
    have hinv0 : (essInf w ν)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (hyI.trans_lt hyw.2).ne
    have hA0 : ⨍⁻ z in ball x r, w z ∂μ = 0 :=
      (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hAI)).resolve_right hinv0
    exact .of_forall fun _ ↦ by rw [hA0]; exact zero_le
  · refine ⟨fun h x r hr h0 htop ↦ ?_, fun h ↦ sInf_le h⟩
    have hAKI : ⨍⁻ z in ball x r, w z ∂μ ≤ K * essInf w (μ.restrict (ball x r)) :=
      (ENNReal.div_le_iff_le_mul (.inr hKtop) (.inr hK0)).mp <| by
        rw [div_eq_mul_inv]
        exact muckenhouptA1Char_le_iff_essInf.mp h x r hr h0 htop
    filter_upwards [ae_essInf_le (μ := μ.restrict (ball x r)) (f := w)] with y hy
    exact hAKI.trans (mul_le_mul_right hy K)

/-- Almost-everywhere congruence of `muckenhouptA1Char`. -/
theorem muckenhouptA1Char_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞} (h : w₁ =ᵐ[μ] w₂) :
    muckenhouptA1Char μ w₁ = muckenhouptA1Char μ w₂ := by
  rw [muckenhouptA1Char_eq_iSup_essInf, muckenhouptA1Char_eq_iSup_essInf]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ ?_
  have hr : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_restrict_of_ae h
  rw [laverage_congr hr, essInf_congr_ae hr]

/-- A weight `w : X → ℝ≥0∞` satisfies the Muckenhoupt $A_1$ condition with finite constant
`K : ℝ≥0` if `0 < w x < ∞` for `μ`-almost every `x` and `⨍⁻ z in B, w z ∂μ ≤ K * w y` holds for
`μ`-almost every `y ∈ B` on every open ball `B = ball x r` (`0 < r`) with `0 < μ B < ∞`. -/
def IsMuckenhouptA1With (μ : Measure X) (K : ℝ≥0) (w : X → ℝ≥0∞) : Prop :=
  (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
    ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
      ∀ᵐ y ∂μ.restrict (ball x r), ⨍⁻ z in ball x r, w z ∂μ ≤ K * w y

theorem isMuckenhouptA1With_def (μ : Measure X) (K : ℝ≥0) (w : X → ℝ≥0∞) :
    IsMuckenhouptA1With μ K w =
      ((∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
        ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
          ∀ᵐ y ∂μ.restrict (ball x r), ⨍⁻ z in ball x r, w z ∂μ ≤ K * w y) :=
  rfl

@[simp, grind =]
theorem isMuckenhouptA1With_iff {μ : Measure X} {K : ℝ≥0} {w : X → ℝ≥0∞} :
    IsMuckenhouptA1With μ K w ↔
      (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
        ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
          ∀ᵐ y ∂μ.restrict (ball x r), ⨍⁻ z in ball x r, w z ∂μ ≤ K * w y :=
  Iff.rfl

/-- Characterization of `IsMuckenhouptA1With μ K w` via `muckenhouptA1Char μ w ≤ K`. -/
theorem isMuckenhouptA1With_iff_muckenhouptA1Char_le {μ : Measure X} {K : ℝ≥0} {w : X → ℝ≥0∞} :
    IsMuckenhouptA1With μ K w ↔
      (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptA1Char μ w ≤ K :=
  ⟨fun ⟨hw, h⟩ ↦ ⟨hw, (muckenhouptA1Char_le_iff hw).mpr h⟩,
    fun ⟨hw, h⟩ ↦ ⟨hw, (muckenhouptA1Char_le_iff hw).mp h⟩⟩

/-- Any weight satisfying `IsMuckenhouptA1With μ K w` has `muckenhouptA1Char μ w ≤ K`. -/
theorem IsMuckenhouptA1With.muckenhouptA1Char_le {μ : Measure X} {K : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptA1With μ K w) :
    muckenhouptA1Char μ w ≤ K :=
  (isMuckenhouptA1With_iff_muckenhouptA1Char_le.mp h).2

/-- Monotonicity of `IsMuckenhouptA1With` in the constant `K`. -/
theorem IsMuckenhouptA1With.mono {μ : Measure X} {K₁ K₂ : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptA1With μ K₁ w) (hK : K₁ ≤ K₂) :
    IsMuckenhouptA1With μ K₂ w := by
  rw [isMuckenhouptA1With_iff_muckenhouptA1Char_le] at h ⊢
  exact ⟨h.1, h.2.trans (ENNReal.coe_le_coe.mpr hK)⟩

/-- Transfer of `IsMuckenhouptA1With` along `μ`-almost-everywhere equality. -/
theorem IsMuckenhouptA1With.congr_ae {μ : Measure X} {K : ℝ≥0} {w₁ w₂ : X → ℝ≥0∞}
    (h₁ : IsMuckenhouptA1With μ K w₁) (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptA1With μ K w₂ := by
  rw [isMuckenhouptA1With_iff_muckenhouptA1Char_le] at h₁ ⊢
  exact ⟨by filter_upwards [h₁.1, hw] with _ hx hxeq; rwa [← hxeq],
    muckenhouptA1Char_congr_ae hw ▸ h₁.2⟩

/-- Almost-everywhere congruence equivalence for `IsMuckenhouptA1With`. -/
theorem isMuckenhouptA1With_congr_ae {μ : Measure X} {K : ℝ≥0} {w₁ w₂ : X → ℝ≥0∞}
    (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptA1With μ K w₁ ↔ IsMuckenhouptA1With μ K w₂ :=
  ⟨fun h ↦ h.congr_ae hw, fun h ↦ h.congr_ae hw.symm⟩

/-- A weight `w : X → ℝ≥0∞` belongs to the Muckenhoupt class $A_1(\mu)$ if it satisfies
`IsMuckenhouptA1With μ K w` for some finite constant `K : ℝ≥0`. -/
def IsMuckenhouptA1 (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  ∃ K : ℝ≥0, IsMuckenhouptA1With μ K w

theorem isMuckenhouptA1_def (μ : Measure X) (w : X → ℝ≥0∞) :
    IsMuckenhouptA1 μ w = ∃ K : ℝ≥0, IsMuckenhouptA1With μ K w :=
  rfl

@[simp, grind =]
theorem isMuckenhouptA1_iff {μ : Measure X} {w : X → ℝ≥0∞} :
    IsMuckenhouptA1 μ w ↔ ∃ K : ℝ≥0, IsMuckenhouptA1With μ K w :=
  Iff.rfl

/-- Every weight satisfying `IsMuckenhouptA1With μ K w` belongs to `IsMuckenhouptA1 μ w`. -/
theorem IsMuckenhouptA1With.isMuckenhouptA1 {μ : Measure X} {K : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptA1With μ K w) :
    IsMuckenhouptA1 μ w :=
  ⟨K, h⟩

/-- Characterization of `IsMuckenhouptA1 μ w` via finiteness of `muckenhouptA1Char μ w`. -/
theorem isMuckenhouptA1_iff_muckenhouptA1Char_lt_top {μ : Measure X} {w : X → ℝ≥0∞} :
    IsMuckenhouptA1 μ w ↔
      (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptA1Char μ w < ∞ := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨hK.1, hK.muckenhouptA1Char_le.trans_lt ENNReal.coe_lt_top⟩,
    fun ⟨hw, hlt⟩ ↦ ⟨(muckenhouptA1Char μ w).toNNReal, ?_⟩⟩
  rw [isMuckenhouptA1With_iff_muckenhouptA1Char_le, ENNReal.coe_toNNReal hlt.ne]
  exact ⟨hw, le_rfl⟩

/-- Almost-everywhere congruence equivalence for `IsMuckenhouptA1`. -/
theorem isMuckenhouptA1_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞} (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptA1 μ w₁ ↔ IsMuckenhouptA1 μ w₂ :=
  exists_congr fun _ ↦ isMuckenhouptA1With_congr_ae hw

/-- Transfer of `IsMuckenhouptA1` along `μ`-almost-everywhere equality. -/
theorem IsMuckenhouptA1.congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (h₁ : IsMuckenhouptA1 μ w₁) (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptA1 μ w₂ :=
  (isMuckenhouptA1_congr_ae hw).mp h₁

/-- The Muckenhoupt $A_p$ characteristic $[w]_{A_p(\mu)} \in [0, \infty]$ of a weight
`w : X → ℝ≥0∞` at exponent `p : ℝ`:
`⨆_{x, r > 0, 0 < μ(B(x, r)) < ∞} (⨍⁻_{B(x, r)} w ∂μ) * (⨍⁻_{B(x, r)} w^(-1/(p-1)) ∂μ)^(p - 1)`. -/
noncomputable def muckenhouptApChar (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r) (_ : μ (ball x r) ≠ 0) (_ : μ (ball x r) ≠ ∞),
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ y in ball x r, w y ^ (-1 / (p - 1)) ∂μ) ^ (p - 1)

theorem muckenhouptApChar_def (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    muckenhouptApChar μ p w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r) (_ : μ (ball x r) ≠ 0) (_ : μ (ball x r) ≠ ∞),
        (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ y in ball x r, w y ^ (-1 / (p - 1)) ∂μ) ^ (p - 1) :=
  rfl

/-- Upper-bound characterization of `muckenhouptApChar` across open balls of finite positive
measure. -/
theorem muckenhouptApChar_le_iff {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} {C : ℝ≥0∞} :
    muckenhouptApChar μ p w ≤ C ↔
      ∀ (x : X) (r : ℝ), 0 < r → μ (ball x r) ≠ 0 → μ (ball x r) ≠ ∞ →
        (⨍⁻ z in ball x r, w z ∂μ) *
          (⨍⁻ y in ball x r, w y ^ (-1 / (p - 1)) ∂μ) ^ (p - 1) ≤ C := by
  rw [muckenhouptApChar_def]
  simp only [iSup_le_iff]

/-- On any open ball `B = ball x r` (`0 < r`) of finite positive `μ`-measure, the $A_p$ pairing
product is bounded above by `muckenhouptApChar μ p w`. -/
theorem mul_setLAverage_rpow_le_muckenhouptApChar {μ : Measure X} (p : ℝ) (w : X → ℝ≥0∞)
    {x : X} {r : ℝ} (hr : 0 < r) (h0 : μ (ball x r) ≠ 0) (htop : μ (ball x r) ≠ ∞) :
    (⨍⁻ z in ball x r, w z ∂μ) * (⨍⁻ y in ball x r, w y ^ (-1 / (p - 1)) ∂μ) ^ (p - 1) ≤
      muckenhouptApChar μ p w :=
  muckenhouptApChar_le_iff.mp le_rfl x r hr h0 htop

/-- Almost-everywhere congruence of `muckenhouptApChar`. -/
theorem muckenhouptApChar_congr_ae {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h : w₁ =ᵐ[μ] w₂) :
    muckenhouptApChar μ p w₁ = muckenhouptApChar μ p w₂ := by
  rw [muckenhouptApChar_def, muckenhouptApChar_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ ?_
  have hr : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_restrict_of_ae h
  rw [laverage_congr hr, laverage_congr (f := fun y ↦ w₁ y ^ (-1 / (p - 1)))
    (g := fun y ↦ w₂ y ^ (-1 / (p - 1))) (hr.mono fun y hy ↦ by dsimp only; rw [hy])]

/-- A weight `w : X → ℝ≥0∞` satisfies the Muckenhoupt $A_p$ condition with finite constant
`K : ℝ≥0` if `0 < w x < ∞` for `μ`-almost every `x` and `muckenhouptApChar μ p w ≤ K`. -/
def IsMuckenhouptApWith (μ : Measure X) (p : ℝ) (K : ℝ≥0) (w : X → ℝ≥0∞) : Prop :=
  (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptApChar μ p w ≤ K

theorem isMuckenhouptApWith_def (μ : Measure X) (p : ℝ) (K : ℝ≥0) (w : X → ℝ≥0∞) :
    IsMuckenhouptApWith μ p K w =
      ((∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptApChar μ p w ≤ K) :=
  rfl

@[simp, grind =]
theorem isMuckenhouptApWith_iff {μ : Measure X} {p : ℝ} {K : ℝ≥0} {w : X → ℝ≥0∞} :
    IsMuckenhouptApWith μ p K w ↔
      (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptApChar μ p w ≤ K :=
  Iff.rfl

/-- Monotonicity of `IsMuckenhouptApWith` in the constant `K`. -/
theorem IsMuckenhouptApWith.mono {μ : Measure X} {p : ℝ} {K₁ K₂ : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptApWith μ p K₁ w) (hK : K₁ ≤ K₂) :
    IsMuckenhouptApWith μ p K₂ w :=
  ⟨h.1, h.2.trans (ENNReal.coe_le_coe.mpr hK)⟩

/-- Transfer of `IsMuckenhouptApWith` along `μ`-almost-everywhere equality. -/
theorem IsMuckenhouptApWith.congr_ae {μ : Measure X} {p : ℝ} {K : ℝ≥0} {w₁ w₂ : X → ℝ≥0∞}
    (h₁ : IsMuckenhouptApWith μ p K w₁) (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptApWith μ p K w₂ :=
  ⟨by filter_upwards [h₁.1, hw] with _ hx hxeq; rwa [← hxeq],
    muckenhouptApChar_congr_ae hw ▸ h₁.2⟩

/-- Almost-everywhere congruence equivalence for `IsMuckenhouptApWith`. -/
theorem isMuckenhouptApWith_congr_ae {μ : Measure X} {p : ℝ} {K : ℝ≥0} {w₁ w₂ : X → ℝ≥0∞}
    (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptApWith μ p K w₁ ↔ IsMuckenhouptApWith μ p K w₂ :=
  ⟨fun h ↦ h.congr_ae hw, fun h ↦ h.congr_ae hw.symm⟩

/-- A weight `w : X → ℝ≥0∞` belongs to the Muckenhoupt class $A_p(\mu)$ if `0 < w x < ∞`
`μ`-almost everywhere and `muckenhouptApChar μ p w < ∞`. -/
def IsMuckenhouptAp (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) : Prop :=
  (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptApChar μ p w < ∞

theorem isMuckenhouptAp_def (μ : Measure X) (p : ℝ) (w : X → ℝ≥0∞) :
    IsMuckenhouptAp μ p w =
      ((∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptApChar μ p w < ∞) :=
  rfl

@[simp, grind =]
theorem isMuckenhouptAp_iff {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} :
    IsMuckenhouptAp μ p w ↔
      (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ muckenhouptApChar μ p w < ∞ :=
  Iff.rfl

/-- Every weight satisfying `IsMuckenhouptApWith μ p K w` belongs to `IsMuckenhouptAp μ p w`. -/
theorem IsMuckenhouptApWith.isMuckenhouptAp {μ : Measure X} {p : ℝ} {K : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsMuckenhouptApWith μ p K w) :
    IsMuckenhouptAp μ p w :=
  ⟨h.1, h.2.trans_lt ENNReal.coe_lt_top⟩

/-- Equivalence of `IsMuckenhouptAp μ p w` with existence of a finite constant `K : ℝ≥0`
satisfying `IsMuckenhouptApWith μ p K w`. -/
theorem isMuckenhouptAp_iff_exists_isMuckenhouptApWith {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} :
    IsMuckenhouptAp μ p w ↔ ∃ K : ℝ≥0, IsMuckenhouptApWith μ p K w := by
  refine ⟨fun ⟨hw, hlt⟩ ↦ ⟨(muckenhouptApChar μ p w).toNNReal, hw, ?_⟩,
    fun ⟨_, hK⟩ ↦ hK.isMuckenhouptAp⟩
  rw [ENNReal.coe_toNNReal hlt.ne]

/-- Transfer of `IsMuckenhouptAp` along `μ`-almost-everywhere equality. -/
theorem IsMuckenhouptAp.congr_ae {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h₁ : IsMuckenhouptAp μ p w₁) (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptAp μ p w₂ :=
  ⟨by filter_upwards [h₁.1, hw] with _ hx hxeq; rwa [← hxeq],
    muckenhouptApChar_congr_ae hw ▸ h₁.2⟩

/-- Almost-everywhere congruence equivalence for `IsMuckenhouptAp`. -/
theorem isMuckenhouptAp_congr_ae {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptAp μ p w₁ ↔ IsMuckenhouptAp μ p w₂ :=
  ⟨fun h ↦ h.congr_ae hw, fun h ↦ h.congr_ae hw.symm⟩

end Definitions

end MeasureTheory
