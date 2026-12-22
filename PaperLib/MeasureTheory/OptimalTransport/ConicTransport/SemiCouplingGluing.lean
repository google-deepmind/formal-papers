module

public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.TensorHellinger
public import TauCeti.MeasureTheory.OptimalTransport.Gluing

import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Triangle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Semi-Coupling Gluing and Tensor Hellinger Pushforward Inequalities

Develops the measure-theoretic gluing construction for heterogeneous semi-couplings following
Chizat, Peyré, Schmitzer, and Vialard (*J. Funct. Anal.* 274 (2018), Theorem 3.7) together with
measure-monotonicity, positive-density restriction, and pushforward inequalities for weighted
product Hellinger affinities:

1. **Measure-monotonicity and positive-density restriction**:
   `MeasureTheory.hellingerPairing_mono_measures`,
   `MeasureTheory.prodHellingerPairing_mono_measures`,
   `MeasureTheory.prodHellingerPairing_restrict_rnDeriv_pos_left`, and
   `MeasureTheory.prodHellingerPairing_restrict_rnDeriv_pos_right`.
2. **Composed heterogeneous semi-couplings (`gluedSemiCouplingLeft`, `gluedSemiCouplingRight`)**:
   explicit Radon–Nikodym composition of `(γ₀, γ₁)` on `X₁ × X₂` and `(σ₀, σ₁)` on `X₂ × X₃`
   along a three-space gluing `τ` on `X₁ × X₂ × X₃`, marginal preservation
   (`MeasureTheory.isHeteroSemiCoupling_glued`), finiteness, mass decompositions, and standard
   Borel existence (`MeasureTheory.exists_semiCoupling_glue`,
   `MeasureTheory.exists_semiCoupling_glue_left`).
3. **Product Hellinger lift identities and pushforward lower bound**:
   `MeasureTheory.prodHellingerPairing_eq_integral_gluedDensityLeft`,
   `MeasureTheory.prodHellingerPairing_eq_integral_gluedDensityRight`, and
   `MeasureTheory.le_prodHellingerPairing_gluedSemiCoupling`.

## Main declarations

- `MeasureTheory.hellingerPairing_mono_measures`,
  `MeasureTheory.prodHellingerPairing_mono_measures`,
  `MeasureTheory.prodHellingerPairing_restrict_rnDeriv_pos_left`,
  `MeasureTheory.prodHellingerPairing_restrict_rnDeriv_pos_right`.
- `MeasureTheory.gluedDensityLeft`, `MeasureTheory.gluedDensityRight`,
  `MeasureTheory.gluedSemiCouplingLeft`, `MeasureTheory.gluedSemiCouplingRight`,
  `MeasureTheory.isFiniteMeasure_gluedSemiCouplingLeft`,
  `MeasureTheory.isFiniteMeasure_gluedSemiCouplingRight`,
  `MeasureTheory.isHeteroSemiCoupling_glued`,
  `MeasureTheory.exists_semiCoupling_glue`, `MeasureTheory.exists_semiCoupling_glue_left`.
- `MeasureTheory.prodHellingerPairing_eq_integral_gluedDensityLeft`,
  `MeasureTheory.prodHellingerPairing_eq_integral_gluedDensityRight`,
  `MeasureTheory.le_prodHellingerPairing_gluedSemiCoupling`.

## References

* Mary Chriselda Antony Oliver, Emmanuel Hartman, Tom Needham, *Conic Formulations of Transport
  Metrics for Unbalanced Measure Networks and Hypernetworks*, arXiv:2508.10888 (2026) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Monotonicity and Positive-Density Restriction of Hellinger Pairings -/

section MonoAndRestrict

private lemma restrict_rnDeriv_pos_ac {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.restrict {z | 0 < ν.rnDeriv (μ + ν) z} ≪ ν := by
  set γ := μ + ν
  set A : Set α := {z | 0 < ν.rnDeriv γ z}
  have hA : MeasurableSet A := Measure.measurable_rnDeriv ν γ measurableSet_Ioi
  have hνγ : ν ≪ γ := (Measure.le_add_left le_rfl).absolutelyContinuous
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  rw [Measure.restrict_apply hs]
  have hνsA : ν (s ∩ A) = 0 := measure_mono_null inter_subset_left hνs
  rw [← Measure.withDensity_rnDeriv_eq ν γ hνγ, withDensity_apply _ (hs.inter hA),
    setLIntegral_eq_zero_iff' (hs.inter hA) (Measure.measurable_rnDeriv ν γ).aemeasurable] at hνsA
  have hγsA : γ (s ∩ A) = 0 := measure_mono_null
    (fun z hz ↦ (show ¬(z ∈ s ∩ A → ν.rnDeriv γ z = 0) from fun h ↦ hz.2.ne' (h hz)))
    (ae_iff.1 hνsA)
  exact nonpos_iff_eq_zero.1 (((Measure.le_add_right le_rfl : μ ≤ γ) (s ∩ A)).trans_eq hγsA)

private lemma rnDeriv_le_of_le_ae {α : Type*} [MeasurableSpace α]
    {μ μ' ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν]
    (hμμ' : μ ≤ μ') (hμ'ν : μ' ≪ ν) :
    ∀ᵐ a ∂ν, μ.rnDeriv ν a ≤ μ'.rnDeriv ν a := by
  let s : Set α := {a | ¬(μ.rnDeriv μ' a ≤ 1)}
  have hs : MeasurableSet s := (Measure.measurable_rnDeriv _ _ measurableSet_Iic).compl
  have hμ's : μ' s = 0 := ae_iff.1 (Measure.rnDeriv_le_one_of_le hμμ')
  have hwd : ∫⁻ a in s, μ'.rnDeriv ν a ∂ν = 0 := by
    rw [Measure.setLIntegral_rnDeriv hμ'ν, hμ's]
  have hzero : ∀ᵐ a ∂ν, a ∈ s → μ'.rnDeriv ν a = 0 :=
    (setLIntegral_eq_zero_iff' hs (Measure.measurable_rnDeriv _ _).aemeasurable).1 hwd
  filter_upwards [hzero, Measure.rnDeriv_mul_rnDeriv hμμ'.absolutelyContinuous] with a ha hmul
  rw [← hmul, Pi.mul_apply]
  by_cases has : a ∈ s
  · simp [ha has]
  · exact (mul_le_mul_of_nonneg_right (not_not.1 has) bot_le).trans_eq (one_mul _)

private lemma prod_le_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ μ' : Measure A} {ν ν' : Measure B} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hμ : μ ≤ μ') (hν : ν ≤ ν') : μ.prod ν ≤ μ'.prod ν' :=
  Measure.le_iff.2 fun s hs ↦ by
    rw [Measure.prod_apply hs, Measure.prod_apply hs]
    exact (lintegral_mono fun a ↦ hν _).trans (lintegral_mono' hμ le_rfl)

/-- Measure-monotonicity of `MeasureTheory.hellingerPairing` for bounded nonnegative measurable
weights: if `μ₀ ≤ μ₀'` and `μ₁ ≤ μ₁'`, then
`hellingerPairing Φ μ₀ μ₁ ≤ hellingerPairing Φ μ₀' μ₁'`. -/
theorem hellingerPairing_mono_measures {Z : Type*} [MeasurableSpace Z]
    {Φ : Z → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ z, 0 ≤ Φ z)
    {M : ℝ} (hΦ_bdd : ∀ z, |Φ z| ≤ M)
    {μ₀ μ₀' μ₁ μ₁' : Measure Z}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₀'] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₁']
    (hμ₀ : μ₀ ≤ μ₀') (hμ₁ : μ₁ ≤ μ₁') :
    hellingerPairing Φ μ₀ μ₁ ≤ hellingerPairing Φ μ₀' μ₁' := by
  set γ := μ₀' + μ₁'
  have h0_top : μ₀' ≪ γ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have h1_top : μ₁' ≪ γ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have h0 : μ₀ ≪ γ := hμ₀.absolutelyContinuous.trans h0_top
  have h1 : μ₁ ≪ γ := hμ₁.absolutelyContinuous.trans h1_top
  rw [hellingerPairing_eq_of_ac hΦ_meas hΦ_nn h0 h1, hellingerPairing_def]
  refine integral_mono_ae (integrable_hellinger_integrand hΦ_meas hΦ_bdd μ₀ μ₁ γ)
    (integrable_hellinger_integrand hΦ_meas hΦ_bdd μ₀' μ₁' γ) ?_
  filter_upwards [rnDeriv_le_of_le_ae hμ₀ h0_top, rnDeriv_le_of_le_ae hμ₁ h1_top,
    Measure.rnDeriv_lt_top μ₀' γ, Measure.rnDeriv_lt_top μ₁' γ] with z hz0 hz1 hlt0 hlt1
  have hs0 : Real.sqrt (μ₀.rnDeriv γ z).toReal ≤ Real.sqrt (μ₀'.rnDeriv γ z).toReal :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono hlt0.ne hz0)
  have hs1 : Real.sqrt (μ₁.rnDeriv γ z).toReal ≤ Real.sqrt (μ₁'.rnDeriv γ z).toReal :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono hlt1.ne hz1)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs0 (hΦ_nn z)) hs1
    (Real.sqrt_nonneg _) (mul_nonneg (hΦ_nn z) (Real.sqrt_nonneg _))

/-- Measure-monotonicity of `MeasureTheory.prodHellingerPairing` for bounded nonnegative
measurable weights under `μ₀ ≤ μ₀'`, `μ₁ ≤ μ₁'`, `ν₀ ≤ ν₀'`, and `ν₁ ≤ ν₁'`. -/
theorem prodHellingerPairing_mono_measures
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    {M : ℝ} (hΦ_bdd : ∀ p, |Φ p| ≤ M)
    {μ₀ μ₀' μ₁ μ₁' : Measure A} {ν₀ ν₀' ν₁ ν₁' : Measure B}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₀'] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₁']
    [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₀'] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₁']
    (hμ₀ : μ₀ ≤ μ₀') (hμ₁ : μ₁ ≤ μ₁') (hν₀ : ν₀ ≤ ν₀') (hν₁ : ν₁ ≤ ν₁') :
    prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ ≤ prodHellingerPairing Φ μ₀' μ₁' ν₀' ν₁' := by
  rw [prodHellingerPairing_eq_hellingerPairing_prod hΦ_meas hΦ_nn,
    prodHellingerPairing_eq_hellingerPairing_prod hΦ_meas hΦ_nn]
  exact hellingerPairing_mono_measures hΦ_meas hΦ_nn hΦ_bdd
    (prod_le_prod hμ₀ hν₀) (prod_le_prod hμ₁ hν₁)

/-- Restricting the left measures `μ₀` and `ν₀` to the sets where `dμ₁/d(μ₀+μ₁) > 0` and
`dν₁/d(ν₀+ν₁) > 0` leaves `MeasureTheory.prodHellingerPairing` unchanged. -/
theorem prodHellingerPairing_restrict_rnDeriv_pos_left
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing Φ
      (μ₀.restrict {a | 0 < μ₁.rnDeriv (μ₀ + μ₁) a}) μ₁
      (ν₀.restrict {b | 0 < ν₁.rnDeriv (ν₀ + ν₁) b}) ν₁ =
      prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ := by
  set α := μ₀ + μ₁; set β := ν₀ + ν₁
  set SA : Set A := {a | 0 < μ₁.rnDeriv α a}
  set SB : Set B := {b | 0 < ν₁.rnDeriv β b}
  have hSA : MeasurableSet SA := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  have hSB : MeasurableSet SB := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  set μ₀_ac := μ₀.restrict SA; set μ₀_sing := μ₀.restrict SAᶜ
  set ν₀_ac := ν₀.restrict SB; set ν₀_sing := ν₀.restrict SBᶜ
  have hμ₀_ac : μ₀_ac ≪ α :=
    (Measure.restrict_le_self.trans (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hμ₁_ac : μ₁ ≪ α := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hν₀_ac : ν₀_ac ≪ β :=
    (Measure.restrict_le_self.trans (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hν₁_ac : ν₁ ≪ β := (Measure.le_add_left le_rfl).absolutelyContinuous
  rw [prodHellingerPairing_eq_of_ac hΦ_meas hΦ_nn hμ₀_ac hμ₁_ac hν₀_ac hν₁_ac,
    prodHellingerPairing_def]
  have hsingA : ∀ᵐ a ∂α, a ∈ SA → μ₀_sing.rnDeriv α a = 0 := by
    have h0 : μ₀_sing SA = 0 := by rw [Measure.restrict_apply hSA, inter_compl_self, measure_empty]
    have hac : μ₀_sing ≪ α :=
      (Measure.restrict_le_self.trans (Measure.le_add_right le_rfl)).absolutelyContinuous
    have hwd : ∫⁻ a in SA, μ₀_sing.rnDeriv α a ∂α = 0 := by
      rw [← withDensity_apply _ hSA, Measure.withDensity_rnDeriv_eq _ _ hac, h0]
    exact (setLIntegral_eq_zero_iff' hSA (Measure.measurable_rnDeriv _ _).aemeasurable).1 hwd
  have hsingB : ∀ᵐ b ∂β, b ∈ SB → ν₀_sing.rnDeriv β b = 0 := by
    have h0 : ν₀_sing SB = 0 := by rw [Measure.restrict_apply hSB, inter_compl_self, measure_empty]
    have hac : ν₀_sing ≪ β :=
      (Measure.restrict_le_self.trans (Measure.le_add_right le_rfl)).absolutelyContinuous
    have hwd : ∫⁻ b in SB, ν₀_sing.rnDeriv β b ∂β = 0 := by
      rw [← withDensity_apply _ hSB, Measure.withDensity_rnDeriv_eq _ _ hac, h0]
    exact (setLIntegral_eq_zero_iff' hSB (Measure.measurable_rnDeriv _ _).aemeasurable).1 hwd
  have haddA : ∀ᵐ a ∂α, μ₀.rnDeriv α a = μ₀_ac.rnDeriv α a + μ₀_sing.rnDeriv α a := by
    have h1 : (μ₀_ac + μ₀_sing).rnDeriv α = μ₀.rnDeriv α :=
      congrArg (·.rnDeriv α) (Measure.restrict_add_restrict_compl hSA)
    filter_upwards [Measure.rnDeriv_add μ₀_ac μ₀_sing α] with a ha
    exact h1 ▸ ha
  have haddB : ∀ᵐ b ∂β, ν₀.rnDeriv β b = ν₀_ac.rnDeriv β b + ν₀_sing.rnDeriv β b := by
    have h1 : (ν₀_ac + ν₀_sing).rnDeriv β = ν₀.rnDeriv β :=
      congrArg (·.rnDeriv β) (Measure.restrict_add_restrict_compl hSB)
    filter_upwards [Measure.rnDeriv_add ν₀_ac ν₀_sing β] with b hb
    exact h1 ▸ hb
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsingA,
    Measure.quasiMeasurePreserving_fst.ae haddA,
    Measure.quasiMeasurePreserving_snd.ae hsingB,
    Measure.quasiMeasurePreserving_snd.ae haddB] with p hsA haA hsB hbB
  rcases eq_or_ne (μ₁.rnDeriv α p.1) 0 with h1A | h1A
  · have h1A' : μ₁.rnDeriv (μ₀ + μ₁) p.1 = 0 := h1A
    simp [h1A, h1A']
  rcases eq_or_ne (ν₁.rnDeriv β p.2) 0 with h1B | h1B
  · have h1B' : ν₁.rnDeriv (ν₀ + ν₁) p.2 = 0 := h1B
    simp [h1B, h1B']
  have hpA : μ₀.rnDeriv α p.1 = μ₀_ac.rnDeriv α p.1 := by
    rw [haA, hsA (pos_iff_ne_zero.2 h1A), add_zero]
  have hpB : ν₀.rnDeriv β p.2 = ν₀_ac.rnDeriv β p.2 := by
    rw [hbB, hsB (pos_iff_ne_zero.2 h1B), add_zero]
  rw [hpA, hpB]

/-- Restricting the right measures `μ₁` and `ν₁` to the sets where `dμ₀/d(μ₁+μ₀) > 0` and
`dν₀/d(ν₁+ν₀) > 0` leaves `MeasureTheory.prodHellingerPairing` unchanged. -/
theorem prodHellingerPairing_restrict_rnDeriv_pos_right
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing Φ
      μ₀ (μ₁.restrict {a | 0 < μ₀.rnDeriv (μ₁ + μ₀) a})
      ν₀ (ν₁.restrict {b | 0 < ν₀.rnDeriv (ν₁ + ν₀) b}) =
      prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ := by
  rw [prodHellingerPairing_comm Φ μ₀ _, prodHellingerPairing_comm Φ μ₀ μ₁]
  exact prodHellingerPairing_restrict_rnDeriv_pos_left hΦ_meas hΦ_nn μ₁ μ₀ ν₁ ν₀

end MonoAndRestrict

/-! ### 2. Composed Semi-Couplings and Three-Space Gluing -/

section SemiCouplingComposition

/-- Radon–Nikodym density of the absolutely continuous part of `γ₀` with respect to `γ₁` on
`{z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}`. -/
def gluedDensityLeft {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (γ₀ γ₁ : Measure (X₁ × X₂)) : X₁ × X₂ → ℝ≥0∞ :=
  (γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}).rnDeriv γ₁

/-- Definitional unfolding of `MeasureTheory.gluedDensityLeft`. -/
theorem gluedDensityLeft_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (γ₀ γ₁ : Measure (X₁ × X₂)) :
    gluedDensityLeft γ₀ γ₁ = (γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}).rnDeriv γ₁ := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.gluedDensityLeft`. -/
theorem gluedDensityLeft_apply {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (γ₀ γ₁ : Measure (X₁ × X₂)) (z : X₁ × X₂) :
    gluedDensityLeft γ₀ γ₁ z = (γ₀.restrict {w | 0 < γ₁.rnDeriv (γ₀ + γ₁) w}).rnDeriv γ₁ z := by
  rfl

/-- Measurability of `MeasureTheory.gluedDensityLeft`. -/
theorem measurable_gluedDensityLeft {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (γ₀ γ₁ : Measure (X₁ × X₂)) : Measurable (gluedDensityLeft γ₀ γ₁) :=
  Measure.measurable_rnDeriv _ _

/-- Radon–Nikodym density of the absolutely continuous part of `σ₁` with respect to `σ₀` on
`{z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}`. -/
def gluedDensityRight {X₂ X₃ : Type*} [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) : X₂ × X₃ → ℝ≥0∞ :=
  (σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}).rnDeriv σ₀

/-- Definitional unfolding of `MeasureTheory.gluedDensityRight`. -/
theorem gluedDensityRight_def {X₂ X₃ : Type*} [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) :
    gluedDensityRight σ₀ σ₁ = (σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}).rnDeriv σ₀ := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.gluedDensityRight`. -/
theorem gluedDensityRight_apply {X₂ X₃ : Type*} [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) (z : X₂ × X₃) :
    gluedDensityRight σ₀ σ₁ z = (σ₁.restrict {w | 0 < σ₀.rnDeriv (σ₁ + σ₀) w}).rnDeriv σ₀ z := by
  rfl

/-- Measurability of `MeasureTheory.gluedDensityRight`. -/
theorem measurable_gluedDensityRight {X₂ X₃ : Type*} [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) : Measurable (gluedDensityRight σ₀ σ₁) :=
  Measure.measurable_rnDeriv _ _

/-- First component of the composed semi-coupling on `X₁ × X₃` obtained by lifting
`gluedDensityLeft γ₀ γ₁` along a three-space gluing `τ` on `X₁ × X₂ × X₃` and padding the
`γ₁`-singular residual mass at fiber point `x₃₀`. -/
def gluedSemiCouplingLeft {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (γ₀ γ₁ : Measure (X₁ × X₂)) (τ : Measure (X₁ × X₂ × X₃)) (x₃₀ : X₃) :
    Measure (X₁ × X₃) :=
  ((τ.withDensity fun t ↦ gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).map fun t ↦ (t.1, t.2.2)) +
    ((γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}ᶜ).map fun p ↦ (p.1, x₃₀))

/-- Definitional unfolding of `MeasureTheory.gluedSemiCouplingLeft`. -/
theorem gluedSemiCouplingLeft_def {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (γ₀ γ₁ : Measure (X₁ × X₂)) (τ : Measure (X₁ × X₂ × X₃)) (x₃₀ : X₃) :
    gluedSemiCouplingLeft γ₀ γ₁ τ x₃₀ =
      ((τ.withDensity fun t ↦ gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).map fun t ↦ (t.1, t.2.2)) +
        ((γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}ᶜ).map fun p ↦ (p.1, x₃₀)) := by
  rfl

/-- Second component of the composed semi-coupling on `X₁ × X₃` obtained by lifting
`gluedDensityRight σ₀ σ₁` along a three-space gluing `τ` on `X₁ × X₂ × X₃` and padding the
`σ₀`-singular residual mass at fiber point `x₁₀`. -/
def gluedSemiCouplingRight {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) (τ : Measure (X₁ × X₂ × X₃)) (x₁₀ : X₁) :
    Measure (X₁ × X₃) :=
  ((τ.withDensity fun t ↦ gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)).map fun t ↦ (t.1, t.2.2)) +
    ((σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}ᶜ).map fun p ↦ (x₁₀, p.2))

/-- Definitional unfolding of `MeasureTheory.gluedSemiCouplingRight`. -/
theorem gluedSemiCouplingRight_def {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) (τ : Measure (X₁ × X₂ × X₃)) (x₁₀ : X₁) :
    gluedSemiCouplingRight σ₀ σ₁ τ x₁₀ =
      ((τ.withDensity fun t ↦ gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)).map fun t ↦ (t.1, t.2.2)) +
        ((σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}ᶜ).map fun p ↦ (x₁₀, p.2)) := by
  rfl

/-- The `(X₁ × X₃)`-pushforward of `τ.withDensity (gluedDensityLeft γ₀ γ₁ ∘ π₁₂)` is dominated
by `MeasureTheory.gluedSemiCouplingLeft`. -/
theorem map_withDensity_gluedDensityLeft_le {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (γ₀ γ₁ : Measure (X₁ × X₂)) (τ : Measure (X₁ × X₂ × X₃)) (x₃₀ : X₃) :
    (τ.withDensity fun t ↦ gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).map (fun t ↦ (t.1, t.2.2)) ≤
      gluedSemiCouplingLeft γ₀ γ₁ τ x₃₀ :=
  Measure.le_add_right le_rfl

/-- The `(X₁ × X₃)`-pushforward of `τ.withDensity (gluedDensityRight σ₀ σ₁ ∘ π₂₃)` is dominated
by `MeasureTheory.gluedSemiCouplingRight`. -/
theorem map_withDensity_gluedDensityRight_le {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) (τ : Measure (X₁ × X₂ × X₃)) (x₁₀ : X₁) :
    (τ.withDensity fun t ↦ gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)).map (fun t ↦ (t.1, t.2.2)) ≤
      gluedSemiCouplingRight σ₀ σ₁ τ x₁₀ :=
  Measure.le_add_right le_rfl

private lemma map_withDensity_gluedDensityLeft_eq {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (γ₀ γ₁ : Measure (X₁ × X₂)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) :
    (τ.withDensity fun t ↦ gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).map (fun t ↦ (t.1, t.2.1)) =
      γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z} := by
  set π₁₂ : X₁ × X₂ × X₃ → X₁ × X₂ := fun t ↦ (t.1, t.2.1)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hh₀ : Measurable (gluedDensityLeft γ₀ γ₁) := measurable_gluedDensityLeft γ₀ γ₁
  ext s hs
  rw [Measure.map_apply hπ₁₂ hs, withDensity_apply _ (hs.preimage hπ₁₂)]
  change ∫⁻ t in π₁₂ ⁻¹' s, gluedDensityLeft γ₀ γ₁ (π₁₂ t) ∂τ = _
  rw [← setLIntegral_map hs hh₀ hπ₁₂, hτ₁₂, gluedDensityLeft_def, ← withDensity_apply _ hs,
    Measure.withDensity_rnDeriv_eq _ _ (restrict_rnDeriv_pos_ac γ₀ γ₁)]

private lemma map_withDensity_gluedDensityRight_eq {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) [IsFiniteMeasure σ₀] [IsFiniteMeasure σ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₂₃ : τ.map Prod.snd = σ₀) :
    (τ.withDensity fun t ↦ gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)).map Prod.snd =
      σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z} := by
  have hh₁ : Measurable (gluedDensityRight σ₀ σ₁) := measurable_gluedDensityRight σ₀ σ₁
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (hs.preimage measurable_snd)]
  change ∫⁻ t in Prod.snd ⁻¹' s, gluedDensityRight σ₀ σ₁ (Prod.snd t) ∂τ = _
  rw [← setLIntegral_map hs hh₁ measurable_snd, hτ₂₃, gluedDensityRight_def,
    ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq _ _ (restrict_rnDeriv_pos_ac σ₁ σ₀)]

/-- Finiteness of `MeasureTheory.gluedSemiCouplingLeft` whenever `γ₀, γ₁` are finite and `τ` has
`(X₁ × X₂)`-marginal `γ₁`. -/
theorem isFiniteMeasure_gluedSemiCouplingLeft {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (γ₀ γ₁ : Measure (X₁ × X₂)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) (x₃₀ : X₃) :
    IsFiniteMeasure (gluedSemiCouplingLeft γ₀ γ₁ τ x₃₀) := by
  have hπ₁₂ : Measurable (fun t : X₁ × X₂ × X₃ ↦ (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hfin₀ : IsFiniteMeasure (τ.withDensity fun t ↦ gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)) := ⟨by
    rw [show (τ.withDensity fun t ↦ gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)) univ =
        (γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}) univ by
      rw [← map_withDensity_gluedDensityLeft_eq γ₀ γ₁ hτ₁₂, Measure.map_apply hπ₁₂ .univ,
        preimage_univ]]
    exact measure_lt_top _ _⟩
  rw [gluedSemiCouplingLeft_def]
  infer_instance

/-- Finiteness of `MeasureTheory.gluedSemiCouplingRight` whenever `σ₀, σ₁` are finite and `τ` has
`(X₂ × X₃)`-marginal `σ₀`. -/
theorem isFiniteMeasure_gluedSemiCouplingRight {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) [IsFiniteMeasure σ₀] [IsFiniteMeasure σ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₂₃ : τ.map Prod.snd = σ₀) (x₁₀ : X₁) :
    IsFiniteMeasure (gluedSemiCouplingRight σ₀ σ₁ τ x₁₀) := by
  have hfin₂ : IsFiniteMeasure (τ.withDensity fun t ↦ gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)) :=
    ⟨by
      rw [show (τ.withDensity fun t ↦ gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)) univ =
          (σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}) univ by
        rw [← map_withDensity_gluedDensityRight_eq σ₀ σ₁ hτ₂₃,
          Measure.map_apply measurable_snd .univ, preimage_univ]]
      exact measure_lt_top _ _⟩
  rw [gluedSemiCouplingRight_def]
  infer_instance

/-- **Semi-coupling gluing**: composing `(γ₀, γ₁)` from `μ₁` to `μ₂` with `(σ₀, σ₁)` from `μ₂` to
`μ₃` along a three-space gluing `τ` on `X₁ × X₂ × X₃` yields a heterogeneous semi-coupling from
`μ₁` to `μ₃`. -/
theorem isHeteroSemiCoupling_glued {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {μ₃ : Measure X₃}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃]
    {γ₀ γ₁ : Measure (X₁ × X₂)} {σ₀ σ₁ : Measure (X₂ × X₃)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ μ₁ μ₂) (hσ : IsHeteroSemiCoupling σ₀ σ₁ μ₂ μ₃)
    {τ : Measure (X₁ × X₂ × X₃)}
    (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) (hτ₂₃ : τ.map Prod.snd = σ₀)
    (x₁₀ : X₁) (x₃₀ : X₃) :
    IsHeteroSemiCoupling
      (gluedSemiCouplingLeft γ₀ γ₁ τ x₃₀) (gluedSemiCouplingRight σ₀ σ₁ τ x₁₀) μ₁ μ₃ := by
  have : IsFiniteMeasure γ₀ := hγ.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hγ.isFiniteMeasure_snd
  have : IsFiniteMeasure σ₀ := hσ.isFiniteMeasure_fst
  have : IsFiniteMeasure σ₁ := hσ.isFiniteMeasure_snd
  set π₁₂ : X₁ × X₂ × X₃ → X₁ × X₂ := fun t ↦ (t.1, t.2.1)
  set π₁₃ : X₁ × X₂ × X₃ → X₁ × X₃ := fun t ↦ (t.1, t.2.2)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₁₃ : Measurable π₁₃ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hA : MeasurableSet {z : X₁ × X₂ | 0 < γ₁.rnDeriv (γ₀ + γ₁) z} :=
    Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  have hB : MeasurableSet {z : X₂ × X₃ | 0 < σ₀.rnDeriv (σ₁ + σ₀) z} :=
    Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  have hpadR : Measurable (fun p : X₁ × X₂ ↦ (p.1, x₃₀)) :=
    measurable_fst.prodMk measurable_const
  have hpadL : Measurable (fun p : X₂ × X₃ ↦ (x₁₀, p.2)) :=
    measurable_const.prodMk measurable_snd
  refine ⟨?_, ?_⟩
  · rw [gluedSemiCouplingLeft_def, Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst hπ₁₃, Measure.map_map measurable_fst hpadR,
      show Prod.fst ∘ π₁₃ = Prod.fst ∘ π₁₂ from rfl, ← Measure.map_map measurable_fst hπ₁₂,
      map_withDensity_gluedDensityLeft_eq γ₀ γ₁ hτ₁₂,
      show (Prod.fst ∘ fun p : X₁ × X₂ ↦ (p.1, x₃₀)) = Prod.fst from rfl,
      ← Measure.map_add _ _ measurable_fst, Measure.restrict_add_restrict_compl hA, hγ.fst_eq]
  · rw [gluedSemiCouplingRight_def, Measure.map_add _ _ measurable_snd,
      Measure.map_map measurable_snd hπ₁₃, Measure.map_map measurable_snd hpadL,
      show Prod.snd ∘ π₁₃ = Prod.snd ∘ (Prod.snd : X₁ × X₂ × X₃ → X₂ × X₃) from rfl,
      ← Measure.map_map measurable_snd measurable_snd,
      map_withDensity_gluedDensityRight_eq σ₀ σ₁ hτ₂₃,
      show (Prod.snd ∘ fun p : X₂ × X₃ ↦ (x₁₀, p.2)) = Prod.snd from rfl,
      ← Measure.map_add _ _ measurable_snd, Measure.restrict_add_restrict_compl hB, hσ.snd_eq]

/-- **Existence of three-space semi-coupling gluing** when the right space `X₃` is standard
Borel. -/
theorem exists_semiCoupling_glue {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃] [StandardBorelSpace X₃]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {μ₃ : Measure X₃} [IsFiniteMeasure μ₂]
    {γ₀ γ₁ : Measure (X₁ × X₂)} {σ₀ σ₁ : Measure (X₂ × X₃)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ μ₁ μ₂) (hσ : IsHeteroSemiCoupling σ₀ σ₁ μ₂ μ₃) :
    ∃ τ : Measure (X₁ × X₂ × X₃),
      IsFiniteMeasure τ ∧
      τ.map (fun t ↦ (t.1, t.2.1)) = γ₁ ∧
      τ.map Prod.snd = σ₀ := by
  have : IsFiniteMeasure γ₁ := hγ.isFiniteMeasure_snd
  have : IsFiniteMeasure σ₀ := hσ.isFiniteMeasure_fst
  have hm : γ₁.snd = σ₀.fst := by
    rw [Measure.snd, Measure.fst, hγ.snd_eq, hσ.fst_eq]
  obtain ⟨τ, hτ₁₂, hτ₂₃⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right γ₁ σ₀ hm
  have hτ₁₂' : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁ := hτ₁₂
  have hτ₂₃' : τ.map Prod.snd = σ₀ := by rwa [← Measure.snd]
  have hfin : IsFiniteMeasure τ := ⟨by
    rw [show τ univ = σ₀ univ by
      rw [← hτ₂₃', Measure.map_apply measurable_snd .univ, preimage_univ]]
    exact measure_lt_top _ _⟩
  exact ⟨τ, hfin, hτ₁₂', hτ₂₃'⟩

/-- **Existence of three-space semi-coupling gluing** when the left space `X₁` is standard
Borel. -/
theorem exists_semiCoupling_glue_left {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃] [StandardBorelSpace X₁]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {μ₃ : Measure X₃} [IsFiniteMeasure μ₂]
    {γ₀ γ₁ : Measure (X₁ × X₂)} {σ₀ σ₁ : Measure (X₂ × X₃)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ μ₁ μ₂) (hσ : IsHeteroSemiCoupling σ₀ σ₁ μ₂ μ₃) :
    ∃ τ : Measure (X₁ × X₂ × X₃),
      IsFiniteMeasure τ ∧
      τ.map (fun t ↦ (t.1, t.2.1)) = γ₁ ∧
      τ.map Prod.snd = σ₀ := by
  have : IsFiniteMeasure γ₁ := hγ.isFiniteMeasure_snd
  have : IsFiniteMeasure σ₀ := hσ.isFiniteMeasure_fst
  have hm : γ₁.snd = σ₀.fst := by
    rw [Measure.snd, Measure.fst, hγ.snd_eq, hσ.fst_eq]
  obtain ⟨τ, hτ₁₂, hτ₂₃⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_left γ₁ σ₀ hm
  have hτ₁₂' : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁ := hτ₁₂
  have hτ₂₃' : τ.map Prod.snd = σ₀ := by rwa [← Measure.snd]
  have hfin : IsFiniteMeasure τ := ⟨by
    rw [show τ univ = σ₀ univ by
      rw [← hτ₂₃', Measure.map_apply measurable_snd .univ, preimage_univ]]
    exact measure_lt_top _ _⟩
  exact ⟨τ, hfin, hτ₁₂', hτ₂₃'⟩

/-- Integrability of the lifted real left density `(gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).toReal`
against `τ`. -/
theorem integrable_toReal_gluedDensityLeft {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (γ₀ γ₁ : Measure (X₁ × X₂)) [IsFiniteMeasure γ₀]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) :
    Integrable (fun t : X₁ × X₂ × X₃ ↦ (gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).toReal) τ := by
  have hπ₁₂ : Measurable (fun t : X₁ × X₂ × X₃ ↦ (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact (show Integrable (fun z ↦ (gluedDensityLeft γ₀ γ₁ z).toReal)
      (τ.map fun t ↦ (t.1, t.2.1)) by
    rw [hτ₁₂, gluedDensityLeft_def]; exact Measure.integrable_toReal_rnDeriv).comp_measurable hπ₁₂

/-- Integrability of the lifted real right density `(gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)).toReal`
against `τ`. -/
theorem integrable_toReal_gluedDensityRight {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) [IsFiniteMeasure σ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₂₃ : τ.map Prod.snd = σ₀) :
    Integrable (fun t : X₁ × X₂ × X₃ ↦ (gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)).toReal) τ :=
  (show Integrable (fun z ↦ (gluedDensityRight σ₀ σ₁ z).toReal) (τ.map Prod.snd) by
    rw [hτ₂₃, gluedDensityRight_def]; exact Measure.integrable_toReal_rnDeriv).comp_measurable
      measurable_snd

/-- Exact Lebesgue mass split of `γ₀` into its `γ₁`-singular part and the `τ`-integral of
`gluedDensityLeft γ₀ γ₁`. -/
theorem real_univ_eq_restrict_compl_add_integral_gluedDensityLeft {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (γ₀ γ₁ : Measure (X₁ × X₂)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) :
    γ₀.real univ =
      (γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}ᶜ).real univ +
        ∫ t, (gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).toReal ∂τ := by
  set A : Set (X₁ × X₂) := {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}
  have hA : MeasurableSet A := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  have hπ₁₂ : Measurable (fun t : X₁ × X₂ × X₃ ↦ (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hint : ∫ t, (gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).toReal ∂τ = (γ₀.restrict A).real univ := by
    have h := integral_map (μ := τ) hπ₁₂.aemeasurable
      (measurable_gluedDensityLeft γ₀ γ₁).ennreal_toReal.aestronglyMeasurable
    rw [hτ₁₂] at h
    rw [← h, gluedDensityLeft_def]
    exact Measure.integral_toReal_rnDeriv (restrict_rnDeriv_pos_ac γ₀ γ₁)
  rw [hint, add_comm]
  have h := congrArg (fun m : Measure (X₁ × X₂) ↦ m.real univ)
    (Measure.restrict_add_restrict_compl (μ := γ₀) hA)
  simpa [Measure.real, add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    using h.symm

/-- Exact Lebesgue mass split of `σ₁` into its `σ₀`-singular part and the `τ`-integral of
`gluedDensityRight σ₀ σ₁`. -/
theorem real_univ_eq_restrict_compl_add_integral_gluedDensityRight {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) [IsFiniteMeasure σ₀] [IsFiniteMeasure σ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₂₃ : τ.map Prod.snd = σ₀) :
    σ₁.real univ =
      (σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}ᶜ).real univ +
        ∫ t, (gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)).toReal ∂τ := by
  set B : Set (X₂ × X₃) := {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}
  have hB : MeasurableSet B := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  have hint : ∫ t, (gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)).toReal ∂τ =
      (σ₁.restrict B).real univ := by
    have h := integral_map (μ := τ) measurable_snd.aemeasurable
      (measurable_gluedDensityRight σ₀ σ₁).ennreal_toReal.aestronglyMeasurable
    rw [hτ₂₃] at h
    rw [← h, gluedDensityRight_def]
    exact Measure.integral_toReal_rnDeriv (restrict_rnDeriv_pos_ac σ₁ σ₀)
  rw [hint, add_comm]
  have h := congrArg (fun m : Measure (X₂ × X₃) ↦ m.real univ)
    (Measure.restrict_add_restrict_compl (μ := σ₁) hB)
  simpa [Measure.real, add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    using h.symm

/-- Total real mass preservation `(gluedSemiCouplingLeft γ₀ γ₁ τ x₃₀).real univ = γ₀.real univ`. -/
theorem real_univ_gluedSemiCouplingLeft {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (γ₀ γ₁ : Measure (X₁ × X₂)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) (x₃₀ : X₃) :
    (gluedSemiCouplingLeft γ₀ γ₁ τ x₃₀).real univ = γ₀.real univ := by
  set A : Set (X₁ × X₂) := {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}
  have hA : MeasurableSet A := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  have hπ₁₂ : Measurable (fun t : X₁ × X₂ × X₃ ↦ (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₁₃ : Measurable (fun t : X₁ × X₂ × X₃ ↦ (t.1, t.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hpadR : Measurable (fun p : X₁ × X₂ ↦ (p.1, x₃₀)) :=
    measurable_fst.prodMk measurable_const
  have h0_univ : (τ.withDensity fun t ↦ gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)) univ =
      (γ₀.restrict A) univ := by
    rw [← map_withDensity_gluedDensityLeft_eq γ₀ γ₁ hτ₁₂, Measure.map_apply hπ₁₂ .univ,
      preimage_univ]
  have hsum := congrArg (· univ) (Measure.restrict_add_restrict_compl (μ := γ₀) hA)
  rw [gluedSemiCouplingLeft_def, Measure.real, add_apply,
    Measure.map_apply hπ₁₃ .univ, preimage_univ, h0_univ,
    Measure.map_apply hpadR .univ, preimage_univ, ← add_apply, hsum, ← Measure.real]

/-- Total real mass preservation `(gluedSemiCouplingRight σ₀ σ₁ τ x₁₀).real univ = σ₁.real univ`. -/
theorem real_univ_gluedSemiCouplingRight {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    (σ₀ σ₁ : Measure (X₂ × X₃)) [IsFiniteMeasure σ₀] [IsFiniteMeasure σ₁]
    {τ : Measure (X₁ × X₂ × X₃)} (hτ₂₃ : τ.map Prod.snd = σ₀) (x₁₀ : X₁) :
    (gluedSemiCouplingRight σ₀ σ₁ τ x₁₀).real univ = σ₁.real univ := by
  set B : Set (X₂ × X₃) := {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}
  have hB : MeasurableSet B := Measure.measurable_rnDeriv _ _ measurableSet_Ioi
  have hπ₁₃ : Measurable (fun t : X₁ × X₂ × X₃ ↦ (t.1, t.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hpadL : Measurable (fun p : X₂ × X₃ ↦ (x₁₀, p.2)) :=
    measurable_const.prodMk measurable_snd
  have h2_univ : (τ.withDensity fun t ↦ gluedDensityRight σ₀ σ₁ (t.2.1, t.2.2)) univ =
      (σ₁.restrict B) univ := by
    rw [← map_withDensity_gluedDensityRight_eq σ₀ σ₁ hτ₂₃,
      Measure.map_apply measurable_snd .univ, preimage_univ]
  have hsum := congrArg (· univ) (Measure.restrict_add_restrict_compl (μ := σ₁) hB)
  rw [gluedSemiCouplingRight_def, Measure.real, add_apply,
    Measure.map_apply hπ₁₃ .univ, preimage_univ, h2_univ,
    Measure.map_apply hpadL .univ, preimage_univ, ← add_apply, hsum, ← Measure.real]

end SemiCouplingComposition

/-! ### 3. Product Hellinger Lift Identities and Pushforward Bound -/

section ProductHellingerGluing

/-- Lifts `prodHellingerPairing Φ γ₀ γ₁ γ₀' γ₁'` to an integral over `τ.prod τ'` in terms of
`MeasureTheory.gluedDensityLeft`. -/
theorem prodHellingerPairing_eq_integral_gluedDensityLeft
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Y₃]
    {Φ : (X₁ × X₂) × (Y₁ × Y₂) → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ q, 0 ≤ Φ q)
    (γ₀ γ₁ : Measure (X₁ × X₂)) (γ₀' γ₁' : Measure (Y₁ × Y₂))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁']
    {τ : Measure (X₁ × X₂ × X₃)} {τ' : Measure (Y₁ × Y₂ × Y₃)} [IsFiniteMeasure τ']
    (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁)
    (hτ₁₂' : τ'.map (fun s ↦ (s.1, s.2.1)) = γ₁') :
    prodHellingerPairing Φ γ₀ γ₁ γ₀' γ₁' =
      ∫ p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃),
        Φ ((p.1.1, p.1.2.1), (p.2.1, p.2.2.1)) *
          (Real.sqrt (gluedDensityLeft γ₀ γ₁ (p.1.1, p.1.2.1)).toReal *
            Real.sqrt (gluedDensityLeft γ₀' γ₁' (p.2.1, p.2.2.1)).toReal) ∂(τ.prod τ') := by
  set π₁₂ : X₁ × X₂ × X₃ → X₁ × X₂ := fun t ↦ (t.1, t.2.1)
  set π₁₂' : Y₁ × Y₂ × Y₃ → Y₁ × Y₂ := fun s ↦ (s.1, s.2.1)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₁₂' : Measurable π₁₂' := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [← prodHellingerPairing_restrict_rnDeriv_pos_left hΦ_meas hΦ_nn γ₀ γ₁ γ₀' γ₁',
    prodHellingerPairing_eq_of_ac hΦ_meas hΦ_nn
      (restrict_rnDeriv_pos_ac γ₀ γ₁) .rfl (restrict_rnDeriv_pos_ac γ₀' γ₁') .rfl]
  have hm_int : Measurable fun q : (X₁ × X₂) × (Y₁ × Y₂) ↦
      Φ q * (Real.sqrt (gluedDensityLeft γ₀ γ₁ q.1).toReal *
          Real.sqrt (gluedDensityLeft γ₀' γ₁' q.2).toReal) *
        (Real.sqrt (γ₁.rnDeriv γ₁ q.1).toReal * Real.sqrt (γ₁'.rnDeriv γ₁' q.2).toReal) :=
    (hΦ_meas.mul
      (((measurable_gluedDensityLeft γ₀ γ₁).comp measurable_fst).ennreal_toReal.sqrt.mul
        ((measurable_gluedDensityLeft γ₀' γ₁').comp measurable_snd).ennreal_toReal.sqrt)).mul
      (((Measure.measurable_rnDeriv γ₁ γ₁).comp measurable_fst).ennreal_toReal.sqrt.mul
        ((Measure.measurable_rnDeriv γ₁' γ₁').comp measurable_snd).ennreal_toReal.sqrt)
  have hmap_prod : (τ.prod τ').map (Prod.map π₁₂ π₁₂') = γ₁.prod γ₁' := by
    rw [← Measure.map_prod_map (μa := τ) (μc := τ') hπ₁₂ hπ₁₂', hτ₁₂, hτ₁₂']
  change ∫ q, Φ q *
      (Real.sqrt (gluedDensityLeft γ₀ γ₁ q.1).toReal *
        Real.sqrt (gluedDensityLeft γ₀' γ₁' q.2).toReal) *
      (Real.sqrt (γ₁.rnDeriv γ₁ q.1).toReal *
        Real.sqrt (γ₁'.rnDeriv γ₁' q.2).toReal) ∂(γ₁.prod γ₁') = _
  rw [← hmap_prod, integral_map (hπ₁₂.prodMap hπ₁₂').aemeasurable hm_int.aestronglyMeasurable]
  have hself1 : ∀ᵐ t ∂τ, γ₁.rnDeriv γ₁ (π₁₂ t) = 1 :=
    ae_of_ae_map (p := fun z ↦ γ₁.rnDeriv γ₁ z = 1) hπ₁₂.aemeasurable
      (hτ₁₂ ▸ Measure.rnDeriv_self γ₁)
  have hself2 : ∀ᵐ s ∂τ', γ₁'.rnDeriv γ₁' (π₁₂' s) = 1 :=
    ae_of_ae_map (p := fun z ↦ γ₁'.rnDeriv γ₁' z = 1) hπ₁₂'.aemeasurable
      (hτ₁₂' ▸ Measure.rnDeriv_self γ₁')
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hself1,
    Measure.quasiMeasurePreserving_snd.ae hself2] with ⟨t, s⟩ ht hs
  simp only [Prod.map_apply, ht, hs, ENNReal.toReal_one, Real.sqrt_one, mul_one]
  rfl

/-- Lifts `prodHellingerPairing Φ σ₀ σ₁ σ₀' σ₁'` to an integral over `τ.prod τ'` in terms of
`MeasureTheory.gluedDensityRight`. -/
theorem prodHellingerPairing_eq_integral_gluedDensityRight
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Y₃]
    {Φ : (X₂ × X₃) × (Y₂ × Y₃) → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ q, 0 ≤ Φ q)
    (σ₀ σ₁ : Measure (X₂ × X₃)) (σ₀' σ₁' : Measure (Y₂ × Y₃))
    [IsFiniteMeasure σ₀] [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₀'] [IsFiniteMeasure σ₁']
    {τ : Measure (X₁ × X₂ × X₃)} {τ' : Measure (Y₁ × Y₂ × Y₃)} [IsFiniteMeasure τ']
    (hτ₂₃ : τ.map Prod.snd = σ₀) (hτ₂₃' : τ'.map Prod.snd = σ₀') :
    prodHellingerPairing Φ σ₀ σ₁ σ₀' σ₁' =
      ∫ p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃),
        Φ ((p.1.2.1, p.1.2.2), (p.2.2.1, p.2.2.2)) *
          (Real.sqrt (gluedDensityRight σ₀ σ₁ (p.1.2.1, p.1.2.2)).toReal *
            Real.sqrt (gluedDensityRight σ₀' σ₁' (p.2.2.1, p.2.2.2)).toReal) ∂(τ.prod τ') := by
  rw [← prodHellingerPairing_restrict_rnDeriv_pos_right hΦ_meas hΦ_nn σ₀ σ₁ σ₀' σ₁',
    prodHellingerPairing_eq_of_ac hΦ_meas hΦ_nn
      .rfl (restrict_rnDeriv_pos_ac σ₁ σ₀) .rfl (restrict_rnDeriv_pos_ac σ₁' σ₀')]
  have hm_int : Measurable fun q : (X₂ × X₃) × (Y₂ × Y₃) ↦
      Φ q * (Real.sqrt (σ₀.rnDeriv σ₀ q.1).toReal * Real.sqrt (σ₀'.rnDeriv σ₀' q.2).toReal) *
        (Real.sqrt (gluedDensityRight σ₀ σ₁ q.1).toReal *
          Real.sqrt (gluedDensityRight σ₀' σ₁' q.2).toReal) :=
    (hΦ_meas.mul
      (((Measure.measurable_rnDeriv σ₀ σ₀).comp measurable_fst).ennreal_toReal.sqrt.mul
        ((Measure.measurable_rnDeriv σ₀' σ₀').comp measurable_snd).ennreal_toReal.sqrt)).mul
      (((measurable_gluedDensityRight σ₀ σ₁).comp measurable_fst).ennreal_toReal.sqrt.mul
        ((measurable_gluedDensityRight σ₀' σ₁').comp measurable_snd).ennreal_toReal.sqrt)
  have hmap_prod : (τ.prod τ').map (Prod.map Prod.snd Prod.snd) = σ₀.prod σ₀' := by
    rw [← Measure.map_prod_map (μa := τ) (μc := τ') measurable_snd measurable_snd, hτ₂₃, hτ₂₃']
  change ∫ q, Φ q *
      (Real.sqrt (σ₀.rnDeriv σ₀ q.1).toReal * Real.sqrt (σ₀'.rnDeriv σ₀' q.2).toReal) *
      (Real.sqrt (gluedDensityRight σ₀ σ₁ q.1).toReal *
        Real.sqrt (gluedDensityRight σ₀' σ₁' q.2).toReal) ∂(σ₀.prod σ₀') = _
  rw [← hmap_prod,
    integral_map (measurable_snd.prodMap measurable_snd).aemeasurable hm_int.aestronglyMeasurable]
  have hself1 : ∀ᵐ t ∂τ, σ₀.rnDeriv σ₀ (Prod.snd t) = 1 :=
    ae_of_ae_map (p := fun z ↦ σ₀.rnDeriv σ₀ z = 1) measurable_snd.aemeasurable
      (hτ₂₃ ▸ Measure.rnDeriv_self σ₀)
  have hself2 : ∀ᵐ s ∂τ', σ₀'.rnDeriv σ₀' (Prod.snd s) = 1 :=
    ae_of_ae_map (p := fun z ↦ σ₀'.rnDeriv σ₀' z = 1) measurable_snd.aemeasurable
      (hτ₂₃' ▸ Measure.rnDeriv_self σ₀')
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hself1,
    Measure.quasiMeasurePreserving_snd.ae hself2] with ⟨t, s⟩ ht hs
  simp only [Prod.map_apply, ht, hs, ENNReal.toReal_one, Real.sqrt_one, mul_one]

private lemma prod_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (τ : Measure α) (τ' : Measure β) [IsFiniteMeasure τ] [IsFiniteMeasure τ']
    {u : α → ℝ≥0∞} {v : β → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    [IsFiniteMeasure (τ.withDensity u)] [IsFiniteMeasure (τ'.withDensity v)] :
    IsFiniteMeasure ((τ.prod τ').withDensity fun p ↦ u p.1 * v p.2) ∧
      ((τ.prod τ').withDensity fun p ↦ u p.1 * v p.2) =
        (τ.withDensity u).prod (τ'.withDensity v) := by
  have hfin : IsFiniteMeasure ((τ.prod τ').withDensity fun p ↦ u p.1 * v p.2) := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ,
      lintegral_prod_mul (f := u) (g := v) hu.aemeasurable hv.aemeasurable,
      show ∫⁻ x, u x ∂τ = (τ.withDensity u) univ by
        rw [withDensity_apply _ .univ, setLIntegral_univ],
      show ∫⁻ y, v y ∂τ' = (τ'.withDensity v) univ by
        rw [withDensity_apply _ .univ, setLIntegral_univ]]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  refine ⟨hfin, Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
  have hf : Measurable fun p : α × β ↦ u p.1 * v p.2 :=
    (hu.comp measurable_fst).mul (hv.comp measurable_snd)
  rw [withDensity_apply _ (hs.prod ht),
    setLIntegral_prod (fun p : α × β ↦ u p.1 * v p.2) hf.aemeasurable,
    Measure.prod_prod, withDensity_apply _ hs, withDensity_apply _ ht]
  have hin : ∀ x, ∫⁻ y in t, u x * v y ∂τ' = u x * ∫⁻ y in t, v y ∂τ' :=
    fun x ↦ lintegral_const_mul (u x) (f := v) hv
  simp_rw [hin]
  exact lintegral_mul_const _ (f := u) hu

/-- **Pushforward lower bound for product Hellinger affinity of glued semi-couplings**:
for any bounded nonnegative measurable weight `Φ` on `(X₁ × X₃) × (Y₁ × Y₃)`, the `(τ.prod τ')`
geometric-mean integral of `gluedDensityLeft` and `gluedDensityRight` is bounded above by the
product Hellinger affinity of the composed semi-couplings. -/
theorem le_prodHellingerPairing_gluedSemiCoupling
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Y₃]
    {Φ : (X₁ × X₃) × (Y₁ × Y₃) → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ q, 0 ≤ Φ q)
    {M : ℝ} (hΦ_bdd : ∀ q, |Φ q| ≤ M)
    (γ₀ γ₁ : Measure (X₁ × X₂)) (σ₀ σ₁ : Measure (X₂ × X₃))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure σ₀] [IsFiniteMeasure σ₁]
    {τ : Measure (X₁ × X₂ × X₃)} [IsFiniteMeasure τ]
    (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) (hτ₂₃ : τ.map Prod.snd = σ₀)
    (γ₀' γ₁' : Measure (Y₁ × Y₂)) (σ₀' σ₁' : Measure (Y₂ × Y₃))
    [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁'] [IsFiniteMeasure σ₀'] [IsFiniteMeasure σ₁']
    {τ' : Measure (Y₁ × Y₂ × Y₃)} [IsFiniteMeasure τ']
    (hτ₁₂' : τ'.map (fun s ↦ (s.1, s.2.1)) = γ₁') (hτ₂₃' : τ'.map Prod.snd = σ₀')
    (x₁₀ : X₁) (x₃₀ : X₃) (y₁₀ : Y₁) (y₃₀ : Y₃) :
    ∫ p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃),
        Φ ((p.1.1, p.1.2.2), (p.2.1, p.2.2.2)) *
          (Real.sqrt ((gluedDensityLeft γ₀ γ₁ (p.1.1, p.1.2.1)).toReal *
              (gluedDensityLeft γ₀' γ₁' (p.2.1, p.2.2.1)).toReal) *
            Real.sqrt ((gluedDensityRight σ₀ σ₁ (p.1.2.1, p.1.2.2)).toReal *
              (gluedDensityRight σ₀' σ₁' (p.2.2.1, p.2.2.2)).toReal)) ∂(τ.prod τ') ≤
      prodHellingerPairing Φ
        (gluedSemiCouplingLeft γ₀ γ₁ τ x₃₀) (gluedSemiCouplingRight σ₀ σ₁ τ x₁₀)
        (gluedSemiCouplingLeft γ₀' γ₁' τ' y₃₀) (gluedSemiCouplingRight σ₀' σ₁' τ' y₁₀) := by
  have := isFiniteMeasure_gluedSemiCouplingLeft γ₀ γ₁ hτ₁₂ x₃₀
  have := isFiniteMeasure_gluedSemiCouplingRight σ₀ σ₁ hτ₂₃ x₁₀
  have := isFiniteMeasure_gluedSemiCouplingLeft γ₀' γ₁' hτ₁₂' y₃₀
  have := isFiniteMeasure_gluedSemiCouplingRight σ₀' σ₁' hτ₂₃' y₁₀
  set π₁₂ : X₁ × X₂ × X₃ → X₁ × X₂ := fun t ↦ (t.1, t.2.1)
  set π₁₃ : X₁ × X₂ × X₃ → X₁ × X₃ := fun t ↦ (t.1, t.2.2)
  set π₁₂' : Y₁ × Y₂ × Y₃ → Y₁ × Y₂ := fun s ↦ (s.1, s.2.1)
  set π₁₃' : Y₁ × Y₂ × Y₃ → Y₁ × Y₃ := fun s ↦ (s.1, s.2.2)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₁₃ : Measurable π₁₃ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hπ₁₂' : Measurable π₁₂' := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ₁₃' : Measurable π₁₃' := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set τ₀ := τ.withDensity fun t ↦ gluedDensityLeft γ₀ γ₁ (π₁₂ t)
  set τ₂ := τ.withDensity fun t ↦ gluedDensityRight σ₀ σ₁ t.2
  set τ₀' := τ'.withDensity fun s ↦ gluedDensityLeft γ₀' γ₁' (π₁₂' s)
  set τ₂' := τ'.withDensity fun s ↦ gluedDensityRight σ₀' σ₁' s.2
  have hfin_τ₀ : IsFiniteMeasure τ₀ := ⟨by
    rw [show τ₀ univ = (γ₀.restrict _) univ by
      rw [← map_withDensity_gluedDensityLeft_eq γ₀ γ₁ hτ₁₂, Measure.map_apply hπ₁₂ .univ,
        preimage_univ]]
    exact measure_lt_top _ _⟩
  have hfin_τ₂ : IsFiniteMeasure τ₂ := ⟨by
    rw [show τ₂ univ = (σ₁.restrict _) univ by
      rw [← map_withDensity_gluedDensityRight_eq σ₀ σ₁ hτ₂₃,
        Measure.map_apply measurable_snd .univ, preimage_univ]]
    exact measure_lt_top _ _⟩
  have hfin_τ₀' : IsFiniteMeasure τ₀' := ⟨by
    rw [show τ₀' univ = (γ₀'.restrict _) univ by
      rw [← map_withDensity_gluedDensityLeft_eq γ₀' γ₁' hτ₁₂', Measure.map_apply hπ₁₂' .univ,
        preimage_univ]]
    exact measure_lt_top _ _⟩
  have hfin_τ₂' : IsFiniteMeasure τ₂' := ⟨by
    rw [show τ₂' univ = (σ₁'.restrict _) univ by
      rw [← map_withDensity_gluedDensityRight_eq σ₀' σ₁' hτ₂₃',
        Measure.map_apply measurable_snd .univ, preimage_univ]]
    exact measure_lt_top _ _⟩
  have hmono := prodHellingerPairing_mono_measures hΦ_meas hΦ_nn hΦ_bdd
    (map_withDensity_gluedDensityLeft_le γ₀ γ₁ τ x₃₀)
    (map_withDensity_gluedDensityRight_le σ₀ σ₁ τ x₁₀)
    (map_withDensity_gluedDensityLeft_le γ₀' γ₁' τ' y₃₀)
    (map_withDensity_gluedDensityRight_le σ₀' σ₁' τ' y₁₀)
  set g : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃) → (X₁ × X₃) × (Y₁ × Y₃) := Prod.map π₁₃ π₁₃'
  have hg : Measurable g := hπ₁₃.prodMap hπ₁₃'
  let f₀ : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃) → ℝ≥0∞ :=
    fun p ↦ gluedDensityLeft γ₀ γ₁ (π₁₂ p.1) * gluedDensityLeft γ₀' γ₁' (π₁₂' p.2)
  let f₂ : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃) → ℝ≥0∞ :=
    fun p ↦ gluedDensityRight σ₀ σ₁ p.1.2 * gluedDensityRight σ₀' σ₁' p.2.2
  have hf₀ : Measurable f₀ :=
    (((measurable_gluedDensityLeft γ₀ γ₁).comp hπ₁₂).comp measurable_fst).mul
      (((measurable_gluedDensityLeft γ₀' γ₁').comp hπ₁₂').comp measurable_snd)
  have hf₂ : Measurable f₂ :=
    (((measurable_gluedDensityRight σ₀ σ₁).comp measurable_snd).comp measurable_fst).mul
      (((measurable_gluedDensityRight σ₀' σ₁').comp measurable_snd).comp measurable_snd)
  set P₀ := (τ.prod τ').withDensity f₀
  set P₂ := (τ.prod τ').withDensity f₂
  obtain ⟨hfinP₀, hP₀_eq⟩ := prod_withDensity_eq τ τ'
    (u := fun t ↦ gluedDensityLeft γ₀ γ₁ (π₁₂ t))
    (v := fun s ↦ gluedDensityLeft γ₀' γ₁' (π₁₂' s))
    ((measurable_gluedDensityLeft γ₀ γ₁).comp hπ₁₂)
    ((measurable_gluedDensityLeft γ₀' γ₁').comp hπ₁₂')
  obtain ⟨hfinP₂, hP₂_eq⟩ := prod_withDensity_eq τ τ'
    (u := fun t ↦ gluedDensityRight σ₀ σ₁ t.2)
    (v := fun s ↦ gluedDensityRight σ₀' σ₁' s.2)
    ((measurable_gluedDensityRight σ₀ σ₁).comp measurable_snd)
    ((measurable_gluedDensityRight σ₀' σ₁').comp measurable_snd)
  have hP₀_ac : P₀ ≪ τ.prod τ' := withDensity_absolutelyContinuous _ _
  have hP₂_ac : P₂ ≪ τ.prod τ' := withDensity_absolutelyContinuous _ _
  set K : (X₁ × X₃) × (Y₁ × Y₃) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (Φ q)
  have hlin := lintegral_sqrt_rnDeriv_mul_le_map hP₀_ac hP₂_ac hg hΦ_meas.ennreal_ofReal
  have h_int_lhs : Integrable (fun p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃) ↦
      Φ (g p) * (Real.sqrt (f₀ p).toReal * Real.sqrt (f₂ p).toReal)) (τ.prod τ') := by
    set C := max M 0 + 1
    have hC : 0 ≤ C := by positivity
    have hu : Integrable (fun p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃) ↦ (f₀ p).toReal) (τ.prod τ') := by
      simpa [f₀, ENNReal.toReal_mul] using
        (integrable_toReal_gluedDensityLeft γ₀ γ₁ hτ₁₂).mul_prod
          (integrable_toReal_gluedDensityLeft γ₀' γ₁' hτ₁₂')
    have hv : Integrable (fun p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃) ↦ (f₂ p).toReal) (τ.prod τ') := by
      simpa [f₂, ENNReal.toReal_mul] using
        (integrable_toReal_gluedDensityRight σ₀ σ₁ hτ₂₃).mul_prod
          (integrable_toReal_gluedDensityRight σ₀' σ₁' hτ₂₃')
    refine (((hu.add hv).const_mul C).div_const 2).mono'
      ((hΦ_meas.comp hg).mul
        (hf₀.ennreal_toReal.sqrt.mul hf₂.ennreal_toReal.sqrt)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_nn (g p)),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hΦC : Φ (g p) ≤ C := (le_abs_self _).trans
      ((hΦ_bdd (g p)).trans ((le_max_left M 0).trans (by linarith)))
    have h1 : Φ (g p) * (Real.sqrt (f₀ p).toReal * Real.sqrt (f₂ p).toReal) ≤
        C * (Real.sqrt (f₀ p).toReal * Real.sqrt (f₂ p).toReal) :=
      mul_le_mul_of_nonneg_right hΦC (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsqa := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (f₀ p).toReal)
    have hsqb := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (f₂ p).toReal)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (f₀ p).toReal - Real.sqrt (f₂ p).toReal),
      mul_nonneg hC (sq_nonneg (Real.sqrt (f₀ p).toReal - Real.sqrt (f₂ p).toReal))]
  have hlhs_eq : ENNReal.ofReal (∫ p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃),
      Φ (g p) * (Real.sqrt ((gluedDensityLeft γ₀ γ₁ (π₁₂ p.1)).toReal *
          (gluedDensityLeft γ₀' γ₁' (π₁₂' p.2)).toReal) *
        Real.sqrt ((gluedDensityRight σ₀ σ₁ p.1.2).toReal *
          (gluedDensityRight σ₀' σ₁' p.2.2).toReal)) ∂(τ.prod τ')) =
      ∫⁻ p, ENNReal.ofReal (Real.sqrt (P₀.rnDeriv (τ.prod τ') p).toReal *
        Real.sqrt (P₂.rnDeriv (τ.prod τ') p).toReal) * K (g p) ∂(τ.prod τ') := by
    have h_int_lhs' : Integrable (fun p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃) ↦
        Φ (g p) * (Real.sqrt ((gluedDensityLeft γ₀ γ₁ (π₁₂ p.1)).toReal *
            (gluedDensityLeft γ₀' γ₁' (π₁₂' p.2)).toReal) *
          Real.sqrt ((gluedDensityRight σ₀ σ₁ p.1.2).toReal *
            (gluedDensityRight σ₀' σ₁' p.2.2).toReal))) (τ.prod τ') := by
      simpa only [f₀, f₂, ENNReal.toReal_mul] using h_int_lhs
    rw [ofReal_integral_eq_lintegral_ofReal h_int_lhs'
      (Eventually.of_forall fun p ↦
        mul_nonneg (hΦ_nn (g p)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity (τ.prod τ') hf₀,
      Measure.rnDeriv_withDensity (τ.prod τ') hf₂] with p h0p h2p
    rw [h0p, h2p]
    have h0p' : (f₀ p).toReal =
        (gluedDensityLeft γ₀ γ₁ (π₁₂ p.1)).toReal *
          (gluedDensityLeft γ₀' γ₁' (π₁₂' p.2)).toReal := ENNReal.toReal_mul
    have h2p' : (f₂ p).toReal =
        (gluedDensityRight σ₀ σ₁ p.1.2).toReal *
          (gluedDensityRight σ₀' σ₁' p.2.2).toReal := ENNReal.toReal_mul
    rw [h0p', h2p', show K (g p) = ENNReal.ofReal (Φ (g p)) from rfl, mul_comm]
    exact ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hrhs_eq : ENNReal.ofReal (∫ q : (X₁ × X₃) × (Y₁ × Y₃),
      Φ q * Real.sqrt ((P₀.map g).rnDeriv ((τ.prod τ').map g) q).toReal *
        Real.sqrt ((P₂.map g).rnDeriv ((τ.prod τ').map g) q).toReal ∂((τ.prod τ').map g)) =
      ∫⁻ q, ENNReal.ofReal (Real.sqrt ((P₀.map g).rnDeriv ((τ.prod τ').map g) q).toReal *
        Real.sqrt ((P₂.map g).rnDeriv ((τ.prod τ').map g) q).toReal) * K q
        ∂((τ.prod τ').map g) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_hellinger_integrand hΦ_meas hΦ_bdd (P₀.map g) (P₂.map g) ((τ.prod τ').map g))
      (Eventually.of_forall fun q ↦
        mul_nonneg (mul_nonneg (hΦ_nn q) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
    refine lintegral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only [K]
    rw [mul_assoc, ENNReal.ofReal_mul (hΦ_nn q), mul_comm]
  have h_real_push :
      ∫ p : (X₁ × X₂ × X₃) × (Y₁ × Y₂ × Y₃),
        Φ (g p) * (Real.sqrt ((gluedDensityLeft γ₀ γ₁ (π₁₂ p.1)).toReal *
            (gluedDensityLeft γ₀' γ₁' (π₁₂' p.2)).toReal) *
          Real.sqrt ((gluedDensityRight σ₀ σ₁ p.1.2).toReal *
            (gluedDensityRight σ₀' σ₁' p.2.2).toReal)) ∂(τ.prod τ') ≤
      ∫ q : (X₁ × X₃) × (Y₁ × Y₃),
        Φ q * Real.sqrt ((P₀.map g).rnDeriv ((τ.prod τ').map g) q).toReal *
          Real.sqrt ((P₂.map g).rnDeriv ((τ.prod τ').map g) q).toReal ∂((τ.prod τ').map g) := by
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun q ↦
      mul_nonneg (mul_nonneg (hΦ_nn q) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).1 ?_
    rw [hlhs_eq, hrhs_eq]
    exact hlin
  have h_pair_eq :
      ∫ q : (X₁ × X₃) × (Y₁ × Y₃),
        Φ q * Real.sqrt ((P₀.map g).rnDeriv ((τ.prod τ').map g) q).toReal *
          Real.sqrt ((P₂.map g).rnDeriv ((τ.prod τ').map g) q).toReal ∂((τ.prod τ').map g) =
      prodHellingerPairing Φ (τ₀.map π₁₃) (τ₂.map π₁₃) (τ₀'.map π₁₃') (τ₂'.map π₁₃') := by
    have hmapP₀ : P₀.map g = (τ₀.map π₁₃).prod (τ₀'.map π₁₃') := by
      dsimp only [P₀, f₀]
      rw [hP₀_eq, Measure.map_prod_map _ _ hπ₁₃ hπ₁₃']
    have hmapP₂ : P₂.map g = (τ₂.map π₁₃).prod (τ₂'.map π₁₃') := by
      dsimp only [P₂, f₂]
      rw [hP₂_eq, Measure.map_prod_map _ _ hπ₁₃ hπ₁₃']
    rw [← hellingerPairing_eq_of_ac hΦ_meas hΦ_nn (hP₀_ac.map hg) (hP₂_ac.map hg),
      hmapP₀, hmapP₂, prodHellingerPairing_eq_hellingerPairing_prod hΦ_meas hΦ_nn]
  exact h_real_push.trans (h_pair_eq ▸ hmono)

end ProductHellingerGluing

end MeasureTheory
