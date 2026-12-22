module

public import Mathlib.MeasureTheory.Measure.Tilted
public import PaperLib.Probability.LargeDeviations.Varadhan

import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Topology.Instances.EReal

/-!
# Closed-Set Varadhan Bounds and Ellis's Tilted Large Deviation Principle

This module develops closed-set restricted Varadhan upper bounds, Ellis's tilted large deviation
principle for `MeasureTheory.Measure.tilted` (`Mathlib.MeasureTheory.Measure.Tilted`) beyond
bounded continuous potentials (under Varadhan's exponential tail condition or superlinear
exponential moments), goodness of the tilted rate functional `ldpTiltedRate`, and sharpness and
non-vacuity witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.ldpTiltedPartitionFun`, `ProbabilityTheory.ldpTiltedPartitionFun_def`,
  `ProbabilityTheory.ldpTiltedPartitionFun_zero_measure`,
  `ProbabilityTheory.ldpTiltedPartitionFun_zero_pot`,
  `ProbabilityTheory.ldpTiltedPartitionFun_ne_zero_of_ne_zero`,
  `ProbabilityTheory.ldpTiltedPartitionFun_ne_zero`
- `ProbabilityTheory.ldpUnnormalizedTiltedMeasure`,
  `ProbabilityTheory.ldpUnnormalizedTiltedMeasure_def`,
  `ProbabilityTheory.ldpUnnormalizedTiltedMeasure_univ`,
  `ProbabilityTheory.ldpUnnormalizedTiltedMeasure_apply`,
  `ProbabilityTheory.ldpUnnormalizedTiltedMeasure_zero_measure`,
  `ProbabilityTheory.ldpUnnormalizedTiltedMeasure_zero_pot`
- `ProbabilityTheory.ldpTiltedRate`, `ProbabilityTheory.ldpTiltedRate_def`,
  `ProbabilityTheory.ldpTiltedRate_of_eq_top`, `ProbabilityTheory.ldpTiltedRate_of_ne_top`,
  `ProbabilityTheory.ldpTiltedRate_add_const`, `ProbabilityTheory.coe_ldpTiltedRate_of_ne_top`,
  `ProbabilityTheory.coe_ldpTiltedRate`, `ProbabilityTheory.ldpTiltedRate_eq_top_iff`,
  `ProbabilityTheory.neg_coe_sInf_image_ldpTiltedRate`,
  `ProbabilityTheory.sInf_range_ldpTiltedRate`,
  `ProbabilityTheory.lowerSemicontinuous_ldpTiltedRate`
- `ProbabilityTheory.varadhanDualOn_eq_neg_sInf_image`,
  `ProbabilityTheory.varadhan_upper_bound_closed`,
  `ProbabilityTheory.varadhan_upper_bound_closed_of_hasLDP`,
  `ProbabilityTheory.varadhan_upper_bound_closed_unnormalized_of_hasLDP`,
  `ProbabilityTheory.varadhan_upper_bound_closed_of_bddAbove`,
  `ProbabilityTheory.varadhan_upper_bound_closed_of_exp_moment`
- `ProbabilityTheory.varadhanDual_ne_bot_of_exists_ne_top`,
  `ProbabilityTheory.varadhanDual_ne_top_of_hasLDP`,
  `ProbabilityTheory.varadhanDual_ne_bot_ne_top_of_hasLDP`,
  `ProbabilityTheory.tendsto_ldpTiltedPartitionFun_of_hasLDP`,
  `ProbabilityTheory.eventually_ldpTiltedPartitionFun_ne_zero_ne_top_of_hasLDP`,
  `ProbabilityTheory.eventually_isProbabilityMeasure_tilted_of_hasLDP`,
  `ProbabilityTheory.hasLDP_tilted_of_univ_le`,
  `ProbabilityTheory.hasLDP_tilted_of_tail`,
  `ProbabilityTheory.hasLDP_tilted_of_bddAbove`,
  `ProbabilityTheory.isGoodRateFunction_ldpTiltedRate_of_bddAbove`,
  `ProbabilityTheory.isGoodRateFunction_ldpTiltedRate_of_exp_moment`,
  `ProbabilityTheory.hasLDP_tilted_of_exp_moment`
- `ProbabilityTheory.isGoodRateFunction_ofReal_abs_real`,
  `ProbabilityTheory.varadhanDual_ofReal_abs_abs_real`,
  `ProbabilityTheory.ldpTiltedRate_ofReal_abs_abs_real`,
  `ProbabilityTheory.not_isGoodRateFunction_ldpTiltedRate_ofReal_abs_abs_real`,
  `ProbabilityTheory.tiltedWitnessMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureTiltedWitnessMeasure`,
  `ProbabilityTheory.tiltedWitnessBaseRate`,
  `ProbabilityTheory.isGoodRateFunction_tiltedWitnessBaseRate`,
  `ProbabilityTheory.hasLDP_tiltedWitnessMeasure`,
  `ProbabilityTheory.not_bddAbove_two_mul_real`,
  `ProbabilityTheory.exp_moment_tiltedWitnessMeasure_two_mul`,
  `ProbabilityTheory.varadhanDual_tiltedWitnessBaseRate_two_mul`,
  `ProbabilityTheory.ldpTiltedRate_tiltedWitnessBaseRate_two_mul`,
  `ProbabilityTheory.hasLDP_and_isGoodRateFunction_tiltedWitnessMeasure`

## References

* Paul Dupuis, Richard S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley (1997), DOI: 10.1002/9781118165904.
* S. R. S. Varadhan, *Large Deviations and Applications*, SIAM (1984),
  DOI: 10.1137/1.9781611970241.
* Amir Dembo, Ofer Zeitouni, *Large Deviations Techniques and Applications*, Springer (1998),
  DOI: 10.1007/978-1-4612-5320-4.
-/

public section

open Filter Topology MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Exponential Partition Functions and Tilted Rate Identities -/

section TiltedDefs

variable {X : Type*}

/-- Exponentially tilted partition function `∫⁻ x, exp (φ x / ε) ∂μ` at speed `ε : ℝ≥0`. -/
noncomputable def ldpTiltedPartitionFun [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X)
    (φ : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂μ

/-- Definitional expansion of `ldpTiltedPartitionFun`. -/
theorem ldpTiltedPartitionFun_def [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X) (φ : X → ℝ) :
    ldpTiltedPartitionFun ε μ φ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂μ := by rfl

@[simp, grind =]
theorem ldpTiltedPartitionFun_zero_measure [MeasurableSpace X] (ε : ℝ≥0) (φ : X → ℝ) :
    ldpTiltedPartitionFun ε (0 : Measure X) φ = 0 := by
  simp [ldpTiltedPartitionFun]

@[simp, grind =]
theorem ldpTiltedPartitionFun_zero_pot [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X) :
    ldpTiltedPartitionFun ε μ (fun _ ↦ 0) = μ Set.univ := by
  simp [ldpTiltedPartitionFun]

/-- For any nonzero measure `μ` and measurable `φ : X → ℝ`, `ldpTiltedPartitionFun ε μ φ` is
strictly positive (`≠ 0`), because `exp (φ x / ε) > 0` pointwise. -/
theorem ldpTiltedPartitionFun_ne_zero_of_ne_zero [MeasurableSpace X] (ε : ℝ≥0) {μ : Measure X}
    (hμ : μ ≠ 0) {φ : X → ℝ} (hφ : Measurable φ) :
    ldpTiltedPartitionFun ε μ φ ≠ 0 := by
  have hf_meas : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (φ x / (ε : ℝ)))) :=
    Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp (hφ.div_const _))
  rw [ldpTiltedPartitionFun_def, Ne, lintegral_eq_zero_iff hf_meas]
  intro hae
  have huniv : {x : X | ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ≠ 0} = Set.univ :=
    eq_univ_of_forall fun x ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hμ0 : μ Set.univ = 0 := by
    rw [← huniv]
    exact ae_iff.1 hae
  exact hμ (Measure.measure_univ_eq_zero.1 hμ0)

/-- For any probability measure `μ` and measurable `φ`, `ldpTiltedPartitionFun ε μ φ ≠ 0`. -/
theorem ldpTiltedPartitionFun_ne_zero [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X)
    [IsProbabilityMeasure μ] {φ : X → ℝ} (hφ : Measurable φ) :
    ldpTiltedPartitionFun ε μ φ ≠ 0 :=
  ldpTiltedPartitionFun_ne_zero_of_ne_zero ε (IsProbabilityMeasure.ne_zero μ) hφ

/-- Unnormalized exponentially tilted measure `μ.withDensity (x ↦ exp (φ x / ε))` at speed `ε`. -/
noncomputable def ldpUnnormalizedTiltedMeasure [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X)
    (φ : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))))

/-- Definitional expansion of `ldpUnnormalizedTiltedMeasure`. -/
theorem ldpUnnormalizedTiltedMeasure_def [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X)
    (φ : X → ℝ) :
    ldpUnnormalizedTiltedMeasure ε μ φ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (φ x / (ε : ℝ)))) := by rfl

/-- Evaluating `ldpUnnormalizedTiltedMeasure ε μ φ` on `Set.univ` recovers
`ldpTiltedPartitionFun ε μ φ`. -/
@[simp, grind =]
theorem ldpUnnormalizedTiltedMeasure_univ [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X)
    (φ : X → ℝ) :
    ldpUnnormalizedTiltedMeasure ε μ φ Set.univ = ldpTiltedPartitionFun ε μ φ := by
  rw [ldpUnnormalizedTiltedMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ldpTiltedPartitionFun_def]

/-- Evaluating `ldpUnnormalizedTiltedMeasure ε μ φ` on a measurable set `S` gives the restricted
exponential Lebesgue integral over `S`. -/
@[grind =]
theorem ldpUnnormalizedTiltedMeasure_apply [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X)
    (φ : X → ℝ) {S : Set X} (hS : MeasurableSet S) :
    ldpUnnormalizedTiltedMeasure ε μ φ S =
      ∫⁻ x in S, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂μ := by
  rw [ldpUnnormalizedTiltedMeasure_def, withDensity_apply _ hS]

@[simp, grind =]
theorem ldpUnnormalizedTiltedMeasure_zero_measure [MeasurableSpace X] (ε : ℝ≥0) (φ : X → ℝ) :
    ldpUnnormalizedTiltedMeasure ε (0 : Measure X) φ = 0 := by
  simp [ldpUnnormalizedTiltedMeasure]

@[simp, grind =]
theorem ldpUnnormalizedTiltedMeasure_zero_pot [MeasurableSpace X] (ε : ℝ≥0) (μ : Measure X) :
    ldpUnnormalizedTiltedMeasure ε μ (fun _ ↦ 0) = μ := by
  simp [ldpUnnormalizedTiltedMeasure]

/-- **Ellis's tilted rate functional** `I_φ(x) = I₀(x) - φ(x) + Λ(φ)` when `I₀(x) < ∞`, and `∞`
when `I₀(x) = ∞`. When `varadhanDual I₀ φ ∈ {⊥, ⊤}`, this totalized definition evaluates
identically to `∞`. -/
noncomputable def ldpTiltedRate (I₀ : X → ℝ≥0∞) (φ : X → ℝ) (x : X) : ℝ≥0∞ :=
  if I₀ x = ∞ then ∞ else ((I₀ x : EReal) - (φ x : EReal) + varadhanDual I₀ φ).toENNReal

/-- Definitional expansion of `ldpTiltedRate`. -/
theorem ldpTiltedRate_def (I₀ : X → ℝ≥0∞) (φ : X → ℝ) (x : X) :
    ldpTiltedRate I₀ φ x =
      if I₀ x = ∞ then ∞
      else ((I₀ x : EReal) - (φ x : EReal) + varadhanDual I₀ φ).toENNReal := by rfl

@[simp, grind =]
theorem ldpTiltedRate_of_eq_top {I₀ : X → ℝ≥0∞} (φ : X → ℝ) {x : X} (hx : I₀ x = ∞) :
    ldpTiltedRate I₀ φ x = ∞ := by
  simp [ldpTiltedRate_def, hx]

/-- Reduction of `ldpTiltedRate I₀ φ x` at points where `I₀ x ≠ ∞`. -/
theorem ldpTiltedRate_of_ne_top {I₀ : X → ℝ≥0∞} (φ : X → ℝ) {x : X} (hx : I₀ x ≠ ∞) :
    ldpTiltedRate I₀ φ x = ((I₀ x : EReal) - (φ x : EReal) + varadhanDual I₀ φ).toENNReal := by
  simp [ldpTiltedRate_def, hx]

private noncomputable def addCoeOrderIsoTilted (c : ℝ) : EReal ≃o EReal where
  toFun x := (c : EReal) + x
  invFun x := ((-c : ℝ) : EReal) + x
  left_inv x := by
    dsimp only; rw [add_comm, EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_left]
  right_inv x := by
    dsimp only
    rw [add_comm, ← neg_neg (c : EReal), ← EReal.coe_neg, ← sub_eq_add_neg,
      EReal.add_sub_cancel_left]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]; rw [add_comm (c : EReal) x, add_comm (c : EReal) y]
    exact (EReal.addLECancellable_coe c).add_le_add_iff_right

private lemma coe_add_coe_add_ereal (a b : ℝ) (w : EReal) :
    ((a + b : ℝ) : EReal) + w = (a : EReal) + ((b : EReal) + w) := by
  induction w with
  | bot => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, add_assoc]
  | top => simp

private lemma neg_sInf_ereal (s : Set EReal) : -sInf s = sSup (Neg.neg '' s) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [EReal.neg_le]
    refine le_sInf fun x hx ↦ ?_
    rw [EReal.neg_le]
    exact le_sSup (mem_image_of_mem _ hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact EReal.neg_le_neg_iff.2 (sInf_le hx)

/-- Gauge invariance of `ldpTiltedRate` under adding a real constant `c` to the potential `φ`. -/
theorem ldpTiltedRate_add_const (I₀ : X → ℝ≥0∞) (φ : X → ℝ) (c : ℝ) :
    ldpTiltedRate I₀ (fun x ↦ φ x + c) = ldpTiltedRate I₀ φ := by
  ext x
  by_cases hx : I₀ x = ∞
  · simp [hx]
  · rw [ldpTiltedRate_of_ne_top _ hx, ldpTiltedRate_of_ne_top _ hx, varadhanDual_add_const]
    obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hx).symm⟩
    rw [hr]
    congr 1
    have h1 : ((r : ℝ≥0∞) : EReal) - ((φ x + c : ℝ) : EReal) =
        (((r : ℝ) - φ x - c : ℝ) : EReal) := by
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]; congr 1; ring
    have h2 : ((r : ℝ≥0∞) : EReal) - (φ x : EReal) = (((r : ℝ) - φ x : ℝ) : EReal) := by
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
    rw [h1, h2, add_comm (varadhanDual I₀ φ) (c : EReal),
      ← coe_add_coe_add_ereal ((r : ℝ) - φ x - c) c (varadhanDual I₀ φ)]
    congr 2; ring

private lemma nonneg_sub_add_varadhanDual_of_ne_top {I₀ : X → ℝ≥0∞} (φ : X → ℝ) {x : X}
    (hx : I₀ x ≠ ∞) :
    0 ≤ (I₀ x : EReal) - (φ x : EReal) + varadhanDual I₀ φ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hx).symm⟩
  have hle : (((φ x - r : ℝ) : EReal)) ≤ varadhanDual I₀ φ := by
    rw [EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real, ← hr, varadhanDual_eq_sSup_range]
    exact le_sSup ⟨x, rfl⟩
  have hsub : (I₀ x : EReal) - (φ x : EReal) = (((r : ℝ) - φ x : ℝ) : EReal) := by
    rw [hr, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
  rw [hsub]
  have h0 : (0 : EReal) = (((r : ℝ) - φ x : ℝ) : EReal) + (((φ x - r : ℝ) : EReal)) := by
    rw [← EReal.coe_add]; simp
  rw [h0]
  exact add_le_add_right hle _

/-- Coercion of `ldpTiltedRate I₀ φ x` to `EReal` at any point where `I₀ x ≠ ∞`. -/
theorem coe_ldpTiltedRate_of_ne_top {I₀ : X → ℝ≥0∞} (φ : X → ℝ) {x : X} (hx : I₀ x ≠ ∞) :
    (ldpTiltedRate I₀ φ x : EReal) = (I₀ x : EReal) - (φ x : EReal) + varadhanDual I₀ φ := by
  rw [ldpTiltedRate_of_ne_top φ hx,
    EReal.coe_toENNReal (nonneg_sub_add_varadhanDual_of_ne_top φ hx)]

/-- Coercion of `ldpTiltedRate I₀ φ x` to `EReal` whenever `varadhanDual I₀ φ ≠ ⊥` (in particular,
whenever `varadhanDual I₀ φ` is finite). -/
theorem coe_ldpTiltedRate {I₀ : X → ℝ≥0∞} {φ : X → ℝ} (hbot : varadhanDual I₀ φ ≠ ⊥) (x : X) :
    (ldpTiltedRate I₀ φ x : EReal) = (I₀ x : EReal) - (φ x : EReal) + varadhanDual I₀ φ := by
  by_cases hx : I₀ x = ∞
  · rw [ldpTiltedRate_of_eq_top φ hx, hx, EReal.coe_ennreal_top]
    have htop_sub : (⊤ : EReal) - (φ x : EReal) = ⊤ := by
      rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
    rw [htop_sub, EReal.top_add_of_ne_bot hbot]
  · exact coe_ldpTiltedRate_of_ne_top φ hx

/-- When `varadhanDual I₀ φ` is finite (`≠ ⊥` and `≠ ⊤`), `ldpTiltedRate I₀ φ x = ∞` if and only if
`I₀ x = ∞`. -/
theorem ldpTiltedRate_eq_top_iff {I₀ : X → ℝ≥0∞} {φ : X → ℝ} (hbot : varadhanDual I₀ φ ≠ ⊥)
    (htop : varadhanDual I₀ φ ≠ ⊤) (x : X) :
    ldpTiltedRate I₀ φ x = ∞ ↔ I₀ x = ∞ := by
  refine ⟨fun h ↦ ?_, ldpTiltedRate_of_eq_top φ⟩
  by_contra hx
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hx).symm⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, varadhanDual I₀ φ = Λ :=
    ⟨(varadhanDual I₀ φ).toReal, (EReal.coe_toReal htop hbot).symm⟩
  have hcoe := coe_ldpTiltedRate hbot x
  rw [h, hr, hΛ, EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
    ← EReal.coe_add] at hcoe
  exact EReal.coe_ne_top _ hcoe.symm

/-- For every subset `S ⊆ X` and finite `varadhanDual I₀ φ`, the negative infimum of
`ldpTiltedRate I₀ φ` over `S` equals `varadhanDualOn S I₀ φ - varadhanDual I₀ φ`. -/
theorem neg_coe_sInf_image_ldpTiltedRate {I₀ : X → ℝ≥0∞} {φ : X → ℝ}
    (hbot : varadhanDual I₀ φ ≠ ⊥) (htop : varadhanDual I₀ φ ≠ ⊤) (S : Set X) :
    -(↑(sInf (ldpTiltedRate I₀ φ '' S)) : EReal) =
      varadhanDualOn S I₀ φ - varadhanDual I₀ φ := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, varadhanDual I₀ φ = Λ :=
    ⟨(varadhanDual I₀ φ).toReal, (EReal.coe_toReal htop hbot).symm⟩
  have hneg_pt : ∀ x : X,
      -(ldpTiltedRate I₀ φ x : EReal) =
        ((φ x : EReal) - (I₀ x : EReal)) - (Λ : EReal) := fun x ↦ by
    have hcoe := coe_ldpTiltedRate hbot x
    rw [hcoe, hΛ]
    by_cases hx : I₀ x = ∞
    · simp [hx]
    · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hx).symm⟩
      rw [hr, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg,
        ← EReal.coe_sub, ← EReal.coe_sub]
      congr 1; ring
  have hcoe_inf : (↑(sInf (ldpTiltedRate I₀ φ '' S)) : EReal) =
      sInf ((fun x : X ↦ (ldpTiltedRate I₀ φ x : EReal)) '' S) := by
    rw [sInf_image, EReal.coe_ennreal_iInf]
    simp_rw [EReal.coe_ennreal_iInf]
    rw [sInf_image]
  rw [hcoe_inf, neg_sInf_ereal, ← image_comp]
  have hcomp : (Neg.neg ∘ fun x : X ↦ (ldpTiltedRate I₀ φ x : EReal)) =
      addCoeOrderIsoTilted (-Λ) ∘ fun x : X ↦ (φ x : EReal) - (I₀ x : EReal) :=
    funext fun x ↦ by
      change -(ldpTiltedRate I₀ φ x : EReal) =
        ((-Λ : ℝ) : EReal) + ((φ x : EReal) - (I₀ x : EReal))
      rw [hneg_pt x, EReal.coe_neg, sub_eq_add_neg, add_comm]
  rw [hcomp, image_comp, sSup_image, ← (addCoeOrderIsoTilted (-Λ)).map_sSup,
    ← varadhanDualOn_eq_sSup_image, hΛ]
  change ((-Λ : ℝ) : EReal) + varadhanDualOn S I₀ φ = varadhanDualOn S I₀ φ - (Λ : EReal)
  rw [EReal.coe_neg, sub_eq_add_neg, add_comm]

/-- Whenever `varadhanDual I₀ φ` is finite, the global infimum of `ldpTiltedRate I₀ φ` over `X`
is `0`. -/
theorem sInf_range_ldpTiltedRate {I₀ : X → ℝ≥0∞} {φ : X → ℝ}
    (hbot : varadhanDual I₀ φ ≠ ⊥) (htop : varadhanDual I₀ φ ≠ ⊤) :
    sInf (Set.range (ldpTiltedRate I₀ φ)) = 0 := by
  have h := neg_coe_sInf_image_ldpTiltedRate hbot htop Set.univ
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, varadhanDual I₀ φ = Λ :=
    ⟨(varadhanDual I₀ φ).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [image_univ, ← varadhanDual_def, hΛ, ← EReal.coe_sub, sub_self, EReal.coe_zero] at h
  exact EReal.coe_ennreal_injective (neg_injective (by simpa using h))

private lemma ldpTiltedRate_eq_top_of_varadhanDual_eq_bot {I₀ : X → ℝ≥0∞} {φ : X → ℝ}
    (hbot : varadhanDual I₀ φ = ⊥) :
    ldpTiltedRate I₀ φ = fun _ ↦ ∞ := by
  ext x
  by_cases hx : I₀ x = ∞
  · simp [hx]
  · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hx).symm⟩
    have hle : (((φ x - r : ℝ) : EReal)) ≤ varadhanDual I₀ φ := by
      rw [EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real, ← hr, varadhanDual_eq_sSup_range]
      exact le_sSup ⟨x, rfl⟩
    rw [hbot] at hle
    exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))

/-- Lower semicontinuity of `ldpTiltedRate I₀ φ` whenever `I₀` is lower semicontinuous and `φ` is
continuous. -/
theorem lowerSemicontinuous_ldpTiltedRate [TopologicalSpace X] {I₀ : X → ℝ≥0∞}
    (hI₀ : LowerSemicontinuous I₀) {φ : X → ℝ} (hφ : Continuous φ) :
    LowerSemicontinuous (ldpTiltedRate I₀ φ) := by
  rcases eq_or_ne (varadhanDual I₀ φ) ⊥ with hbot | hbot
  · rw [ldpTiltedRate_eq_top_of_varadhanDual_eq_bot hbot]
    exact lowerSemicontinuous_const
  rcases eq_or_ne (varadhanDual I₀ φ) ⊤ with htop | htop
  · have hall : ldpTiltedRate I₀ φ = fun _ ↦ ∞ := by
      ext x
      by_cases hx : I₀ x = ∞
      · simp [hx]
      · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hx).symm⟩
        rw [ldpTiltedRate_of_ne_top φ hx, hr, htop, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
          EReal.coe_add_top, EReal.toENNReal_top]
    rw [hall]
    exact lowerSemicontinuous_const
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, varadhanDual I₀ φ = Λ :=
    ⟨(varadhanDual I₀ φ).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro α
  rcases eq_or_ne α ∞ with rfl | hα
  · simp
  lift α to ℝ≥0 using hα with a
  rw [← isOpen_compl_iff]
  change IsOpen {x : X | ldpTiltedRate I₀ φ x ≤ (a : ℝ≥0∞)}ᶜ
  have hcompl : {x : X | ldpTiltedRate I₀ φ x ≤ (a : ℝ≥0∞)}ᶜ =
      {x : X | (((a : ℝ) + φ x - Λ : ℝ) : EReal) < (I₀ x : EReal)} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_nnreal_eq_coe_real,
      coe_ldpTiltedRate hbot x, hΛ]
    by_cases hx : I₀ x = ∞
    · rw [hx, EReal.coe_ennreal_top]
      have htop_rhs : (⊤ : EReal) - (φ x : EReal) + (Λ : EReal) = ⊤ := by
        rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe, EReal.top_add_coe]
      rw [htop_rhs]
      exact iff_of_true (EReal.coe_lt_top _) (EReal.coe_lt_top _)
    · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hx).symm⟩
      rw [hr, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_lt_coe_iff,
        EReal.coe_lt_coe_iff]
      constructor <;> intro h <;> linarith
  rw [hcompl, isOpen_iff_mem_nhds]
  intro x₀ hx₀
  set g : X → ℝ := fun x ↦ (a : ℝ) + φ x - Λ
  have hg_cont : Continuous g := (continuous_const.add hφ).sub continuous_const
  change (g x₀ : EReal) < (I₀ x₀ : EReal) at hx₀
  rcases lt_or_ge (g x₀) 0 with hneg | hnonneg
  · refine Filter.mem_of_superset ((isOpen_lt hg_cont continuous_const).mem_nhds hneg) fun y hy ↦ ?_
    exact (EReal.coe_neg'.2 hy).trans_le (EReal.coe_ennreal_nonneg _)
  · obtain ⟨q, hgx_q, hq_Ix⟩ := EReal.exists_between_coe_real hx₀
    have hq_nonneg : 0 ≤ q := hnonneg.trans (EReal.coe_lt_coe_iff.1 hgx_q).le
    have hIx_gt : ENNReal.ofReal q < I₀ x₀ := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hq_nonneg]
      exact hq_Ix
    have hU : IsOpen ({y : X | g y < q} ∩ {y : X | ENNReal.ofReal q < I₀ y}) :=
      (isOpen_lt hg_cont continuous_const).inter (hI₀.isOpen_preimage _)
    refine Filter.mem_of_superset (hU.mem_nhds ⟨EReal.coe_lt_coe_iff.1 hgx_q, hIx_gt⟩) fun y hy ↦ ?_
    have hy1 : (g y : EReal) < (q : EReal) := EReal.coe_lt_coe_iff.2 hy.1
    have hy2 : (q : EReal) < (I₀ y : EReal) := by
      have h := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hy.2
      rwa [EReal.coe_ennreal_ofReal, max_eq_left hq_nonneg] at h
    exact hy1.trans hy2

end TiltedDefs

/-! ### Closed-Set Restricted Varadhan Upper Bound -/

section ClosedUpperBound

variable {ι X : Type*}

private lemma mul_log_ofReal_exp_div_mul_tilted {e : ℝ≥0} (he : 0 < e) (c : ℝ) (x : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (e : ℝ))) * x) =
      (c : EReal) + ((e : ℝ) : EReal) * ENNReal.log x := by
  have he_real : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 he_real.le) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ _ he_real.ne']

private lemma limsup_setLIntegral_le_add_tilted [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (μ : ι → Measure X) {S : Set X} (hS : MeasurableSet S)
    {φ : X → ℝ} (c : ℝ) (hφ : ∀ x ∈ S, φ x ≤ c) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in S, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      (c : EReal) + limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) l := by
  refine (limsup_le_limsup (hε_pos.mono fun i hi ↦ ?_)).trans_eq (EReal.limsup_coe_add c _)
  have hint : ∫⁻ x in S, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
      ENNReal.ofReal (Real.exp (c / (ε i : ℝ))) * μ i S :=
    (setLIntegral_mono' hS fun x hx ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hφ x hx) (NNReal.coe_nonneg _)))).trans_eq
      (by simp)
  rw [← mul_log_ofReal_exp_div_mul_tilted hi c (μ i S)]
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hint) (by exact_mod_cast (ε i).val_nonneg)

private lemma exists_slab_partition_tilted {L M δ : ℝ} (hLM : L < M) (hδ : 0 < δ) :
    ∃ (m : ℕ) (y : ℕ → ℝ), 0 < m ∧ (∀ k < m, y (k + 1) - y k ≤ δ) ∧
      Set.Icc L M ⊆ ⋃ k ∈ Finset.range m, Set.Icc (y k) (y (k + 1)) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((M - L) / δ)
  set m : ℕ := k₀ + 1
  have hm_real : (0 : ℝ) < m := by positivity
  set step : ℝ := (M - L) / m
  have hstep_pos : 0 < step := div_pos (sub_pos.2 hLM) hm_real
  set y : ℕ → ℝ := fun k ↦ L + (k : ℝ) * step
  refine ⟨m, y, Nat.succ_pos _, fun k _ ↦ ?_, fun u ⟨huL, huM⟩ ↦ ?_⟩
  · rw [show y (k + 1) - y k = step by dsimp [y]; push_cast; ring]
    refine (div_le_iff₀ hm_real).2 ?_
    linarith [(div_lt_iff₀ hδ).1 (lt_trans hk₀ (by dsimp [m]; push_cast; linarith : _ < (m : ℝ)))]
  · by_cases hu_eq : u = M
    · refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self k₀)) ?_
      have hyM : y m = M := by dsimp [y, step]; rw [mul_div_cancel₀ _ hm_real.ne']; ring
      have hyk₀ : y k₀ ≤ M := by
        rw [← hyM]; dsimp [y]; nlinarith [show (k₀ : ℝ) ≤ m by dsimp [m]; push_cast; linarith]
      exact ⟨hu_eq ▸ hyk₀, hu_eq ▸ hyM.ge⟩
    · set k : ℕ := ⌊(u - L) / step⌋₊
      have hk_lt : k < m := (Nat.floor_lt (div_nonneg (sub_nonneg.2 huL) hstep_pos.le)).2 <| by
        dsimp [step]; rw [div_div_eq_mul_div, div_lt_iff₀ (sub_pos.2 hLM), mul_comm (m : ℝ)]
        exact mul_lt_mul_of_pos_right (sub_lt_sub_right (lt_of_le_of_ne huM hu_eq) L) hm_real
      refine Set.mem_biUnion (Finset.mem_range.2 hk_lt) ⟨?_, ?_⟩
      · dsimp [y]; linarith [(le_div_iff₀ hstep_pos).1
          (Nat.floor_le (div_nonneg (sub_nonneg.2 huL) hstep_pos.le))]
      · have hlt_succ : (u - L) / step < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [y]; push_cast; linarith [(div_lt_iff₀ hstep_pos).1 hlt_succ]

/-- Duality identity `varadhanDualOn S I₀ φ = -inf_{x ∈ S} (I₀ x - φ x)` in `EReal`. -/
theorem varadhanDualOn_eq_neg_sInf_image (S : Set X) (I₀ : X → ℝ≥0∞) (φ : X → ℝ) :
    varadhanDualOn S I₀ φ = -sInf ((fun x : X ↦ (I₀ x : EReal) - (φ x : EReal)) '' S) := by
  have hfun : (fun x : X ↦ (φ x : EReal) - (I₀ x : EReal)) =
      Neg.neg ∘ fun x : X ↦ (I₀ x : EReal) - (φ x : EReal) :=
    funext fun x ↦ (EReal.neg_sub_coe (I₀ x : EReal) (φ x)).symm
  rw [varadhanDualOn_eq_sSup_image, neg_sInf_ereal, ← image_comp, hfun]

/-- **Closed-Set Restricted Varadhan Upper Bound** (under closed-set LDP upper bounds). For any
topological space `X` with open sets measurable, if `μ` satisfies the closed-set LDP upper bound
with `I₀`, `limsup (ε i * log (μ i univ)) ≤ 0`, `ε → 0`, `ε > 0` eventually, and continuous `φ`
satisfies `HasVaradhanTailCondition l ε μ φ`, then for every closed subset `F ⊆ X` the restricted
exponential integrals over `F` have scaled logarithmic upper limit at most
`varadhanDualOn F I₀ φ`. -/
theorem varadhan_upper_bound_closed [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} {I₀ : X → ℝ≥0∞}
    (hub : ∀ C : Set X, IsClosed C →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i C)) l ≤ -(↑(sInf (I₀ '' C)) : EReal))
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ)
    {F : Set X} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in F, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      varadhanDualOn F I₀ φ := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  obtain ⟨B, hΛB, hBz⟩ := EReal.exists_between_coe_real hz
  set δ : ℝ := z - B
  have hδ : 0 < δ := sub_pos.2 (EReal.coe_lt_coe_iff.1 hBz)
  set L : ℝ := B - 1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((EReal.tendsto_nhds_bot_iff_real.1 ((hasVaradhanTailCondition_def l ε μ φ).1 htail)) B)
  set M : ℝ := max M₀ (L + 1)
  have hLM : L < M := lt_of_lt_of_le (lt_add_one L) (le_max_right M₀ (L + 1))
  obtain ⟨m, y, hm_pos, hy_mesh, hy_cover⟩ := exists_slab_partition_tilted hLM hδ
  set Fk : ℕ → Set X := fun k ↦ F ∩ {x : X | y k ≤ φ x ∧ φ x ≤ y (k + 1)}
  have hFk_closed : ∀ k, IsClosed (Fk k) := fun k ↦
    hF.inter ((isClosed_le continuous_const hφ).inter (isClosed_le hφ continuous_const))
  have hA0_le : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in F ∩ {x | φ x < L},
        ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤ (z : EReal) := by
    have hle_univ : limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i (F ∩ {x | φ x < L}))) l ≤ 0 :=
      (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono (subset_univ _))) (by exact_mod_cast
            (ε i).val_nonneg))).trans
        hμ_univ
    refine (limsup_setLIntegral_le_add_tilted hε_pos μ
      (hF.measurableSet.inter (isOpen_lt hφ continuous_const).measurableSet) L
      (fun _ hx ↦ le_of_lt hx.2)).trans ((add_le_add_right hle_univ (L : EReal)).trans ?_)
    rw [add_zero, EReal.coe_le_coe_iff]; dsimp [L]; linarith [EReal.coe_lt_coe_iff.1 hBz]
  have hFk_le : ∀ k ∈ Finset.range m, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in Fk k, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      (z : EReal) := fun k hk ↦ by
    have hmesh_k := hy_mesh k (Finset.mem_range.1 hk)
    refine (limsup_setLIntegral_le_add_tilted hε_pos μ (hFk_closed k).measurableSet (y (k + 1))
      (fun _ hx ↦ hx.2.2)).trans ((add_le_add_right (hub (Fk k) (hFk_closed k)) _).trans ?_)
    rcases eq_or_ne (sInf (I₀ '' Fk k)) ∞ with htop | hfin
    · simp [htop]
    · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, sInf (I₀ '' Fk k) = r :=
        ⟨(sInf (I₀ '' Fk k)).toNNReal, (ENNReal.coe_toNNReal hfin).symm⟩
      have h_inf_bound : y (k + 1) - (r : ℝ) ≤ z := by
        by_contra hgt; push Not at hgt
        set η : ℝ := (y (k + 1) - (r : ℝ) - z) / 2
        let r_plus : ℝ≥0 := ⟨(r : ℝ) + η, add_nonneg r.val_nonneg (by dsimp [η]; linarith)⟩
        have hex : ∃ a ∈ I₀ '' Fk k, a < (r_plus : ℝ≥0∞) :=
          sInf_lt_iff.1 (by
            rw [hr, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
            change (r : ℝ) < (r : ℝ) + η; dsimp [η]; linarith)
        obtain ⟨_, ⟨x₂, hx₂Fk, rfl⟩, hx₂_lt⟩ := hex
        obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℝ≥0, I₀ x₂ = r₂ :=
          ⟨(I₀ x₂).toNNReal, (ENNReal.coe_toNNReal (ne_top_of_lt hx₂_lt)).symm⟩
        rw [hr₂, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hx₂_lt
        have hr₂_lt : (r₂ : ℝ) < (r : ℝ) + η := hx₂_lt
        have h1 : (φ x₂ : EReal) - (I₀ x₂ : EReal) < (B : EReal) :=
          lt_of_le_of_lt
            (by rw [varadhanDualOn_eq_sSup_image]; exact le_sSup (mem_image_of_mem _ hx₂Fk.1)) hΛB
        rw [hr₂, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at h1
        dsimp [δ, η] at *; linarith [hx₂Fk.2.1]
      rw [hr, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hcover_F : F ⊆
      (F ∩ {x | φ x < L}) ∪ ((⋃ k ∈ Finset.range m, Fk k) ∪ {x | M ≤ φ x}) := fun x hxF ↦ by
    rcases lt_or_ge (φ x) L with h1 | h1
    · exact Or.inl ⟨hxF, h1⟩
    · rcases lt_or_ge (φ x) M with h2 | h2
      · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hy_cover ⟨h1, h2.le⟩)
        exact Or.inr (Or.inl (mem_biUnion hk ⟨hxF, hyk⟩))
      · exact Or.inr (Or.inr h2)
  have hint_split : ∀ i, ∫⁻ x in F, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
      (∫⁻ x in F ∩ {x | φ x < L}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) +
        ((∑ k ∈ Finset.range m,
          ∫⁻ x in Fk k, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) +
        (∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) := fun i ↦ by
    refine (lintegral_mono_set hcover_F).trans ((lintegral_union_le _ _ _).trans
      (add_le_add_right ((lintegral_union_le _ _ _).trans (add_le_add_left ?_ _)) _))
    have hbiUnion : ∀ (s : Finset ℕ),
        ∫⁻ x in ⋃ k ∈ s, Fk k, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
          ∑ k ∈ s, ∫⁻ x in Fk k, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k t hkt ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hkt]
        exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
    exact hbiUnion (Finset.range m)
  refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (hint_split i)) (by exact_mod_cast (ε i).val_nonneg))).trans_eq ?_).trans
    (max_le hA0_le (max_le (Finset.sup_le hFk_le) ((hM₀ M (le_max_left _ _)).le.trans hBz.le)))
  rw [limsup_mul_log_add hε, limsup_mul_log_add hε,
    limsup_mul_log_finset_sum_of_nonempty hε (Finset.nonempty_range_iff.2 hm_pos.ne')]

/-- **Closed-Set Restricted Varadhan Upper Bound.** Under `HasLDP l ε μ I₀`,
`limsup (ε i * log (μ i univ)) ≤ 0`, `ε → 0`, `ε > 0` eventually, continuous `φ`, and
`HasVaradhanTailCondition l ε μ φ`, every closed set `F ⊆ X` satisfies
`limsup (ε i * log ∫⁻ x in F, exp (φ x / ε i) ∂μ i) ≤ varadhanDualOn F I₀ φ`. -/
theorem varadhan_upper_bound_closed_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I₀ : X → ℝ≥0∞}
    (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ)
    {F : Set X} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in F, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      varadhanDualOn F I₀ φ :=
  varadhan_upper_bound_closed hε hε_pos ((hasLDP_iff_sInf_image.1 h).2.2) hμ_univ hφ htail hF

/-- Closed-set restricted Varadhan upper bound in terms of `ldpUnnormalizedTiltedMeasure`. -/
theorem varadhan_upper_bound_closed_unnormalized_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I₀ : X → ℝ≥0∞}
    (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ)
    {F : Set X} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (ldpUnnormalizedTiltedMeasure (ε i) (μ i) φ F)) l ≤
      varadhanDualOn F I₀ φ := by
  simp_rw [ldpUnnormalizedTiltedMeasure_apply _ _ _ hF.measurableSet]
  exact varadhan_upper_bound_closed_of_hasLDP hε hε_pos h hμ_univ hφ htail hF

/-- Specialization of `varadhan_upper_bound_closed_of_hasLDP` to bounded-above potentials. -/
theorem varadhan_upper_bound_closed_of_bddAbove [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I₀ : X → ℝ≥0∞}
    (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (hbdd : BddAbove (Set.range φ))
    {F : Set X} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in F, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      varadhanDualOn F I₀ φ :=
  varadhan_upper_bound_closed_of_hasLDP hε hε_pos h hμ_univ hφ
    (hasVaradhanTailCondition_of_bddAbove hε_pos μ hbdd) hF

/-- Specialization of `varadhan_upper_bound_closed_of_hasLDP` under a superlinear exponential moment
bound (`1 < γ`). -/
theorem varadhan_upper_bound_closed_of_exp_moment [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I₀ : X → ℝ≥0∞}
    (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) {γ : ℝ} (hγ : 1 < γ)
    (hmom : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (γ * φ x / (ε i : ℝ))) ∂μ i)) l < ⊤)
    {F : Set X} (hF : IsClosed F) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in F, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤
      varadhanDualOn F I₀ φ :=
  varadhan_upper_bound_closed_of_hasLDP hε hε_pos h hμ_univ hφ
    (hasVaradhanTailCondition_of_exp_moment hε_pos hφ.measurable hγ hmom) hF

end ClosedUpperBound

/-! ### Ellis's Tilted Large Deviation Principle and Goodness Under Exponential Moments -/

section EllisTiltedLDP

variable {ι X : Type*}

private lemma limsup_mul_log_univ_le_zero_of_eventually_prob [MeasurableSpace X] {l : Filter ι}
    (ε : ι → ℝ≥0) {μ : ι → Measure X} (hμ : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0 := by
  have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) =ᶠ[l]
      fun _ ↦ (0 : EReal) := hμ.mono fun i hi ↦ by simp [@measure_univ _ _ (μ i) hi]
  rw [limsup_congr hEq]
  rcases eq_or_neBot l with rfl | _
  · simp [limsup_eq]
  · simp [limsup_const]

private lemma exists_ne_top_of_eventually_prob [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X} {I₀ : X → ℝ≥0∞}
    (h : HasLDP l ε μ I₀) (hμ : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) :
    ∃ x₀ : X, I₀ x₀ ≠ ∞ := by
  have hub := (hasLDP_iff_sInf_image.1 h).2.2 Set.univ isClosed_univ
  have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) =ᶠ[l]
      fun _ ↦ (0 : EReal) := hμ.mono fun i hi ↦ by simp [@measure_univ _ _ (μ i) hi]
  rw [limsup_congr hEq, limsup_const] at hub
  by_contra hall
  push Not at hall
  have htop : sInf (I₀ '' (Set.univ : Set X)) = ∞ := by
    refine le_antisymm le_top (le_sInf ?_)
    rintro _ ⟨x, -, rfl⟩
    exact (hall x).ge
  rw [htop] at hub
  exact absurd hub (by simp)

/-- Whenever `I₀` is not identically `∞`, `varadhanDual I₀ φ ≠ ⊥`. -/
theorem varadhanDual_ne_bot_of_exists_ne_top {I₀ : X → ℝ≥0∞} (hdom : ∃ x₀ : X, I₀ x₀ ≠ ∞)
    (φ : X → ℝ) :
    varadhanDual I₀ φ ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hdom
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x₀ = r := ⟨(I₀ x₀).toNNReal, (ENNReal.coe_toNNReal hx₀).symm⟩
  have hle : (((φ x₀ - r : ℝ) : EReal)) ≤ varadhanDual I₀ φ := by
    rw [EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real, ← hr, varadhanDual_eq_sSup_range]
    exact le_sSup ⟨x₀, rfl⟩
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)

/-- Under `HasLDP l ε μ I₀` along a nontrivial filter `l` with `limsup (ε i * log (μ i univ)) ≤ 0`
and `HasVaradhanTailCondition l ε μ φ`, `varadhanDual I₀ φ ≠ ⊤`. -/
theorem varadhanDual_ne_top_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    {I₀ : X → ℝ≥0∞} (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ) :
    varadhanDual I₀ φ ≠ ⊤ := by
  have htend := h.tendsto_varadhan hε hε_pos hμ_univ hφ htail
  obtain ⟨M, hM⟩ := (eventually_atTop.1
    ((EReal.tendsto_nhds_bot_iff_real.1 ((hasVaradhanTailCondition_def l ε μ φ).1 htail)) 0))
  have htail_M : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in {x | M ≤ φ x},
        ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤ 0 := by
    simpa using (hM M le_rfl).le
  have hlow_M : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x in {x | φ x < M},
        ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) l ≤ (M : EReal) := by
    have hle_u : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i {x | φ x < M})) l ≤ 0 :=
      (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono (subset_univ _))) (by exact_mod_cast
            (ε i).val_nonneg))).trans
        hμ_univ
    exact (limsup_setLIntegral_le_add_tilted hε_pos μ
      (isOpen_lt hφ continuous_const).measurableSet M (fun _ hx ↦ le_of_lt hx)).trans
      (by simpa using add_le_add_right hle_u (M : EReal))
  have hsplit : ∀ i, ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i ≤
      (∫⁻ x in {x | φ x < M}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i) +
        ∫⁻ x in {x | M ≤ φ x}, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i := fun i ↦ by
    rw [← setLIntegral_univ]
    have huniv : (Set.univ : Set X) = {x | φ x < M} ∪ {x | M ≤ φ x} := by
      ext x; simp [lt_or_ge (φ x) M]
    rw [huniv]
    exact lintegral_union_le _ _ _
  have hup : varadhanDual I₀ φ ≤ max (M : EReal) 0 := by
    rw [← htend.limsup_eq]
    refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (hsplit i)) (by exact_mod_cast (ε i).val_nonneg))).trans_eq
      (limsup_mul_log_add hε _ _)).trans (max_le_max hlow_M htail_M)
  exact ne_top_of_lt (lt_of_le_of_lt hup (max_lt (EReal.coe_lt_top M) EReal.zero_lt_top))

/-- Finiteness (`≠ ⊥` and `≠ ⊤`) of `varadhanDual I₀ φ` under `HasLDP`, tail condition, and proper
domain `∃ x₀, I₀ x₀ ≠ ∞`. -/
theorem varadhanDual_ne_bot_ne_top_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    {I₀ : X → ℝ≥0∞} (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ)
    (hdom : ∃ x₀ : X, I₀ x₀ ≠ ∞) :
    varadhanDual I₀ φ ≠ ⊥ ∧ varadhanDual I₀ φ ≠ ⊤ :=
  ⟨varadhanDual_ne_bot_of_exists_ne_top hdom φ,
    varadhanDual_ne_top_of_hasLDP hε hε_pos h hμ_univ hφ htail⟩

/-- Convergence of the scaled logarithmic partition function `ε i * log Z_i(φ)` to
`varadhanDual I₀ φ`. -/
theorem tendsto_ldpTiltedPartitionFun_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    {I₀ : X → ℝ≥0∞} (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ) :
    Tendsto (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ldpTiltedPartitionFun (ε i) (μ i) φ)) l
      (𝓝 (varadhanDual I₀ φ)) := by
  simp_rw [ldpTiltedPartitionFun_def]
  exact h.tendsto_varadhan hε hε_pos hμ_univ hφ htail

/-- Under `HasLDP`, `HasVaradhanTailCondition`, and `∃ x₀, I₀ x₀ ≠ ∞`, the partition function
`ldpTiltedPartitionFun (ε i) (μ i) φ` is eventually nonzero and finite along `l`. -/
theorem eventually_ldpTiltedPartitionFun_ne_zero_ne_top_of_hasLDP [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    {I₀ : X → ℝ≥0∞} (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ)
    (hdom : ∃ x₀ : X, I₀ x₀ ≠ ∞) :
    ∀ᶠ i in l, ldpTiltedPartitionFun (ε i) (μ i) φ ≠ 0 ∧
      ldpTiltedPartitionFun (ε i) (μ i) φ ≠ ∞ := by
  obtain ⟨hbot, htop⟩ := varadhanDual_ne_bot_ne_top_of_hasLDP hε hε_pos h hμ_univ hφ htail hdom
  have htend := tendsto_ldpTiltedPartitionFun_of_hasLDP hε hε_pos h hμ_univ hφ htail
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, varadhanDual I₀ φ = Λ :=
    ⟨(varadhanDual I₀ φ).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [hΛ] at htend
  have hlo : ∀ᶠ i in l, (((Λ - 1 : ℝ) : EReal)) <
      ((ε i : ℝ) : EReal) * ENNReal.log (ldpTiltedPartitionFun (ε i) (μ i) φ) :=
    (tendsto_order.1 htend).1 _ (EReal.coe_lt_coe_iff.2 (by linarith))
  have hhi : ∀ᶠ i in l,
      ((ε i : ℝ) : EReal) * ENNReal.log (ldpTiltedPartitionFun (ε i) (μ i) φ) <
      (((Λ + 1 : ℝ) : EReal)) :=
    (tendsto_order.1 htend).2 _ (EReal.coe_lt_coe_iff.2 (by linarith))
  filter_upwards [hε_pos, hlo, hhi] with i hi_pos hi_lo hi_hi
  refine ⟨fun h0 ↦ ?_, fun hinf ↦ ?_⟩
  · rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi_pos))]
      at hi_lo
    exact not_lt_bot hi_lo
  · rw [hinf, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (NNReal.coe_pos.2 hi_pos)] at hi_hi
    exact not_top_lt hi_hi

private lemma integrable_exp_div_of_partitionFun_ne_top [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {e : ℝ≥0} {μ : Measure X} {φ : X → ℝ} (hφ : Continuous φ)
    (hZtop : ldpTiltedPartitionFun e μ φ ≠ ∞) :
    Integrable (fun x ↦ Real.exp (φ x / (e : ℝ))) μ := by
  refine ⟨(Real.continuous_exp.comp (hφ.div_const _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact lt_top_iff_ne_top.2 hZtop

/-- Under `HasLDP`, `HasVaradhanTailCondition`, and `∃ x₀, I₀ x₀ ≠ ∞`, the exponentially tilted
measures `(μ i).tilted (fun x ↦ φ x / ε i)` are eventually probability measures along `l`. -/
theorem eventually_isProbabilityMeasure_tilted_of_hasLDP [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    {I₀ : X → ℝ≥0∞} (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ)
    (hdom : ∃ x₀ : X, I₀ x₀ ≠ ∞) :
    ∀ᶠ i in l, IsProbabilityMeasure ((μ i).tilted fun x ↦ φ x / (ε i : ℝ)) := by
  have hZ :=
    eventually_ldpTiltedPartitionFun_ne_zero_ne_top_of_hasLDP hε hε_pos h hμ_univ hφ htail hdom
  filter_upwards [hZ] with i hi
  have : NeZero (μ i) := ⟨fun h0 ↦ hi.1 (by simp [h0])⟩
  exact isProbabilityMeasure_tilted (integrable_exp_div_of_partitionFun_ne_top hφ hi.2)

/-- **Ellis's Tilted Large Deviation Principle (general total-mass bound).** If `μ` satisfies
`HasLDP l ε μ I₀` along a nontrivial filter `l` with `ε → 0`, `ε > 0` eventually,
`limsup (ε i * log (μ i univ)) ≤ 0`, continuous `φ` satisfying `HasVaradhanTailCondition l ε μ φ`,
and `∃ x₀, I₀ x₀ ≠ ∞`, then `(μ i).tilted (fun x ↦ φ x / ε i)` satisfies `HasLDP` with rate
`ldpTiltedRate I₀ φ`. -/
theorem hasLDP_tilted_of_univ_le [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    {I₀ : X → ℝ≥0∞} (h : HasLDP l ε μ I₀)
    (hμ_univ : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) l ≤ 0)
    {φ : X → ℝ} (hφ : Continuous φ) (htail : HasVaradhanTailCondition l ε μ φ)
    (hdom : ∃ x₀ : X, I₀ x₀ ≠ ∞) :
    HasLDP l ε (fun i ↦ (μ i).tilted fun x ↦ φ x / (ε i : ℝ)) (ldpTiltedRate I₀ φ) := by
  obtain ⟨hbot, htop⟩ := varadhanDual_ne_bot_ne_top_of_hasLDP hε hε_pos h hμ_univ hφ htail hdom
  have htend := tendsto_ldpTiltedPartitionFun_of_hasLDP hε hε_pos h hμ_univ hφ htail
  have hZ :=
    eventually_ldpTiltedPartitionFun_ne_zero_ne_top_of_hasLDP hε hε_pos h hμ_univ hφ htail hdom
  have htend_neg : Tendsto (fun i ↦ -(((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i))) l
      (𝓝 (-varadhanDual I₀ φ)) := by
    simpa only [ldpTiltedPartitionFun_def] using htend.neg
  have hneg_ne_top : -varadhanDual I₀ φ ≠ ⊤ := by simp [hbot]
  have hneg_ne_bot : -varadhanDual I₀ φ ≠ ⊥ := by simp [htop]
  have hmeas_decomp : ∀ A : Set X,
      (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log ((μ i).tilted (fun x ↦ φ x / (ε i : ℝ)) A)) =ᶠ[l]
        (fun i ↦ ((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x in A, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i)) +
        (fun i ↦ -(((ε i : ℝ) : EReal) *
          ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε i : ℝ))) ∂μ i))) := by
    intro A
    filter_upwards [hZ] with i hi
    have hint := integrable_exp_div_of_partitionFun_ne_top hφ hi.2
    have : SigmaFinite (μ i) := Measure.sigmaFinite_of_integrable_exp hint
    dsimp only [Pi.add_apply]
    rw [TauCeti.tilted_apply_eq_div hint, div_eq_mul_inv (G := ℝ≥0∞), ENNReal.log_mul_add,
      ENNReal.log_inv,
      EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast (ε i).coe_nonneg)
        (EReal.coe_ne_top _), mul_neg]
  rw [hasLDP_iff_sInf_image]
  refine ⟨lowerSemicontinuous_ldpTiltedRate h.lowerSemicontinuous hφ,
    fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [neg_coe_sInf_image_ldpTiltedRate hbot htop G, liminf_congr (hmeas_decomp G),
      EReal.liminf_add_of_right_tendsto htend_neg (Or.inr hneg_ne_top) (Or.inr hneg_ne_bot),
      sub_eq_add_neg]
    exact add_le_add_left (h.varadhan_lower_bound_open hε_pos hG hφ.lowerSemicontinuous) _
  · rw [neg_coe_sInf_image_ldpTiltedRate hbot htop F, limsup_congr (hmeas_decomp F),
      EReal.limsup_add_of_right_tendsto htend_neg (Or.inr hneg_ne_top) (Or.inr hneg_ne_bot),
      sub_eq_add_neg]
    exact add_le_add_left (varadhan_upper_bound_closed_of_hasLDP hε hε_pos h hμ_univ hφ htail hF) _

/-- **Ellis's Tilted Large Deviation Principle for Probability Measures.** If `μ` satisfies
`HasLDP l ε μ I₀` along a nontrivial filter `l` with `ε → 0`, `ε > 0` eventually, `μ i` eventually
probability measures, and continuous `φ` satisfying `HasVaradhanTailCondition l ε μ φ`, then
`varadhanDual I₀ φ` is finite, the scaled log-partition functions converge to `varadhanDual I₀ φ`,
the tilted measures `(μ i).tilted (fun x ↦ φ x / ε i)` are eventually probability measures, and
they satisfy `HasLDP` with rate `ldpTiltedRate I₀ φ`. -/
theorem hasLDP_tilted_of_tail [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X}
    (hμ_prob : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) {I₀ : X → ℝ≥0∞}
    (h : HasLDP l ε μ I₀) {φ : X → ℝ} (hφ : Continuous φ)
    (htail : HasVaradhanTailCondition l ε μ φ) :
    (varadhanDual I₀ φ ≠ ⊥ ∧ varadhanDual I₀ φ ≠ ⊤) ∧
      Tendsto (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ldpTiltedPartitionFun (ε i) (μ i) φ)) l
        (𝓝 (varadhanDual I₀ φ)) ∧
      (∀ᶠ i in l, IsProbabilityMeasure ((μ i).tilted fun x ↦ φ x / (ε i : ℝ))) ∧
      HasLDP l ε (fun i ↦ (μ i).tilted fun x ↦ φ x / (ε i : ℝ)) (ldpTiltedRate I₀ φ) := by
  have hμ_univ := limsup_mul_log_univ_le_zero_of_eventually_prob ε hμ_prob
  have hdom := exists_ne_top_of_eventually_prob h hμ_prob
  exact ⟨varadhanDual_ne_bot_ne_top_of_hasLDP hε hε_pos h hμ_univ hφ htail hdom,
    tendsto_ldpTiltedPartitionFun_of_hasLDP hε hε_pos h hμ_univ hφ htail,
    eventually_isProbabilityMeasure_tilted_of_hasLDP hε hε_pos h hμ_univ hφ htail hdom,
    hasLDP_tilted_of_univ_le hε hε_pos h hμ_univ hφ htail hdom⟩

/-- Specialization of Ellis's Tilted LDP to bounded-above continuous potentials on probability
measures. -/
theorem hasLDP_tilted_of_bddAbove [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I₀ : X → ℝ≥0∞}
    (h : HasLDP l ε μ I₀) {φ : X → ℝ} (hφ : Continuous φ)
    (hbdd : BddAbove (Set.range φ)) :
    HasLDP l ε (fun i ↦ (μ i).tilted fun x ↦ φ x / (ε i : ℝ)) (ldpTiltedRate I₀ φ) :=
  (hasLDP_tilted_of_tail hε hε_pos (Eventually.of_forall fun _ ↦ inferInstance) h hφ
    (hasVaradhanTailCondition_of_bddAbove hε_pos μ hbdd)).2.2.2

/-- **Goodness of `ldpTiltedRate` for bounded-above continuous potentials.** If `I₀` is a good rate
function, `φ : X → ℝ` is continuous and bounded above, and `varadhanDual I₀ φ` is finite, then
`ldpTiltedRate I₀ φ` is a good rate function on `X`. -/
theorem isGoodRateFunction_ldpTiltedRate_of_bddAbove [TopologicalSpace X] {I₀ : X → ℝ≥0∞}
    (hI₀ : IsGoodRateFunction I₀) {φ : X → ℝ} (hφ : Continuous φ)
    (hbdd : BddAbove (Set.range φ)) (htop : varadhanDual I₀ φ ≠ ⊤)
    (hbot : varadhanDual I₀ φ ≠ ⊥) :
    IsGoodRateFunction (ldpTiltedRate I₀ φ) := by
  have hlsc := lowerSemicontinuous_ldpTiltedRate hI₀.lowerSemicontinuous hφ
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, varadhanDual I₀ φ = Λ :=
    ⟨(varadhanDual I₀ φ).toReal, (EReal.coe_toReal htop hbot).symm⟩
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨hlsc, fun α hα ↦ ?_⟩
  lift α to ℝ≥0 using hα
  let β : ℝ≥0∞ := (α : ℝ≥0∞) + ENNReal.ofReal (M - Λ)
  have hβ_ne_top : β ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩
  refine (hI₀.isCompact_sublevel β hβ_ne_top).of_isClosed_subset
    (hlsc.isClosed_preimage (α : ℝ≥0∞)) fun x hx ↦ ?_
  have hxI : I₀ x ≠ ∞ := fun htop_x ↦ by
    rw [mem_ofPred_eq, ldpTiltedRate_of_eq_top φ htop_x] at hx
    exact ENNReal.coe_ne_top (top_le_iff.1 hx)
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, I₀ x = s := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hxI).symm⟩
  have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.2 hx
  rw [coe_ldpTiltedRate hbot x, hΛ, hs, EReal.coe_nnreal_eq_coe_real,
    EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcoe
  have hFx : φ x ≤ M := hM (mem_range_self x)
  change I₀ x ≤ β
  rw [hs, ← ENNReal.ofReal_coe_nnreal]
  dsimp only [β]
  rw [← ENNReal.ofReal_coe_nnreal]
  rcases le_total 0 (M - Λ) with hnonneg | hnonpos
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
      (ENNReal.ofReal_add (NNReal.coe_nonneg α) hnonneg).le
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans le_self_add

/-- **Goodness of `ldpTiltedRate` Under Superlinear Exponential Moments.** If `μ` satisfies
`HasLDP l ε μ I₀` with a good rate function `I₀` along a nontrivial filter `l` with `ε > 0`
eventually, `φ : X → ℝ` is continuous, and for some `γ > 1` the scaled logarithmic `γ`-exponential
moment has `limsup < ⊤`, then `ldpTiltedRate I₀ φ` is a good rate function on `X`. -/
theorem isGoodRateFunction_ldpTiltedRate_of_exp_moment [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {μ : ι → Measure X} {I₀ : X → ℝ≥0∞}
    (h : HasLDP l ε μ I₀) (hI₀ : IsGoodRateFunction I₀) {φ : X → ℝ} (hφ : Continuous φ)
    (hmom : ∃ γ : ℝ, 1 < γ ∧ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ((γ * φ x) / (ε i : ℝ))) ∂μ i)) l < ⊤) :
    IsGoodRateFunction (ldpTiltedRate I₀ φ) := by
  obtain ⟨γ, hγ, hlim_top⟩ := hmom
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < 1 - 1 / γ := by
    rw [sub_pos, div_lt_one hγ_pos]; exact hγ
  obtain ⟨C, hlim_C, _⟩ := EReal.exists_between_coe_real hlim_top
  have hdual_γ : varadhanDual I₀ (fun x ↦ γ * φ x) ≤ (C : EReal) :=
    (h.varadhan_lower_bound hε_pos (continuous_const.mul hφ).lowerSemicontinuous).trans
      (le_trans liminf_le_limsup hlim_C.le)
  have hpt_bound : ∀ (x : X) (r : ℝ≥0), I₀ x = r → γ * φ x - (r : ℝ) ≤ C := by
    intro x r hr
    have hle : (((γ * φ x - r : ℝ) : EReal)) ≤ varadhanDual I₀ (fun y ↦ γ * φ y) := by
      rw [EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real, ← hr, varadhanDual_eq_sSup_range]
      exact le_sSup ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.1 (hle.trans hdual_γ)
  have hdual_lt_top : varadhanDual I₀ φ ≠ ⊤ := by
    have hle : varadhanDual I₀ φ ≤ (((C / γ : ℝ) : EReal)) := by
      rw [varadhanDual_eq_sSup_range]
      refine sSup_le ?_
      rintro _ ⟨x, rfl⟩
      by_cases hxI : I₀ x = ∞
      · simp [hxI]
      · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hxI).symm⟩
        have hb := hpt_bound x r hr
        dsimp only
        rw [hr, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_le_coe_iff,
          le_div_iff₀ hγ_pos]
        have hr_nn : (0 : ℝ) ≤ r := r.val_nonneg
        nlinarith
    exact ne_top_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top _))
  refine ⟨lowerSemicontinuous_ldpTiltedRate hI₀.lowerSemicontinuous hφ, fun α hα ↦ ?_⟩
  rcases eq_or_ne (varadhanDual I₀ φ) ⊥ with hbot | hbot
  · have hempty : {x : X | ldpTiltedRate I₀ φ x ≤ α} = ∅ := by
      ext x; simp [ldpTiltedRate_eq_top_of_varadhanDual_eq_bot hbot, hα]
    rw [hempty]
    exact isCompact_empty
  · lift α to ℝ≥0 using hα with a
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, varadhanDual I₀ φ = Λ :=
      ⟨(varadhanDual I₀ φ).toReal, (EReal.coe_toReal hdual_lt_top hbot).symm⟩
    set R : ℝ := ((a : ℝ) - Λ + C / γ) / (1 - 1 / γ)
    refine (hI₀.isCompact_sublevel (ENNReal.ofReal R) ENNReal.ofReal_ne_top).of_isClosed_subset
      ((lowerSemicontinuous_ldpTiltedRate hI₀.lowerSemicontinuous hφ).isClosed_preimage _)
      fun x hx ↦ ?_
    have hxI : I₀ x ≠ ∞ := fun htop_x ↦ by
      rw [mem_ofPred_eq, ldpTiltedRate_of_eq_top φ htop_x] at hx
      exact ENNReal.coe_ne_top (top_le_iff.1 hx)
    have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.2 hx
    rw [coe_ldpTiltedRate hbot x, hΛ, EReal.coe_nnreal_eq_coe_real] at hcoe
    obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, I₀ x = r := ⟨(I₀ x).toNNReal, (ENNReal.coe_toNNReal hxI).symm⟩
    rw [hr, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hcoe
    have hb := hpt_bound x r hr
    have hφ_le : φ x ≤ ((r : ℝ) + C) / γ := (le_div_iff₀ hγ_pos).2 (by linarith)
    have hr_le : (r : ℝ) ≤ R := by
      rw [le_div_iff₀ hγ1]
      have hcalc : (r : ℝ) * (1 - 1 / γ) = (r : ℝ) - (r : ℝ) / γ := by ring
      have hdiv : ((r : ℝ) + C) / γ = (r : ℝ) / γ + C / γ := add_div _ _ _
      linarith
    rw [mem_ofPred_eq, hr, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hr_le

/-- Combined Ellis Tilted LDP and goodness under superlinear exponential moments (`1 < γ`). -/
theorem hasLDP_tilted_of_exp_moment [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} (hμ_prob : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    {I₀ : X → ℝ≥0∞} (h : HasLDP l ε μ I₀) (hI₀ : IsGoodRateFunction I₀)
    {φ : X → ℝ} (hφ : Continuous φ)
    (hmom : ∃ γ : ℝ, 1 < γ ∧ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp ((γ * φ x) / (ε i : ℝ))) ∂μ i)) l < ⊤) :
    (varadhanDual I₀ φ ≠ ⊥ ∧ varadhanDual I₀ φ ≠ ⊤) ∧
      Tendsto (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ldpTiltedPartitionFun (ε i) (μ i) φ)) l
        (𝓝 (varadhanDual I₀ φ)) ∧
      (∀ᶠ i in l, IsProbabilityMeasure ((μ i).tilted fun x ↦ φ x / (ε i : ℝ))) ∧
      HasLDP l ε (fun i ↦ (μ i).tilted fun x ↦ φ x / (ε i : ℝ)) (ldpTiltedRate I₀ φ) ∧
      IsGoodRateFunction (ldpTiltedRate I₀ φ) := by
  obtain ⟨γ, hγ, hlim_top⟩ := hmom
  have htail := hasVaradhanTailCondition_of_exp_moment hε_pos hφ.measurable hγ hlim_top
  obtain ⟨hfin, htend, hprob, hldp⟩ := hasLDP_tilted_of_tail hε hε_pos hμ_prob h hφ htail
  exact ⟨hfin, htend, hprob, hldp,
    isGoodRateFunction_ldpTiltedRate_of_exp_moment hε_pos h hI₀ hφ ⟨γ, hγ, hlim_top⟩⟩

end EllisTiltedLDP

/-! ### Sharpness Counterexample and Non-Vacuity Witness on `ℝ` -/

section Witnesses

/-- `x ↦ ENNReal.ofReal |x|` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_ofReal_abs_real :
    IsGoodRateFunction (fun x : ℝ ↦ ENNReal.ofReal |x|) where
  lowerSemicontinuous := (ENNReal.continuous_ofReal.comp continuous_abs).lowerSemicontinuous
  isCompact_sublevel α hα := by
    lift α to ℝ≥0 using hα with a
    have hsub : {x : ℝ | ENNReal.ofReal |x| ≤ (a : ℝ≥0∞)} = Metric.closedBall (0 : ℝ) (a : ℝ) := by
      ext x
      simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal_iff a.val_nonneg
    rw [hsub]
    exact isCompact_closedBall (0 : ℝ) (a : ℝ)

/-- On `ℝ`, the Varadhan dual of `φ(x) = |x|` against `I₀(x) = ENNReal.ofReal |x|` is `0`. -/
@[simp]
theorem varadhanDual_ofReal_abs_abs_real :
    varadhanDual (fun x : ℝ ↦ ENNReal.ofReal |x|) (fun x : ℝ ↦ |x|) = 0 := by
  rw [varadhanDual_eq_sSup_range]
  have hpt : (fun x : ℝ ↦ ((|x| : ℝ) : EReal) - (ENNReal.ofReal |x| : EReal)) = fun _ ↦ 0 := by
    ext x
    rw [EReal.coe_ennreal_ofReal, max_eq_left (abs_nonneg x), ← EReal.coe_sub, sub_self,
      EReal.coe_zero]
  rw [hpt, Set.range_const, sSup_singleton]

/-- On `ℝ`, tilting `I₀(x) = ENNReal.ofReal |x|` by `φ(x) = |x|` produces the identically zero
rate function `fun _ ↦ 0`. -/
@[simp]
theorem ldpTiltedRate_ofReal_abs_abs_real :
    ldpTiltedRate (fun x : ℝ ↦ ENNReal.ofReal |x|) (fun x : ℝ ↦ |x|) = fun _ ↦ 0 := by
  ext x
  rw [ldpTiltedRate_of_ne_top (I₀ := fun y : ℝ ↦ ENNReal.ofReal |y|) (fun y : ℝ ↦ |y|)
      ENNReal.ofReal_ne_top,
    varadhanDual_ofReal_abs_abs_real, add_zero, EReal.coe_ennreal_ofReal,
    max_eq_left (abs_nonneg x), ← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.toENNReal_zero]

/-- **Sharpness of Superlinear Exponential Moments for Goodness.** On `ℝ`,
`I₀(x) = ENNReal.ofReal |x|` is a good rate function, `φ(x) = |x|` is continuous, and
`varadhanDual I₀ φ = 0` is finite, yet `ldpTiltedRate I₀ φ` fails to be a good rate function
because its `0`-sublevel set is all of `ℝ`. -/
theorem not_isGoodRateFunction_ldpTiltedRate_ofReal_abs_abs_real :
    IsGoodRateFunction (fun x : ℝ ↦ ENNReal.ofReal |x|) ∧
      Continuous (fun x : ℝ ↦ |x|) ∧
      varadhanDual (fun x : ℝ ↦ ENNReal.ofReal |x|) (fun x : ℝ ↦ |x|) = 0 ∧
      ¬ IsGoodRateFunction
          (ldpTiltedRate (fun x : ℝ ↦ ENNReal.ofReal |x|) (fun x : ℝ ↦ |x|)) := by
  refine ⟨isGoodRateFunction_ofReal_abs_real, continuous_abs, varadhanDual_ofReal_abs_abs_real,
    fun hgood ↦ ?_⟩
  have hcpt : IsCompact {x : ℝ |
      ldpTiltedRate (fun y : ℝ ↦ ENNReal.ofReal |y|) (fun y : ℝ ↦ |y|) x ≤ 0} :=
    hgood.isCompact_sublevel 0 (by simp)
  rw [ldpTiltedRate_ofReal_abs_abs_real] at hcpt
  have huniv : {x : ℝ | (0 : ℝ≥0∞) ≤ 0} = Set.univ := by simp
  rw [huniv] at hcpt
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall (0 : ℝ)
  have hmem : |R| + 1 ∈ Metric.closedBall (0 : ℝ) R := hR (mem_univ _)
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  linarith [abs_nonneg R, le_abs_self R, le_abs_self (|R| + 1)]

/-- **Nontrivial two-state exponential-scale witness measure on `ℝ`.** At step `n`, place mass
`1 - exp(-(n + 1)) / 2` at `0` and mass `exp(-(n + 1)) / 2` at `1`. -/
@[expose] noncomputable def tiltedWitnessMeasure (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1)) / 2) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)) / 2) • Measure.dirac (1 : ℝ)

/-- Each `tiltedWitnessMeasure n` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTiltedWitnessMeasure (n : ℕ) :
    IsProbabilityMeasure (tiltedWitnessMeasure n) where
  measure_univ := by
    simp only [tiltedWitnessMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hle : Real.exp (-((n : ℝ) + 1)) / 2 ≤ 1 := by
      have h1 : Real.exp (-((n : ℝ) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      linarith
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hle) (by positivity), sub_add_cancel,
      ENNReal.ofReal_one]

/-- Base rate function on `ℝ` for `tiltedWitnessMeasure`: `0` at `0`, `1` at `1`, and `∞`
elsewhere. -/
@[expose] noncomputable def tiltedWitnessBaseRate (x : ℝ) : ℝ≥0∞ :=
  if x = 0 then 0 else if x = 1 then 1 else ∞

/-- `tiltedWitnessBaseRate` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_tiltedWitnessBaseRate :
    IsGoodRateFunction tiltedWitnessBaseRate := by
  have hfin : ({0, 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)
  have hsub : ∀ {α : ℝ≥0∞}, α ≠ ∞ → {x : ℝ | tiltedWitnessBaseRate x ≤ α} ⊆ {0, 1} := by
    intro α hα x hx
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    simp [tiltedWitnessBaseRate, hnot.1, hnot.2, hα] at hx
  have hlsc : LowerSemicontinuous tiltedWitnessBaseRate := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro α
    rcases eq_or_ne α ∞ with rfl | hα
    · simp
    · exact (hfin.subset (hsub hα)).isClosed
  exact ⟨hlsc, fun α hα ↦ hfin.isCompact.of_isClosed_subset (hlsc.isClosed_preimage α) (hsub hα)⟩

private lemma tendsto_speed_nat_log_const (c : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (p * Real.exp (c * ((n : ℝ) + 1))))) atTop
      (𝓝 (c : EReal)) := by
  have hreal : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      (Real.log p + c * ((n : ℝ) + 1))) atTop (𝓝 c) := by
    have hEq : (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        (Real.log p + c * ((n : ℝ) + 1))) =
        fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * Real.log p + c := by
      ext n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [NNReal.coe_inv]; push_cast; field_simp
    rw [hEq]
    have h0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * Real.log p)
        atTop (𝓝 0) := by
      simpa [one_div] using
        (NNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))).mul_const
          (Real.log p)
    simpa using h0.add_const c
  refine (EReal.tendsto_coe.2 hreal).congr fun n ↦ ?_
  rw [ENNReal.log_ofReal_of_pos (mul_pos hp (Real.exp_pos _)),
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, EReal.coe_mul]

private lemma sInf_tiltedWitnessBaseRate_of_zero_mem {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) :
    sInf (tiltedWitnessBaseRate '' S) = 0 :=
  le_antisymm (sInf_le ⟨0, h0, by simp [tiltedWitnessBaseRate]⟩) bot_le

private lemma sInf_tiltedWitnessBaseRate_of_one_mem {S : Set ℝ} (h0 : (0 : ℝ) ∉ S)
    (h1 : (1 : ℝ) ∈ S) :
    sInf (tiltedWitnessBaseRate '' S) = 1 := by
  refine le_antisymm (sInf_le ⟨1, h1, by simp [tiltedWitnessBaseRate]⟩) (le_sInf ?_)
  rintro _ ⟨x, hxS, rfl⟩
  have hx0 : x ≠ 0 := fun hEq ↦ h0 (hEq ▸ hxS)
  by_cases hx1 : x = 1 <;> simp [tiltedWitnessBaseRate, hx0, hx1]

private lemma sInf_tiltedWitnessBaseRate_of_notMem {S : Set ℝ} (h0 : (0 : ℝ) ∉ S)
    (h1 : (1 : ℝ) ∉ S) :
    sInf (tiltedWitnessBaseRate '' S) = ∞ := by
  refine le_antisymm le_top (le_sInf ?_)
  rintro _ ⟨x, hxS, rfl⟩
  simp [tiltedWitnessBaseRate, show x ≠ 0 from fun hEq ↦ h0 (hEq ▸ hxS),
    show x ≠ 1 from fun hEq ↦ h1 (hEq ▸ hxS)]

/-- `tiltedWitnessMeasure` satisfies `HasLDP` on `ℝ` at speed `((n + 1 : ℝ≥0))⁻¹` with the two-point
good rate function `tiltedWitnessBaseRate`. -/
theorem hasLDP_tiltedWitnessMeasure :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) tiltedWitnessMeasure tiltedWitnessBaseRate := by
  rw [hasLDP_iff_sInf_image]
  have hw0_lim : Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1)) / 2))) atTop (𝓝 0) := by
    have hpos : ∀ n : ℕ, 0 < 1 - Real.exp (-((n : ℝ) + 1)) / 2 := fun n ↦ by
      have h1 : Real.exp (-((n : ℝ) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      linarith
    have hge : ∀ n : ℕ, (1 : ℝ) / 2 ≤ 1 - Real.exp (-((n : ℝ) + 1)) / 2 := fun n ↦ by
      have h1 : Real.exp (-((n : ℝ) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      linarith
    have hmul0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        |Real.log (1 / 2)|) atTop (𝓝 0) := by
      simpa [one_div] using
        (NNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))).mul_const
          |Real.log (1 / 2)|
    have hreal : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        Real.log (1 - Real.exp (-((n : ℝ) + 1)) / 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hmul0
      rw [norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
      have hln : Real.log (1 - Real.exp (-((n : ℝ) + 1)) / 2) ≤ 0 :=
        Real.log_nonpos (hpos n).le (by linarith [Real.exp_pos (-((n : ℝ) + 1))])
      have hlg := Real.log_le_log (by norm_num) (hge n)
      rw [Real.norm_eq_abs, abs_of_nonpos hln, abs_of_nonpos (hlg.trans hln)]; linarith
    have ht_ereal : Tendsto (fun n : ℕ ↦ ((((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        Real.log (1 - Real.exp (-((n : ℝ) + 1)) / 2) : ℝ) : EReal)) atTop (𝓝 0) := by
      rw [← EReal.coe_zero]
      exact EReal.tendsto_coe.2 hreal
    exact ht_ereal.congr fun n ↦ by rw [ENNReal.log_ofReal_of_pos (hpos n), EReal.coe_mul]
  have hw1_lim : Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)) / 2))) atTop
      (𝓝 ((-1 : ℝ) : EReal)) := by
    refine (tendsto_speed_nat_log_const (-1) (p := 1 / 2) (by norm_num)).congr fun n ↦ ?_
    have harg : (1 / 2 : ℝ) * Real.exp (-1 * ((n : ℝ) + 1)) =
        Real.exp (-((n : ℝ) + 1)) / 2 := by
      have hexp : (-1 : ℝ) * ((n : ℝ) + 1) = -((n : ℝ) + 1) := by ring
      rw [hexp]; ring
    rw [harg]
  refine ⟨isGoodRateFunction_tiltedWitnessBaseRate.lowerSemicontinuous, fun G hG ↦ ?_,
    fun F hF ↦ ?_⟩
  · by_cases h0 : (0 : ℝ) ∈ G
    · rw [sInf_tiltedWitnessBaseRate_of_zero_mem h0]
      have hle0 : -((0 : ℝ≥0∞) : EReal) ≤ liminf (fun n : ℕ ↦
          (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1)) / 2))) atTop := by
        rw [EReal.coe_ennreal_zero, neg_zero]
        exact hw0_lim.liminf_eq.symm.le
      refine hle0.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
      have hm : ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1)) / 2) ≤ tiltedWitnessMeasure n G := by
        simp only [tiltedWitnessMeasure, add_apply, smul_apply,
          Measure.dirac_apply' _ hG.measurableSet, Set.indicator_of_mem h0, Pi.one_apply,
          smul_eq_mul, mul_one]
        exact le_self_add
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hm)
        (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
    · by_cases h1 : (1 : ℝ) ∈ G
      · rw [sInf_tiltedWitnessBaseRate_of_one_mem h0 h1]
        have hle1 : -((1 : ℝ≥0∞) : EReal) ≤ liminf (fun n : ℕ ↦
            (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
              ENNReal.log (ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)) / 2))) atTop := by
          rw [EReal.coe_ennreal_one, ← EReal.coe_one, ← EReal.coe_neg]
          exact hw1_lim.liminf_eq.symm.le
        refine hle1.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
        have hm : ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)) / 2) ≤ tiltedWitnessMeasure n G := by
          simp only [tiltedWitnessMeasure, add_apply, smul_apply,
            Measure.dirac_apply' _ hG.measurableSet, Set.indicator_of_mem h1, Pi.one_apply,
            smul_eq_mul, mul_one]
          exact le_add_self
        exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hm)
          (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
      · simp [sInf_tiltedWitnessBaseRate_of_notMem h0 h1]
  · by_cases h0 : (0 : ℝ) ∈ F
    · rw [sInf_tiltedWitnessBaseRate_of_zero_mem h0]
      have hle : ∀ n : ℕ, (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (tiltedWitnessMeasure n F) ≤ 0 := fun n ↦
        mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (NNReal.coe_nonneg _))
          (ENNReal.log_le_zero_iff.2 prob_le_one)
      simpa using (limsup_le_limsup (Eventually.of_forall hle)).trans_eq (limsup_const 0)
    · by_cases h1 : (1 : ℝ) ∈ F
      · rw [sInf_tiltedWitnessBaseRate_of_one_mem h0 h1]
        have hEq : (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log (tiltedWitnessMeasure n F)) =
            fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
              ENNReal.log (ENNReal.ofReal (Real.exp (-((n : ℝ) + 1)) / 2)) := by
          ext n
          simp [tiltedWitnessMeasure, Measure.dirac_apply' _ hF.measurableSet, h0, h1]
        rw [hEq, hw1_lim.limsup_eq]
        simp
      · rw [sInf_tiltedWitnessBaseRate_of_notMem h0 h1]
        have hEq : (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log (tiltedWitnessMeasure n F)) = fun _ ↦ (⊥ : EReal) := by
          ext n
          simp only [tiltedWitnessMeasure, add_apply, smul_apply,
            Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_notMem h0,
            Set.indicator_of_notMem h1, smul_eq_mul, mul_zero, add_zero, ENNReal.log_zero]
          exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 (by positivity)))
        rw [hEq, limsup_const_bot]
        exact bot_le

/-- The linear potential `φ(x) = 2 * x` on `ℝ` is unbounded above. -/
theorem not_bddAbove_two_mul_real : ¬ BddAbove (Set.range (fun x : ℝ ↦ 2 * x)) := by
  rintro ⟨C, hC⟩
  have h := hC ⟨(C + 1) / 2, rfl⟩
  linarith

/-- `tiltedWitnessMeasure` satisfies the superlinear exponential moment condition with `γ = 2 > 1`
for the unbounded continuous potential `φ(x) = 2 * x`. -/
theorem exp_moment_tiltedWitnessMeasure_two_mul :
    ∃ γ : ℝ, 1 < γ ∧ limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (∫⁻ x : ℝ,
        ENNReal.ofReal (Real.exp ((γ * (2 * x)) / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))
          ∂tiltedWitnessMeasure n)) atTop < ⊤ := by
  refine ⟨2, by norm_num, ?_⟩
  have hpt : ∀ n : ℕ, ∫⁻ x : ℝ,
      ENNReal.ofReal (Real.exp ((2 * (2 * x)) / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))
        ∂tiltedWitnessMeasure n ≤ ENNReal.ofReal (2 * Real.exp (4 * ((n : ℝ) + 1))) := fun n ↦ by
    have hmeas : Measurable (fun x : ℝ ↦
        ENNReal.ofReal (Real.exp ((2 * (2 * x)) / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))) :=
      Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
        (((measurable_const.mul measurable_id).const_mul 2).div_const _))
    rw [tiltedWitnessMeasure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ hmeas, lintegral_dirac' _ hmeas]
    simp only [smul_eq_mul, mul_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    have hhalf : Real.exp (-((n : ℝ) + 1)) / 2 ≤ 1 := by
      have h1 : Real.exp (-((n : ℝ) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      linarith
    have hle0 : 1 - Real.exp (-((n : ℝ) + 1)) / 2 ≤ Real.exp (4 * ((n : ℝ) + 1)) := by
      have h1 : 1 ≤ Real.exp (4 * ((n : ℝ) + 1)) :=
        Real.one_le_exp (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      linarith [Real.exp_pos (-((n : ℝ) + 1))]
    have hle1 : (Real.exp (-((n : ℝ) + 1)) / 2) *
        Real.exp ((2 * (2 * (1 : ℝ))) / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) ≤
        Real.exp (4 * ((n : ℝ) + 1)) := by
      have hexp_eq : (2 * (2 * (1 : ℝ))) / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) =
          4 * ((n : ℝ) + 1) := by
        rw [NNReal.coe_inv]; push_cast; rw [div_inv_eq_mul]; ring
      rw [hexp_eq]
      nlinarith [Real.exp_pos (4 * ((n : ℝ) + 1))]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (sub_nonneg.2 hhalf) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlim4 := tendsto_speed_nat_log_const 4 (p := 2) (by norm_num)
  have hup : limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (∫⁻ x : ℝ,
        ENNReal.ofReal (Real.exp ((2 * (2 * x)) / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))
          ∂tiltedWitnessMeasure n)) atTop ≤ (4 : EReal) :=
    (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (hpt n)) (EReal.coe_nonneg.2 (NNReal.coe_nonneg _)))).trans_eq
      hlim4.limsup_eq
  exact lt_of_le_of_lt hup (EReal.coe_lt_top 4)

/-- Variational dual evaluation on the nontrivial witness: `varadhanDual = 1`, achieved at
`x = 1`. -/
@[simp]
theorem varadhanDual_tiltedWitnessBaseRate_two_mul :
    varadhanDual tiltedWitnessBaseRate (fun x : ℝ ↦ 2 * x) = 1 := by
  rw [varadhanDual_eq_sSup_range]
  refine le_antisymm (sSup_le fun _ ⟨x, hEq⟩ ↦ hEq ▸ ?_) ?_
  · by_cases hx0 : x = 0
    · subst hx0; simp [tiltedWitnessBaseRate]
    · by_cases hx1 : x = 1
      · subst hx1
        simp only [tiltedWitnessBaseRate, one_ne_zero, ↓reduceIte, mul_one, EReal.coe_ennreal_one]
        rw [← EReal.coe_one, ← EReal.coe_sub]; norm_num
      · simp [tiltedWitnessBaseRate, hx0, hx1]
  · refine le_trans ?_ (le_sSup ⟨1, rfl⟩)
    simp only [tiltedWitnessBaseRate, one_ne_zero, ↓reduceIte, mul_one, EReal.coe_ennreal_one]
    rw [← EReal.coe_one, ← EReal.coe_sub]; norm_num

/-- Tilting `tiltedWitnessBaseRate` by `φ(x) = 2 * x` shifts the unique rate zero from `0` to `1`:
`I_φ(0) = 1`, `I_φ(1) = 0`, and `I_φ(x) = ∞` for `x ∉ {0, 1}`. -/
theorem ldpTiltedRate_tiltedWitnessBaseRate_two_mul (x : ℝ) :
    ldpTiltedRate tiltedWitnessBaseRate (fun y : ℝ ↦ 2 * y) x =
      if x = 0 then 1 else if x = 1 then 0 else ∞ := by
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : tiltedWitnessBaseRate 0 ≠ ∞ := by simp [tiltedWitnessBaseRate]
    rw [ldpTiltedRate_of_ne_top _ h0, varadhanDual_tiltedWitnessBaseRate_two_mul]
    simp only [tiltedWitnessBaseRate, ↓reduceIte, EReal.coe_ennreal_zero, mul_zero, EReal.coe_zero,
      sub_zero, zero_add]
    rw [← EReal.coe_ennreal_one, EReal.toENNReal_coe]
  · by_cases hx1 : x = 1
    · subst hx1
      have h1 : tiltedWitnessBaseRate 1 ≠ ∞ := by simp [tiltedWitnessBaseRate]
      rw [ldpTiltedRate_of_ne_top _ h1, varadhanDual_tiltedWitnessBaseRate_two_mul]
      simp only [tiltedWitnessBaseRate, one_ne_zero, ↓reduceIte, mul_one, EReal.coe_ennreal_one]
      rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_add]
      norm_num
    · have htop : tiltedWitnessBaseRate x = ∞ := by simp [tiltedWitnessBaseRate, hx0, hx1]
      simp [htop, hx0, hx1]

/-- **Nontrivial joint positive witness on `ℝ`.** Under `tiltedWitnessMeasure` and the unbounded
potential `φ(x) = 2 * x`, Ellis's tilted measures satisfy both `HasLDP` and `IsGoodRateFunction`,
with partition-function limit `1` and shifted minimizer at `x = 1`. -/
theorem hasLDP_and_isGoodRateFunction_tiltedWitnessMeasure :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (ldpTiltedPartitionFun (((n + 1 : ℝ≥0))⁻¹) (tiltedWitnessMeasure n)
        (fun x : ℝ ↦ 2 * x))) atTop (𝓝 (1 : EReal)) ∧
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ (tiltedWitnessMeasure n).tilted
        fun x : ℝ ↦ (2 * x) / ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ))
      (ldpTiltedRate tiltedWitnessBaseRate (fun x : ℝ ↦ 2 * x)) ∧
    IsGoodRateFunction (ldpTiltedRate tiltedWitnessBaseRate (fun x : ℝ ↦ 2 * x)) := by
  have hφ_cont : Continuous (fun x : ℝ ↦ 2 * x) := continuous_const.mul continuous_id
  obtain ⟨_, htend, _, hldp, hgood⟩ := hasLDP_tilted_of_exp_moment
    (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun _ ↦ inferInstance)
    hasLDP_tiltedWitnessMeasure
    isGoodRateFunction_tiltedWitnessBaseRate
    hφ_cont
    exp_moment_tiltedWitnessMeasure_two_mul
  rw [varadhanDual_tiltedWitnessBaseRate_two_mul] at htend
  exact ⟨htend, hldp, hgood⟩

end Witnesses

end ProbabilityTheory
