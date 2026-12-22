module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon

import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Locally Bounded-Variation Càdlàg Functions and Lebesgue–Stieltjes Calculus

Reusable Lebesgue–Stieltjes calculus on `ℝ` for locally bounded-variation càdlàg functions,
continuous monotone integrators, and antitone right-continuous integrators, built on Mathlib's
`StieltjesFunction`, `IsCadlag`, `BoundedVariationOn`, and TauCeti's
`BoundedVariationOn.vectorMeasureIcc`.

## Main declarations

- `MeasureTheory.IsLocallyBV`, `Monotone.isLocallyBV`, `Antitone.isLocallyBV`, closure lemmas,
  and pointwise jump functional `MeasureTheory.jump` (`jump_eq_zero_of_continuousAt`, `jump_neg`,
  `jump_add`, `jump_smul`).
- `MeasureTheory.stieltjesOfMonotoneContinuous` (`nullSingletonClass_stieltjesOfMonotoneContinuous`,
  interval-endpoint invariances) and `MeasureTheory.stieltjesOfAntitoneRightCont` (`measure_Ioc`,
  `measure_singleton`).
- `MeasureTheory.localStieltjesIntegral` (`localStieltjesIntegral_const_one`,
  `localStieltjesIntegral_eq_neg_setIntegral_antitone`) and atom extraction
  `MeasureTheory.jump_eq_mul_jump_of_neg_setIntegral_antitone`.
- `MeasureTheory.sub_mul_eq_setIntegral_stieltjesOfMonotoneContinuous_sub` and
  `MeasureTheory.sub_sub_mul_eq_neg_setIntegral_stieltjesOfMonotoneContinuous` (IBP).
- `MeasureTheory.setIntegral_stieltjesOfMonotoneContinuous_*` (nonatomic positivity/vanishing).
- `MeasureTheory.sub_eq_neg_setIntegral_of_subgradient_le` (convex-envelope Stieltjes formula).
- `MeasureTheory.tendsto_setIntegral_stieltjesOfMonotoneContinuous_of_*` (Portmanteau a.e.-cont.,
  continuous, and uniform-integrand convergence).
- `MeasureTheory.exists_isLocallyBV_isCadlag`, `exists_not_isLocallyBV`,
  `exists_antitone_jump_ne_zero` (non-vacuity and sharpness witnesses).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal BigOperators

namespace MeasureTheory

/-! ### Locally bounded-variation functions and pointwise jumps -/

/-- A function `h : ℝ → ℝ` has locally bounded variation if it has bounded variation on every
compact interval `[a, b]` with `a ≤ b`. -/
def IsLocallyBV (h : ℝ → ℝ) : Prop := ∀ a b, a ≤ b → BoundedVariationOn h (Icc a b)

theorem isLocallyBV_def (h : ℝ → ℝ) :
    IsLocallyBV h = (∀ a b, a ≤ b → BoundedVariationOn h (Icc a b)) := rfl

@[simp, grind =]
theorem isLocallyBV_iff (h : ℝ → ℝ) :
    IsLocallyBV h ↔ ∀ a b, a ≤ b → BoundedVariationOn h (Icc a b) := Iff.rfl

/-- Every monotone real function has locally bounded variation. -/
theorem _root_.Monotone.isLocallyBV {h : ℝ → ℝ} (hh : Monotone h) : IsLocallyBV h := fun a b _ ↦
  (hh.monotoneOn (Icc a b)).boundedVariationOn (C := max |h a| |h b|) fun _ hx ↦ abs_le.mpr
    ⟨by linarith [neg_abs_le (h a), le_max_left |h a| |h b|, hh hx.1],
      (hh hx.2).trans ((le_abs_self (h b)).trans (le_max_right _ _))⟩

/-- Negation preserves local bounded variation. -/
theorem IsLocallyBV.neg {h : ℝ → ℝ} (hh : IsLocallyBV h) : IsLocallyBV (-h) := fun a b hab ↦ by
  simpa [BoundedVariationOn, eVariationOn.neg] using hh a b hab

/-- Every antitone real function has locally bounded variation. -/
theorem _root_.Antitone.isLocallyBV {h : ℝ → ℝ} (hh : Antitone h) : IsLocallyBV h := by
  simpa [show (-fun x ↦ -h x) = h by ext; simp] using hh.neg.isLocallyBV.neg

/-- Every constant real function has locally bounded variation. -/
theorem isLocallyBV_const (c : ℝ) : IsLocallyBV (fun _ : ℝ ↦ c) :=
  Monotone.isLocallyBV (fun _ _ _ ↦ le_rfl)

/-- Addition preserves local bounded variation. -/
theorem IsLocallyBV.add {h₁ h₂ : ℝ → ℝ} (h₁_bv : IsLocallyBV h₁) (h₂_bv : IsLocallyBV h₂) :
    IsLocallyBV (h₁ + h₂) := fun a b hab ↦ (h₁_bv a b hab).add (h₂_bv a b hab)

/-- Subtraction preserves local bounded variation. -/
theorem IsLocallyBV.sub {h₁ h₂ : ℝ → ℝ} (h₁_bv : IsLocallyBV h₁) (h₂_bv : IsLocallyBV h₂) :
    IsLocallyBV (h₁ - h₂) := fun a b hab ↦ (h₁_bv a b hab).sub (h₂_bv a b hab)

/-- Scalar multiplication preserves local bounded variation. -/
theorem IsLocallyBV.const_smul {h : ℝ → ℝ} (hh : IsLocallyBV h) (c : ℝ) : IsLocallyBV (c • h) :=
  fun a b hab ↦ (isLocallyBV_const c a b hab).smul (hh a b hab)

/-- Pointwise left-jump functional `h z - leftLim h z` of a real function `h` at `z`. -/
noncomputable def jump (h : ℝ → ℝ) (z : ℝ) : ℝ := h z - Function.leftLim h z

theorem jump_def (h : ℝ → ℝ) (z : ℝ) : jump h z = h z - Function.leftLim h z := rfl

/-- At a point of continuity, the left jump vanishes. -/
theorem jump_eq_zero_of_continuousAt {h : ℝ → ℝ} {z : ℝ} (hc : ContinuousAt h z) :
    jump h z = 0 := by rw [jump_def, hc.continuousWithinAt.leftLim_eq, sub_self]

/-- Left jumps commute with negation when the left limit exists. -/
theorem jump_neg {h : ℝ → ℝ} {z : ℝ} (hl : ∃ l, Tendsto h (𝓝[<] z) (𝓝 l)) :
    jump (-h) z = -jump h z := by
  have hneg : Function.leftLim (-h) z = -Function.leftLim h z :=
    leftLim_eq_of_tendsto (tendsto_leftLim_of_tendsto hl).neg
  simp only [jump_def, Pi.neg_apply, hneg]; ring

/-- Left jumps are additive when both left limits exist. -/
theorem jump_add {h₁ h₂ : ℝ → ℝ} {z : ℝ}
    (hl₁ : ∃ l₁, Tendsto h₁ (𝓝[<] z) (𝓝 l₁)) (hl₂ : ∃ l₂, Tendsto h₂ (𝓝[<] z) (𝓝 l₂)) :
    jump (h₁ + h₂) z = jump h₁ z + jump h₂ z := by
  have hsum : Function.leftLim (h₁ + h₂) z = Function.leftLim h₁ z + Function.leftLim h₂ z :=
    leftLim_eq_of_tendsto ((tendsto_leftLim_of_tendsto hl₁).add (tendsto_leftLim_of_tendsto hl₂))
  simp only [jump_def, Pi.add_apply, hsum]; ring

/-- Left jumps commute with scalar multiplication when the left limit exists. -/
theorem jump_smul {h : ℝ → ℝ} {z : ℝ} (c : ℝ) (hl : ∃ l, Tendsto h (𝓝[<] z) (𝓝 l)) :
    jump (c • h) z = c * jump h z := by
  have hsmul : Function.leftLim (c • h) z = c * Function.leftLim h z :=
    leftLim_eq_of_tendsto ((tendsto_leftLim_of_tendsto hl).const_mul c)
  simp only [jump_def, Pi.smul_apply, smul_eq_mul, hsmul]; ring

/-! ### Canonical Stieltjes functions for continuous monotone and antitone right-continuous maps -/

/-- The canonical `StieltjesFunction ℝ` of a continuous monotone function `m : ℝ → ℝ`. -/
def stieltjesOfMonotoneContinuous (m : ℝ → ℝ) (hm_mono : Monotone m) (hm_cont : Continuous m) :
    StieltjesFunction ℝ where
  toFun := m
  mono' := hm_mono
  right_continuous' _ := hm_cont.continuousWithinAt

section MonotoneContinuousStieltjes

variable (m : ℝ → ℝ) (hm_mono : Monotone m) (hm_cont : Continuous m)

@[simp, grind =]
theorem stieltjesOfMonotoneContinuous_apply (x : ℝ) :
    stieltjesOfMonotoneContinuous m hm_mono hm_cont x = m x := rfl

/-- The Stieltjes measure of a continuous monotone function assigns zero mass to singletons. -/
theorem stieltjesOfMonotoneContinuous_measure_singleton (x : ℝ) :
    (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure {x} = 0 := by
  rw [StieltjesFunction.measure_singleton]
  have hlim : Function.leftLim (stieltjesOfMonotoneContinuous m hm_mono hm_cont) x = m x :=
    hm_cont.continuousAt.continuousWithinAt.leftLim_eq
  simp [hlim]

/-- The Stieltjes measure of a continuous monotone function has `NullSingletonClass`. -/
instance nullSingletonClass_stieltjesOfMonotoneContinuous :
    NullSingletonClass (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure :=
  ⟨stieltjesOfMonotoneContinuous_measure_singleton m hm_mono hm_cont⟩

/-- For continuous monotone `m`, `μ_m (Ioc a b) = μ_m (Ioo a b)`. -/
theorem stieltjesOfMonotoneContinuous_measure_Ioc_eq_Ioo (a b : ℝ) :
    (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure (Ioc a b) =
      (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure (Ioo a b) :=
  (measure_congr (Ioo_ae_eq_Ioc (μ := _))).symm

/-- For continuous monotone `m`, `μ_m (Icc a b) = μ_m (Ioc a b)`. -/
theorem stieltjesOfMonotoneContinuous_measure_Icc_eq_Ioc (a b : ℝ) :
    (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure (Icc a b) =
      (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure (Ioc a b) :=
  (measure_congr (Ioc_ae_eq_Icc (μ := _))).symm

/-- For continuous monotone `m`, `μ_m (Ico a b) = μ_m (Ioc a b)`. -/
theorem stieltjesOfMonotoneContinuous_measure_Ico_eq_Ioc (a b : ℝ) :
    (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure (Ico a b) =
      (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure (Ioc a b) :=
  (measure_congr (Ioo_ae_eq_Ico (μ := _)).symm).trans (measure_congr (Ioo_ae_eq_Ioc (μ := _)))

end MonotoneContinuousStieltjes

/-- The canonical nonnegative Stieltjes function `z ↦ -G z` associated with an antitone
right-continuous function `G : ℝ → ℝ`. Its Borel measure `μ_{-G}` measures decrements of `G`. -/
def stieltjesOfAntitoneRightCont (G : ℝ → ℝ) (hG_anti : Antitone G)
    (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z) : StieltjesFunction ℝ where
  toFun := fun z ↦ -G z
  mono' := hG_anti.neg
  right_continuous' z := (hG_rc z).neg

section AntitoneRightContStieltjes

variable (G : ℝ → ℝ) (hG_anti : Antitone G) (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z)

@[simp, grind =]
theorem stieltjesOfAntitoneRightCont_apply (z : ℝ) :
    stieltjesOfAntitoneRightCont G hG_anti hG_rc z = -G z := rfl

/-- On `(z₁, z₂]`, the decrement measure `μ_{-G}` evaluates to `ENNReal.ofReal (G z₁ - G z₂)`. -/
theorem stieltjesOfAntitoneRightCont_measure_Ioc (z₁ z₂ : ℝ) :
    (stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure (Ioc z₁ z₂) =
      ENNReal.ofReal (G z₁ - G z₂) := by
  rw [StieltjesFunction.measure_Ioc]; simp only [stieltjesOfAntitoneRightCont_apply]; congr 1; ring

/-- At any point `z`, `μ_{-G} {z} = ENNReal.ofReal (leftLim G z - G z)`. -/
theorem stieltjesOfAntitoneRightCont_measure_singleton (z : ℝ) :
    (stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure {z} =
      ENNReal.ofReal (Function.leftLim G z - G z) := by
  rw [StieltjesFunction.measure_singleton]
  have hlim : Function.leftLim (stieltjesOfAntitoneRightCont G hG_anti hG_rc) z =
      -Function.leftLim G z := leftLim_eq_of_tendsto (hG_anti.tendsto_leftLim z).neg
  simp only [stieltjesOfAntitoneRightCont_apply, hlim]; congr 1; ring

end AntitoneRightContStieltjes

/-! ### Signed Lebesgue–Stieltjes integral on `(z₁, z₂]` and atom extraction -/

/-- Signed Lebesgue–Stieltjes integral `∫_{(z₁, z₂]} φ dh` for a locally-BV integrator `h` over
`z₁ ≤ z₂`, built from TauCeti's `BoundedVariationOn.vectorMeasureIcc`. Returns `0` elsewhere. -/
noncomputable def localStieltjesIntegral (φ h : ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ := by
  classical
  exact if hz : z₁ ≤ z₂ ∧ BoundedVariationOn h (Icc z₁ z₂) then
    ∫ᵛ x in Ioc z₁ z₂, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hz.2.vectorMeasureIcc hz.1]
  else 0

theorem localStieltjesIntegral_of_le (φ h : ℝ → ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂)
    (hh : BoundedVariationOn h (Icc z₁ z₂)) :
    localStieltjesIntegral φ h z₁ z₂ =
      ∫ᵛ x in Ioc z₁ z₂, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; hh.vectorMeasureIcc hz] := by
  classical
  unfold localStieltjesIntegral; exact dite_eq_left ⟨hz, hh⟩

/-- Integrating `1` against right-continuous locally-BV `h` on `(z₁, z₂]` gives `h z₂ - h z₁`. -/
theorem localStieltjesIntegral_const_one {h : ℝ → ℝ} (hh_bv : IsLocallyBV h)
    (hh_rc : ∀ z, ContinuousWithinAt h (Ici z) z) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    localStieltjesIntegral (fun _ ↦ 1) h z₁ z₂ = h z₂ - h z₁ := by
  have hbv := hh_bv z₁ z₂ hz
  rw [localStieltjesIntegral_of_le _ _ hz hbv, VectorMeasure.setIntegral_const]
  simp only [ContinuousLinearMap.mul_apply', one_mul]
  exact hbv.vectorMeasureIcc_Ioc hz ((hh_rc z₁).mono Icc_subset_Ici_self)
    ((hh_rc z₂).mono Icc_subset_Ici_self) (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz

private lemma isFiniteMeasure_restrict_Ioc_stieltjes (f : StieltjesFunction ℝ) (z₁ z₂ : ℝ) :
    IsFiniteMeasure (f.measure.restrict (Ioc z₁ z₂)) :=
  ⟨by simp [StieltjesFunction.measure_Ioc]⟩

/-- For antitone right-continuous `G`, `localStieltjesIntegral φ G z₁ z₂` equals
`-∫ z in Ioc z₁ z₂, φ z ∂μ_{-G}`. -/
theorem localStieltjesIntegral_eq_neg_setIntegral_antitone
    {φ G : ℝ → ℝ} (hG_anti : Antitone G) (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    localStieltjesIntegral φ G z₁ z₂ =
      -∫ z in Ioc z₁ z₂, φ z ∂(stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure := by
  let sG := stieltjesOfAntitoneRightCont G hG_anti hG_rc
  have := isFiniteMeasure_restrict_Ioc_stieltjes sG z₁ z₂
  have hres_neg : (-(sG.measure.restrict (Ioc z₁ z₂)).toSignedMeasure).restrict (Ioc z₁ z₂) =
      -(sG.measure.restrict (Ioc z₁ z₂)).toSignedMeasure := by
    ext s hs; simp [VectorMeasure.restrict_apply, hs]
  have hvm : (hG_anti.isLocallyBV z₁ z₂ hz).vectorMeasureIcc hz =
      -((sG.measure.restrict (Ioc z₁ z₂)).toSignedMeasure) := by
    refine VectorMeasure.ext_of_restrict_Ioc hz
      ((hG_anti.isLocallyBV z₁ z₂ hz).vectorMeasureIcc_restrict hz) hres_neg fun x hx ↦ ?_
    rw [(hG_anti.isLocallyBV z₁ z₂ hz).vectorMeasureIcc_Ioc hz
      ((hG_rc z₁).mono Icc_subset_Ici_self) ((hG_rc x).mono Icc_subset_Ici_self)
      (left_mem_Icc.mpr hz) hx hx.1, neg_apply,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_left hx.2,
      stieltjesOfAntitoneRightCont_measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hG_anti hx.1))]; ring
  rw [localStieltjesIntegral_of_le _ _ hz (hG_anti.isLocallyBV z₁ z₂ hz), hvm]
  change ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
    (-(sG.measure.restrict (Ioc z₁ z₂)).toSignedMeasure).restrict (Ioc z₁ z₂)] = _
  rw [hres_neg, VectorMeasure.integral_neg_vectorMeasure,
    VectorMeasure.integral_mul_toSignedMeasure]

/-- **Atom extraction (pointwise slope at jumps)**: if `F` has left limits, `G` is antitone and
right-continuous, `m` is continuous, and `F z₂ - F z₁ = - ∫ z in Ioc z₁ z₂, m z ∂μ_{-G}` for all
`z₁ < z₂`, then at every `z : ℝ`, `jump F z = m z * jump G z`. -/
theorem jump_eq_mul_jump_of_neg_setIntegral_antitone
    {F G m : ℝ → ℝ} (hF_left : ∀ z, ∃ l, Tendsto F (𝓝[<] z) (𝓝 l))
    (hG_anti : Antitone G) (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z) (hm_cont : Continuous m)
    (hrep : ∀ z₁ z₂, z₁ < z₂ →
      F z₂ - F z₁ = -∫ z in Ioc z₁ z₂, m z ∂(stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure)
    (z : ℝ) : jump F z = m z * jump G z := by
  let μ := (stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure
  have hG_lim : Tendsto (fun t ↦ G t - G z) (𝓝[<] z) (𝓝 (Function.leftLim G z - G z)) :=
    (hG_anti.tendsto_leftLim z).sub tendsto_const_nhds
  have hμ_int : Tendsto (fun t ↦ ∫ y in Ioc t z, m y ∂μ) (𝓝[<] z)
      (𝓝 (m z * (Function.leftLim G z - G z))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hD_nonneg : 0 ≤ Function.leftLim G z - G z := sub_nonneg.mpr (hG_anti.le_leftLim le_rfl)
    set C : ℝ := Function.leftLim G z - G z + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁_cont⟩ := Metric.continuousAt_iff.mp (hm_cont.continuousAt (x := z))
      (ε / (2 * C)) (by positivity)
    filter_upwards [self_mem_nhdsWithin,
      Metric.tendsto_nhds.mp hG_lim (ε / (2 * (|m z| + 1))) (by positivity),
      (hG_lim.eventually (gt_mem_nhds (by simp [C] : Function.leftLim G z - G z < C))).mono
        fun _ h ↦ h.le,
      show ∀ᶠ t in 𝓝[<] z, z - δ₁ < t from
        Filter.mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self z hδ₁)) fun _ hx ↦ hx.1] with
          t ht hGt hGC htδ₁
    have hfin : μ (Ioc t z) < ∞ := by simp [μ]
    have hmeas : μ.real (Ioc t z) = G t - G z := by
      rw [measureReal_def, stieltjesOfAntitoneRightCont_measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hG_anti (show t < z from ht).le))]
    have h_diff1 : |∫ y in Ioc t z, m y ∂μ - m z * (G t - G z)| ≤ ε / 2 := by
      rw [← show ∫ _ in Ioc t z, m z ∂μ = m z * (G t - G z) by
            rw [setIntegral_const, smul_eq_mul, hmeas, mul_comm],
        ← integral_sub ((hm_cont.continuousOn.integrableOn_Icc (μ := μ)).mono_set
          Ioc_subset_Icc_self) (integrableOn_const hfin.ne)]
      have hnorm := norm_setIntegral_le_of_norm_le_const (f := fun y ↦ m y - m z) hfin fun y hy ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ₁_cont (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])).le
      rw [Real.norm_eq_abs, hmeas] at hnorm
      exact hnorm.trans ((mul_le_mul_of_nonneg_left hGC (by positivity)).trans_eq
        (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hC_pos.ne']))
    have h_diff2 : |m z * (G t - G z) - m z * (Function.leftLim G z - G z)| < ε / 2 := by
      rw [← mul_sub, abs_mul]; have hpos : |m z| + 1 ≠ 0 := by positivity
      calc |m z| * |(G t - G z) - (Function.leftLim G z - G z)|
          ≤ |m z| * (ε / (2 * (|m z| + 1))) := mul_le_mul_of_nonneg_left hGt.le (abs_nonneg _)
        _ < (|m z| + 1) * (ε / (2 * (|m z| + 1))) := by gcongr; linarith
        _ = ε / 2 := by rw [mul_div_assoc', mul_comm (|m z| + 1) ε, mul_div_mul_right _ _ hpos]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [abs_le.mp h_diff1, abs_lt.mp h_diff2]
  have heq := tendsto_nhds_unique
    (tendsto_const_nhds.sub (tendsto_leftLim_of_tendsto (hF_left z)))
    (hμ_int.neg.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hrep t z ht).symm))
  rw [jump_def, jump_def, heq]; ring

/-! ### Lebesgue–Stieltjes integration by parts for continuous monotone against antitone càdlàg -/

private lemma measure_restrict_Ioc_eq_of_eqOn_Icc (f g : StieltjesFunction ℝ)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (hfg : EqOn f g (Icc z₁ z₂)) :
    f.measure.restrict (Ioc z₁ z₂) = g.measure.restrict (Ioc z₁ z₂) := by
  have := isFiniteMeasure_restrict_Ioc_stieltjes f z₁ z₂
  have := isFiniteMeasure_restrict_Ioc_stieltjes g z₁ z₂
  have hEq : (f.measure.restrict (Ioc z₁ z₂)).toSignedMeasure =
      (g.measure.restrict (Ioc z₁ z₂)).toSignedMeasure := by
    refine VectorMeasure.ext_of_restrict_Ioc hz
      (by ext s hs; simp [VectorMeasure.restrict_apply, hs])
      (by ext s hs; simp [VectorMeasure.restrict_apply, hs]) fun x hx ↦ ?_
    simp only [Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_left hx.2,
      StieltjesFunction.measure_Ioc, hfg (left_mem_Icc.mpr hz), hfg hx]
  ext s hs
  have hreal : (f.measure.restrict (Ioc z₁ z₂)).real s =
      (g.measure.restrict (Ioc z₁ z₂)).real s := by
    simpa [Measure.toSignedMeasure_apply_measurable hs] using
      congrArg (fun ν : SignedMeasure ℝ ↦ ν s) hEq
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private lemma vectorMeasure_integral_toSignedMeasure_Ioc (μ : Measure ℝ) [IsFiniteMeasure μ]
    (φ : ℝ → ℝ) (z₁ z₂ : ℝ) :
    ∫ᵛ x in Ioc z₁ z₂, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
      ∫ x in Ioc z₁ z₂, φ x ∂μ := by
  change ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure.restrict (Ioc z₁ z₂)] = _
  rw [show μ.toSignedMeasure.restrict (Ioc z₁ z₂) = (μ.restrict (Ioc z₁ z₂)).toSignedMeasure by
        ext s hs; simp [VectorMeasure.restrict_apply, hs],
    VectorMeasure.integral_mul_toSignedMeasure]

private lemma isFiniteMeasure_of_monotone_projIcc {f : ℝ → ℝ} (hf : Monotone f)
    (s : StieltjesFunction ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂)
    (hs : ∀ x, s x = f (projIcc z₁ z₂ hz x : ℝ)) : IsFiniteMeasure s.measure :=
  s.isFiniteMeasure_of_forall_abs_le (C := max |f z₁| |f z₂|) fun x ↦ by
    have hx := (projIcc z₁ z₂ hz x).property
    rw [hs x, abs_le]
    exact ⟨by linarith [neg_abs_le (f z₁), le_max_left |f z₁| |f z₂|, hf hx.1],
      (hf hx.2).trans ((le_abs_self (f z₂)).trans (le_max_right _ _))⟩

/-- **Lebesgue–Stieltjes integration by parts** for continuous monotone `m` against antitone
right-continuous `G`: for every `z₁ ≤ z₂`,
`m z₂ * G z₂ - m z₁ * G z₁ = ∫ z in Ioc z₁ z₂, G z ∂μ_m - ∫ z in Ioc z₁ z₂, m z ∂μ_{-G}`. -/
theorem sub_mul_eq_setIntegral_stieltjesOfMonotoneContinuous_sub
    {m G : ℝ → ℝ} (hm_mono : Monotone m) (hm_cont : Continuous m)
    (hG_anti : Antitone G) (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    m z₂ * G z₂ - m z₁ * G z₁ =
      ∫ z in Ioc z₁ z₂, G z ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure -
      ∫ z in Ioc z₁ z₂, m z ∂(stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure := by
  let μm := (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure
  let μG := (stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure
  let mExt : ℝ → ℝ := IccExtend hz (m ∘ Subtype.val)
  let GExt : ℝ → ℝ := IccExtend hz (G ∘ Subtype.val)
  have hm_bv : BoundedVariationOn mExt univ :=
    (TauCeti.boundedVariationOn_IccExtend_iff hz).2 (hm_mono.isLocallyBV z₁ z₂ hz)
  have hG_bv : BoundedVariationOn GExt univ :=
    (TauCeti.boundedVariationOn_IccExtend_iff hz).2 (hG_anti.isLocallyBV z₁ z₂ hz)
  have hm_ext_cont : Continuous mExt := hm_cont.continuousOn.domRestrict.Icc_extend'
  have hG_ext_rc : ∀ x, ContinuousWithinAt GExt (Ici x) x := fun x ↦
    TauCeti.continuousWithinAt_IccExtend_Ici hz fun _ ↦ (hG_rc x).mono Icc_subset_Ici_self
  let hm_st := stieltjesOfMonotoneContinuous mExt
    (fun _ _ hxy ↦ hm_mono (monotone_projIcc hz hxy)) hm_ext_cont
  let hG_st := stieltjesOfAntitoneRightCont GExt
    (fun _ _ hxy ↦ hG_anti (monotone_projIcc hz hxy)) hG_ext_rc
  have : IsFiniteMeasure hm_st.measure :=
    isFiniteMeasure_of_monotone_projIcc hm_mono hm_st hz fun _ ↦ rfl
  have : IsFiniteMeasure hG_st.measure :=
    isFiniteMeasure_of_monotone_projIcc hG_anti.neg hG_st hz fun _ ↦ rfl
  have hibp := hm_bv.setIntegral_Ioc_leftLim_vectorMeasure_eq_sub hG_bv
    (B := ContinuousLinearMap.mul ℝ ℝ) hz
  have hm_lL : mExt.leftLim = mExt := funext fun _ ↦
    hm_ext_cont.continuousAt.continuousWithinAt.leftLim_eq
  have hm_rL : ∀ x, mExt.rightLim x = mExt x := fun _ ↦
    hm_ext_cont.continuousAt.continuousWithinAt.rightLim_eq
  have hG_rL : GExt.rightLim = GExt := funext fun x ↦ (hG_ext_rc x).rightLim_eq
  have hm_vm : hm_bv.vectorMeasure = hm_st.measure.toSignedMeasure :=
    hm_st.vectorMeasure_eq_toSignedMeasure hm_bv
  have hG_vm : hG_bv.vectorMeasure = -hG_st.measure.toSignedMeasure := by
    have hneg_bv : BoundedVariationOn (-GExt) univ := by
      simpa [BoundedVariationOn, eVariationOn.neg] using hG_bv
    have hneg_eq : hneg_bv.vectorMeasure = hG_st.measure.toSignedMeasure :=
      hG_st.vectorMeasure_eq_toSignedMeasure hneg_bv
    have hneg_vm : hneg_bv.vectorMeasure = -hG_bv.vectorMeasure := by
      apply VectorMeasure.ext_of_Icc; intro a b hab
      have hR : Function.rightLim (-GExt) b = -Function.rightLim GExt b :=
        rightLim_eq_of_tendsto (hG_bv.tendsto_rightLim b).neg
      have hL : Function.leftLim (-GExt) a = -Function.leftLim GExt a :=
        leftLim_eq_of_tendsto (hG_bv.tendsto_leftLim a).neg
      rw [hneg_bv.vectorMeasure_Icc hab, neg_apply, hG_bv.vectorMeasure_Icc hab, hR, hL]; ring
    rw [← neg_neg hG_bv.vectorMeasure, ← hneg_vm, hneg_eq]
  rw [hm_lL, hG_rL, hm_rL, hm_rL, show (ContinuousLinearMap.mul ℝ ℝ).flip =
      ContinuousLinearMap.mul ℝ ℝ by ext; simp, hm_vm, hG_vm] at hibp
  have hm_res := measure_restrict_Ioc_eq_of_eqOn_Icc hm_st
    (stieltjesOfMonotoneContinuous m hm_mono hm_cont) hz fun _ hx ↦
      IccExtend_of_mem hz (m ∘ Subtype.val) hx
  have hG_res := measure_restrict_Ioc_eq_of_eqOn_Icc hG_st
    (stieltjesOfAntitoneRightCont G hG_anti hG_rc) hz fun _ hx ↦
      congrArg Neg.neg (IccExtend_of_mem hz (G ∘ Subtype.val) hx)
  have hlhs : ∫ᵛ x in Ioc z₁ z₂, mExt x ∂[ContinuousLinearMap.mul ℝ ℝ;
      -hG_st.measure.toSignedMeasure] = -∫ z in Ioc z₁ z₂, m z ∂μG := by
    change ∫ᵛ x, mExt x ∂[ContinuousLinearMap.mul ℝ ℝ;
      (-hG_st.measure.toSignedMeasure).restrict (Ioc z₁ z₂)] = _
    rw [show (-hG_st.measure.toSignedMeasure).restrict (Ioc z₁ z₂) =
          -(hG_st.measure.toSignedMeasure.restrict (Ioc z₁ z₂)) by
        ext s hs; simp [VectorMeasure.restrict_apply, hs],
      VectorMeasure.integral_neg_vectorMeasure]
    change -(∫ᵛ x in Ioc z₁ z₂, mExt x ∂[ContinuousLinearMap.mul ℝ ℝ;
      hG_st.measure.toSignedMeasure]) = _
    rw [vectorMeasure_integral_toSignedMeasure_Ioc, hG_res]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
      IccExtend_of_mem hz (m ∘ Subtype.val) ⟨hx.1.le, hx.2⟩
  have hrhs : ∫ᵛ x in Ioc z₁ z₂, GExt x ∂[ContinuousLinearMap.mul ℝ ℝ;
      hm_st.measure.toSignedMeasure] = ∫ z in Ioc z₁ z₂, G z ∂μm := by
    rw [vectorMeasure_integral_toSignedMeasure_Ioc, hm_res]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
      IccExtend_of_mem hz (G ∘ Subtype.val) ⟨hx.1.le, hx.2⟩
  rw [hlhs, hrhs] at hibp
  simp only [ContinuousLinearMap.mul_apply', mExt, GExt,
    IccExtend_of_mem hz _ (left_mem_Icc.mpr hz),
    IccExtend_of_mem hz _ (right_mem_Icc.mpr hz), Function.comp_apply] at hibp
  linarith

/-- **Envelope-primitive integration by parts**: if `m` is continuous monotone, `G` is antitone
right-continuous, and `F z₂ - F z₁ = - ∫ z in Ioc z₁ z₂, m z ∂μ_{-G}` for all `z₁ < z₂`, then for
every `z₁ ≤ z₂`,
`(F z₂ - m z₂ * G z₂) - (F z₁ - m z₁ * G z₁) = - ∫ z in Ioc z₁ z₂, G z ∂μ_m`. -/
theorem sub_sub_mul_eq_neg_setIntegral_stieltjesOfMonotoneContinuous
    {F m G : ℝ → ℝ} (hm_mono : Monotone m) (hm_cont : Continuous m)
    (hG_anti : Antitone G) (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z)
    (hrep : ∀ z₁ z₂, z₁ < z₂ →
      F z₂ - F z₁ = -∫ z in Ioc z₁ z₂, m z ∂(stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    (F z₂ - m z₂ * G z₂) - (F z₁ - m z₁ * G z₁) =
      -∫ z in Ioc z₁ z₂, G z ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp
  · linarith [sub_mul_eq_setIntegral_stieltjesOfMonotoneContinuous_sub hm_mono hm_cont hG_anti hG_rc
      hz, hrep z₁ z₂ hlt]

/-! ### Nonnegative nonatomic Stieltjes positivity and sign lemmas -/

section NonatomicPositivity

variable {m : ℝ → ℝ} (hm_mono : Monotone m) (hm_cont : Continuous m)

/-- For continuous monotone `m`, `∫ y in Ioc a b, g y ∂μ_m = ∫ y in Ioo a b, g y ∂μ_m`. -/
theorem setIntegral_stieltjesOfMonotoneContinuous_Ioc_eq_Ioo (g : ℝ → ℝ) (a b : ℝ) :
    ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure =
      ∫ y in Ioo a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure :=
  integral_Ioc_eq_integral_Ioo

/-- For continuous monotone `m`, `∫ y in Icc a b, g y ∂μ_m = ∫ y in Ioc a b, g y ∂μ_m`. -/
theorem setIntegral_stieltjesOfMonotoneContinuous_Icc_eq_Ioc (g : ℝ → ℝ) (a b : ℝ) :
    ∫ y in Icc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure =
      ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure :=
  integral_Icc_eq_integral_Ioc

/-- For continuous monotone `m`, if `g ≥ 0` on `Ioo a b`, then `0 ≤ ∫ y in Ioc a b, g y ∂μ_m`. -/
theorem setIntegral_stieltjesOfMonotoneContinuous_Ioc_nonneg {g : ℝ → ℝ} {a b : ℝ}
    (hg_nonneg : ∀ y ∈ Ioo a b, 0 ≤ g y) :
    0 ≤ ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure := by
  rw [setIntegral_stieltjesOfMonotoneContinuous_Ioc_eq_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo hg_nonneg

/-- For continuous monotone `m` and `g` integrable on `Ioc a b` with `0 < g y` on `Ioo a b`,
`0 < ∫ y in Ioc a b, g y ∂μ_m ↔ m a < m b`. -/
theorem setIntegral_stieltjesOfMonotoneContinuous_Ioc_pos_iff {g : ℝ → ℝ} {a b : ℝ}
    (hg_int : IntegrableOn g (Ioc a b) (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)
    (hg_pos : ∀ y ∈ Ioo a b, 0 < g y) :
    0 < ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure ↔
      m a < m b := by
  rw [setIntegral_stieltjesOfMonotoneContinuous_Ioc_eq_Ioo,
    setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ (hg_pos y hy).le)
      (hg_int.mono_set Ioo_subset_Ioc_self),
    show Function.support g ∩ Ioo a b = Ioo a b by
      ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      exact fun hy ↦ (hg_pos y hy).ne',
    ← stieltjesOfMonotoneContinuous_measure_Ioc_eq_Ioo, StieltjesFunction.measure_Ioc]
  simp only [stieltjesOfMonotoneContinuous_apply, ENNReal.ofReal_pos, sub_pos]

/-- For continuous monotone `m`, `a ≤ b`, and `g` integrable on `Ioc a b` with `0 < g y` on
`Ioo a b`, `∫ y in Ioc a b, g y ∂μ_m = 0 ↔ m a = m b`. -/
theorem setIntegral_stieltjesOfMonotoneContinuous_Ioc_eq_zero_iff {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hg_int : IntegrableOn g (Ioc a b) (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)
    (hg_pos : ∀ y ∈ Ioo a b, 0 < g y) :
    ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure = 0 ↔
      m a = m b := by
  have hnonneg := setIntegral_stieltjesOfMonotoneContinuous_Ioc_nonneg hm_mono hm_cont
    fun y hy ↦ (hg_pos y hy).le
  have hpos := setIntegral_stieltjesOfMonotoneContinuous_Ioc_pos_iff hm_mono hm_cont hg_int hg_pos
  exact ⟨fun h0 ↦ le_antisymm (hm_mono hab) (not_lt.mp fun hlt ↦ h0.not_gt (hpos.mpr hlt)),
    fun heq ↦ le_antisymm (not_lt.mp fun hlt ↦ (hpos.mp hlt).ne heq) hnonneg⟩

/-- Strict positivity equivalence on `Ioo a b` for continuous monotone `m`. -/
theorem setIntegral_stieltjesOfMonotoneContinuous_Ioo_pos_iff {g : ℝ → ℝ} {a b : ℝ}
    (hg_int : IntegrableOn g (Ioo a b) (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)
    (hg_pos : ∀ y ∈ Ioo a b, 0 < g y) :
    0 < ∫ y in Ioo a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure ↔
      m a < m b := by
  rw [← setIntegral_stieltjesOfMonotoneContinuous_Ioc_eq_Ioo]
  exact setIntegral_stieltjesOfMonotoneContinuous_Ioc_pos_iff hm_mono hm_cont
    (hg_int.congr_set_ae Ioo_ae_eq_Ioc.symm) hg_pos

/-- Strict positivity equivalence on `Icc a b` for continuous monotone `m`, allowing `g` to vanish
at a single exceptional point `x₀`. -/
theorem setIntegral_stieltjesOfMonotoneContinuous_Icc_pos_iff_of_pos_diff_singleton
    {g : ℝ → ℝ} {a b : ℝ} (x₀ : ℝ)
    (hg_int : IntegrableOn g (Icc a b) (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)
    (hg_pos : ∀ y ∈ Icc a b \ {x₀}, 0 < g y) :
    0 < ∫ y in Icc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure ↔
      m a < m b := by
  let μ := (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure
  rw [setIntegral_stieltjesOfMonotoneContinuous_Icc_eq_Ioc,
    setIntegral_stieltjesOfMonotoneContinuous_Ioc_eq_Ioo]
  have hae_ne : ∀ᵐ y ∂μ, y ≠ x₀ := Measure.ae_ne μ x₀
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_ne] with y hy hne
        exact (hg_pos y ⟨Ioo_subset_Icc_self hy, hne⟩).le)
    (hg_int.mono_set Ioo_subset_Icc_self),
    measure_congr (hae_ne.mono fun y hne ↦ by
      simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      exact fun hy ↦ (hg_pos y ⟨Ioo_subset_Icc_self hy, hne⟩).ne' :
        Function.support g ∩ Ioo a b =ᵐ[μ] Ioo a b),
    ← stieltjesOfMonotoneContinuous_measure_Ioc_eq_Ioo, StieltjesFunction.measure_Ioc]
  simp only [stieltjesOfMonotoneContinuous_apply, ENNReal.ofReal_pos, sub_pos]

/-- Strict positivity equivalence on `Icc a b` when `0 < g y` on `Ioo a b`. -/
theorem setIntegral_stieltjesOfMonotoneContinuous_Icc_pos_iff {g : ℝ → ℝ} {a b : ℝ}
    (hg_int : IntegrableOn g (Icc a b) (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)
    (hg_pos : ∀ y ∈ Ioo a b, 0 < g y) :
    0 < ∫ y in Icc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure ↔
      m a < m b := by
  rw [setIntegral_stieltjesOfMonotoneContinuous_Icc_eq_Ioc]
  exact setIntegral_stieltjesOfMonotoneContinuous_Ioc_pos_iff hm_mono hm_cont
    (hg_int.mono_set Ioc_subset_Icc_self) hg_pos

end NonatomicPositivity

/-! ### Convex-envelope Stieltjes change of variables -/

private lemma exists_uniform_grid_partition {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ (N : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = a ∧ t N = b ∧ (∀ k ≤ N, t k ∈ Icc a b) ∧
      (∀ k, t (k + 1) - t k < δ) ∧ (∀ k, t k < t (k + 1)) ∧
      (⋃ k ∈ Finset.range N, Ioc (t k) (t (k + 1))) = Ioc a b ∧
      Set.PairwiseDisjoint (↑(Finset.range N)) (fun k ↦ Ioc (t k) (t (k + 1))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0; obtain rfl : N = 0 := by omega
    have : 0 < (b - a) / δ := div_pos (sub_pos.mpr hab) hδ; simp at hN; linarith
  let h : ℝ := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN_pos)
  have hh_lt : h < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]; linarith [(div_lt_iff₀ hδ).mp hN]
  let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have ht_mono : Monotone t := fun _ _ hij ↦ by dsimp [t]; gcongr
  have ht0 : t 0 = a := by simp [t]
  have htN : t N = b := by
    dsimp [t, h]; have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'; field_simp; ring
  have hstep : ∀ k, t (k + 1) - t k = h := fun k ↦ by dsimp [t]; push_cast; ring
  exact ⟨N, t, ht_mono, ht0, htN,
    fun k hk ↦ by simpa only [ht0, htN] using ht_mono.mapsTo_Icc ⟨Nat.zero_le k, hk⟩,
    fun k ↦ by rw [hstep]; exact hh_lt, fun k ↦ by linarith [hstep k],
    by simpa [Finset.mem_range, ht0, htN] using ht_mono.biUnion_Ico_Ioc_map_succ 0 N,
    ht_mono.pairwise_disjoint_on_Ioc_succ.set_pairwise _⟩

private lemma stieltjesOfMonotoneContinuous_measureReal_Ioc {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf_cont : Continuous f) {x y : ℝ} (hxy : x ≤ y) :
    (stieltjesOfMonotoneContinuous f hf_mono hf_cont).measure.real (Ioc x y) = f y - f x := by
  rw [measureReal_def, StieltjesFunction.measure_Ioc, stieltjesOfMonotoneContinuous_apply,
    stieltjesOfMonotoneContinuous_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr (hf_mono hxy))]

/-- **Convex-envelope Stieltjes representation**: if `m` is continuous and monotone, `G` is
antitone and right-continuous, and `F` satisfies the global envelope / subgradient inequality
`F z₂ - m z₁ * G z₂ ≤ F z₁ - m z₁ * G z₁` for all `z₁, z₂`, then for every `z₁ ≤ z₂`,
`F z₂ - F z₁ = - ∫ z in Ioc z₁ z₂, m z ∂μ_{-G}`. -/
theorem sub_eq_neg_setIntegral_of_subgradient_le
    {F m G : ℝ → ℝ} (hm_mono : Monotone m) (hm_cont : Continuous m)
    (hG_anti : Antitone G) (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z)
    (hsub : ∀ z₁ z₂, F z₂ - m z₁ * G z₂ ≤ F z₁ - m z₁ * G z₁)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    F z₂ - F z₁ =
      -∫ z in Ioc z₁ z₂, m z ∂(stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp
  let μ := (stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure
  have hD_nonneg : 0 ≤ G z₁ - G z₂ := sub_nonneg.mpr (hG_anti hz)
  suffices h : |(F z₁ - F z₂) - ∫ z in Ioc z₁ z₂, m z ∂μ| = 0 by linarith [abs_eq_zero.mp h]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hm_cont.continuousOn (s := Icc z₁ z₂)))
    (ε / (G z₁ - G z₂ + 1)) (by positivity)
  obtain ⟨N, t, ht_mono, ht0, htN, ht_mem, hstep_lt, _, hcover, hdisj⟩ :=
    exists_uniform_grid_partition hlt hδ
  have hm_int_k : ∀ k ∈ Finset.range N, IntegrableOn m (Ioc (t k) (t (k + 1))) μ := fun k hk ↦
    ((hm_cont.continuousOn.integrableOn_Icc (μ := μ)).mono_set Ioc_subset_Icc_self).mono_set
      (Ioc_subset_Ioc (ht_mem k (Finset.mem_range.mp hk).le).1
        (ht_mem (k + 1) (Finset.mem_range.mp hk)).2)
  rw [show F z₁ - F z₂ = ∑ k ∈ Finset.range N, (F (t k) - F (t (k + 1))) by
        simpa [ht0, htN] using (Finset.sum_range_sub' (fun k ↦ F (t k)) N).symm,
    ← hcover, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc) hdisj hm_int_k,
    ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range N,
          |(F (t k) - F (t (k + 1))) - ∫ z in Ioc (t k) (t (k + 1)), m z ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (ε / (G z₁ - G z₂ + 1)) * (G (t k) - G (t (k + 1))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkN := Finset.mem_range.mp hk
        have htk := ht_mono (Nat.le_succ k)
        have hdG : 0 ≤ G (t k) - G (t (k + 1)) := sub_nonneg.mpr (hG_anti htk)
        have hmeas_k : μ.real (Ioc (t k) (t (k + 1))) = G (t k) - G (t (k + 1)) := by
          rw [measureReal_def, stieltjesOfAntitoneRightCont_measure_Ioc, ENNReal.toReal_ofReal hdG]
        have hfin_k : μ (Ioc (t k) (t (k + 1))) ≠ ∞ := by simp [μ]
        have hI_lo : m (t k) * (G (t k) - G (t (k + 1))) ≤
            ∫ z in Ioc (t k) (t (k + 1)), m z ∂μ := by
          simpa [setIntegral_const, smul_eq_mul, hmeas_k, mul_comm] using
            setIntegral_mono_on (integrableOn_const hfin_k) (hm_int_k k hk)
              measurableSet_Ioc fun _ hz ↦ hm_mono hz.1.le
        have hI_hi : ∫ z in Ioc (t k) (t (k + 1)), m z ∂μ ≤
            m (t (k + 1)) * (G (t k) - G (t (k + 1))) := by
          simpa [setIntegral_const, smul_eq_mul, hmeas_k, mul_comm] using
            setIntegral_mono_on (hm_int_k k hk) (integrableOn_const hfin_k)
              measurableSet_Ioc fun _ hz ↦ hm_mono hz.2
        have hosc : m (t (k + 1)) - m (t k) ≤ ε / (G z₁ - G z₂ + 1) := by
          have hmd := huc _ (ht_mem (k + 1) hkN) _ (ht_mem k hkN.le)
            (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htk)]; exact hstep_lt k)
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm_mono htk))] at hmd; exact hmd.le
        rw [abs_le]; constructor <;> nlinarith [hsub (t k) (t (k + 1)), hsub (t (k + 1)) (t k)]
    _ = (ε / (G z₁ - G z₂ + 1)) * (G z₁ - G z₂) := by
        rw [← Finset.mul_sum]; congr 1
        simpa [ht0, htN] using Finset.sum_range_sub' (fun k ↦ G (t k)) N
    _ ≤ (ε / (G z₁ - G z₂ + 1)) * (G z₁ - G z₂ + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-! ### Weak and uniform-convergence passage for Stieltjes integrals -/

private lemma exists_uniform_grid_oscillation_split
    {a b C ε M : ℝ} (hab : a < b) (hC : 0 ≤ C) (hε : 0 < ε) (hM : 0 < M)
    {m : ℝ → ℝ} (hm_mono : Monotone m) (hm_cont : Continuous m)
    {g : ℝ → ℝ} (hg_bd : ∀ y ∈ Icc a b, |g y| ≤ C)
    (hg_ae_cont : ∀ᵐ y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure.restrict
      (Icc a b), ContinuousAt g y) :
    ∃ (N : ℕ) (t : ℕ → ℝ), (∀ k ≤ N, t k ∈ Icc a b) ∧ (∀ k, t k < t (k + 1)) ∧
      (⋃ k ∈ Finset.range N, Ioc (t k) (t (k + 1))) = Ioc a b ∧
      Set.PairwiseDisjoint (↑(Finset.range N)) (fun k ↦ Ioc (t k) (t (k + 1))) ∧
      (∑ k ∈ Finset.range N,
        (sSup (g '' Ioc (t k) (t (k + 1))) - sInf (g '' Ioc (t k) (t (k + 1)))) *
          (m (t (k + 1)) - m (t k))) < ε / 2 * ((m b - m a) / M + 1) := by
  classical
  let μ := (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure
  set D : Set ℝ := {y ∈ Icc a b | ¬ ContinuousAt g y}
  have hD_null : μ D = 0 := by
    rw [show D = {y | ¬ ContinuousAt g y} ∩ Icc a b by ext y; simp [D, and_comm],
      ← Measure.restrict_apply' measurableSet_Icc]
    exact ae_iff.mp hg_ae_cont
  have hη_pos : 0 < ε / (2 * (2 * C + 1)) := by positivity
  obtain ⟨U, hDU, hU_open, hU_lt⟩ := D.exists_isOpen_lt_of_lt
    (ENNReal.ofReal (ε / (2 * (2 * C + 1)))) (by rw [hD_null]; exact ENNReal.ofReal_pos.mpr hη_pos)
  let K : Set ℝ := Icc a b \ U
  have hrad_ex : ∀ x : ℝ, ∃ r > 0, x ∈ K → ∀ y, |y - x| < r → |g y - g x| < ε / (4 * M) := by
    intro x; by_cases hx : x ∈ K
    · obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.mp
        (show ContinuousAt g x by by_contra hnc; exact hx.2 (hDU ⟨hx.1, hnc⟩))
        (ε / (4 * M)) (by positivity)
      exact ⟨r, hr, fun _ y hy ↦ by
        simpa [Real.dist_eq] using hb (by simpa [Real.dist_eq] using hy)⟩
    · exact ⟨1, one_pos, fun h ↦ (hx h).elim⟩
  choose rad hrad_pos hrad_osc using hrad_ex
  have hK_comp : IsCompact K := isCompact_Icc.diff hU_open
  obtain ⟨F, hFK, hF_fin, hKF⟩ := hK_comp.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball (x := x) (ε := rad x / 2))
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (hrad_pos x))⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ : ∃ δ₁ > 0, ∀ x ∈ F, δ₁ ≤ rad x / 2 := by
    by_cases hFne : hF_fin.toFinset.Nonempty
    · let S := hF_fin.toFinset.image fun x ↦ rad x / 2
      obtain ⟨x, _, hxeq⟩ := Finset.mem_image.mp (Finset.min'_mem S (hFne.image _))
      exact ⟨S.min' (hFne.image _), hxeq ▸ half_pos (hrad_pos x), fun y hyF ↦
        Finset.min'_le S _ (Finset.mem_image_of_mem _ (hF_fin.mem_toFinset.mpr hyF))⟩
    · exact ⟨1, one_pos, fun x hxF ↦ (hFne ⟨x, hF_fin.mem_toFinset.mpr hxF⟩).elim⟩
  obtain ⟨N, t, _, ht0, htN, ht_mem, hstep_lt, ht_lt, hcover, hdisj⟩ :=
    exists_uniform_grid_partition hab hδ₁_pos
  refine ⟨N, t, ht_mem, ht_lt, hcover, hdisj, ?_⟩
  let cell : ℕ → Set ℝ := fun k ↦ Ioc (t k) (t (k + 1))
  have hcell_ne : ∀ k, (cell k).Nonempty := fun k ↦ ⟨t (k + 1), ht_lt k, le_rfl⟩
  have hcell_sub : ∀ k < N, cell k ⊆ Icc a b := fun k hk _ hy ↦
    ⟨(ht_mem k hk.le).1.trans hy.1.le, hy.2.trans (ht_mem (k + 1) hk).2⟩
  let good : Finset ℕ := (Finset.range N).filter fun k ↦ (cell k ∩ K).Nonempty
  let bad : Finset ℕ := (Finset.range N).filter fun k ↦ ¬ (cell k ∩ K).Nonempty
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k ↦ (cell k ∩ K).Nonempty)]
  have hgood : ∑ k ∈ good, (sSup (g '' cell k) - sInf (g '' cell k)) * (m (t (k + 1)) - m (t k)) ≤
      (ε / (2 * M)) * (m b - m a) :=
    calc _ ≤ ∑ k ∈ good, (ε / (2 * M)) * (m (t (k + 1)) - m (t k)) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_
            (sub_nonneg.mpr (hm_mono (ht_lt k).le))
          obtain ⟨z, hzI, hzK⟩ := (Finset.mem_filter.mp hk).2
          obtain ⟨x₀, hx₀F, hx₀_ball⟩ := mem_iUnion₂.mp (hKF hzK)
          have hball : ∀ w ∈ cell k, |g w - g x₀| < ε / (4 * M) := fun w hw ↦
            hrad_osc x₀ (hFK hx₀F) w (by
              have hzw : |w - z| < δ₁ := abs_lt.mpr
                ⟨by linarith [hw.1, hzI.2, hstep_lt k], by linarith [hw.2, hzI.1, hstep_lt k]⟩
              have hzx₀ : |z - x₀| < rad x₀ / 2 := by
                simpa [Real.dist_eq] using Metric.mem_ball.mp hx₀_ball
              have := abs_add_le (w - z) (z - x₀)
              rw [sub_add_sub_cancel] at this; linarith [hδ₁_le x₀ hx₀F])
          have := le_csInf ((hcell_ne k).image g)
            (fun _ ⟨w, hw, hweq⟩ ↦ by linarith [hweq, (abs_lt.mp (hball w hw)).1] :
              ∀ y ∈ g '' cell k, g x₀ - ε / (4 * M) ≤ y)
          have := csSup_le ((hcell_ne k).image g)
            (fun _ ⟨w, hw, hweq⟩ ↦ by linarith [hweq, (abs_lt.mp (hball w hw)).2] :
              ∀ y ∈ g '' cell k, y ≤ g x₀ + ε / (4 * M))
          have : ε / (4 * M) + ε / (4 * M) = ε / (2 * M) := by field_simp; ring
          linarith
      _ = (ε / (2 * M)) * ∑ k ∈ good, (m (t (k + 1)) - m (t k)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / (2 * M)) * ∑ k ∈ Finset.range N, (m (t (k + 1)) - m (t k)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun k _ _ ↦ sub_nonneg.mpr (hm_mono (ht_lt k).le))
            (by positivity)
      _ = (ε / (2 * M)) * (m b - m a) := by
          congr 1; simpa [ht0, htN] using Finset.sum_range_sub (fun k ↦ m (t k)) N
  have hbad : ∑ k ∈ bad, (sSup (g '' cell k) - sInf (g '' cell k)) * (m (t (k + 1)) - m (t k)) <
      ε / 2 := by
    have hbad_sub : (⋃ k ∈ bad, cell k) ⊆ U := fun y hy ↦ by
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy; by_contra hyU
      exact (Finset.mem_filter.mp hk).2
        ⟨y, hyk, hcell_sub k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1) hyk, hyU⟩
    have hpos : 2 * C + 1 ≠ 0 := by positivity
    calc _ ≤ ∑ k ∈ bad, (2 * C) * μ.real (cell k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          rw [stieltjesOfMonotoneContinuous_measureReal_Ioc hm_mono hm_cont (ht_lt k).le]
          refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hm_mono (ht_lt k).le))
          have := le_csInf ((hcell_ne k).image g)
            (fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ (abs_le.mp (hg_bd w (hcell_sub k hkN hw))).1 :
              ∀ y ∈ g '' cell k, -C ≤ y)
          have := csSup_le ((hcell_ne k).image g)
            (fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ (abs_le.mp (hg_bd w (hcell_sub k hkN hw))).2 :
              ∀ y ∈ g '' cell k, y ≤ C)
          linarith
      _ = (2 * C) * ∑ k ∈ bad, μ.real (cell k) := (Finset.mul_sum _ _ _).symm
      _ = (2 * C) * μ.real (⋃ k ∈ bad, cell k) := by
          rw [measureReal_biUnion_finset (hdisj.subset (Finset.filter_subset _ _))
            (fun _ _ ↦ measurableSet_Ioc) (fun _ _ ↦ by simp [μ, StieltjesFunction.measure_Ioc])]
      _ ≤ (2 * C) * μ.real U := mul_le_mul_of_nonneg_left
            (measureReal_mono hbad_sub (hU_lt.trans ENNReal.ofReal_lt_top).ne) (by positivity)
      _ ≤ (2 * C) * (ε / (2 * (2 * C + 1))) := by
          gcongr; rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη_pos.le hU_lt.le
      _ < (2 * C + 1) * (ε / (2 * (2 * C + 1))) := by gcongr; linarith
      _ = ε / 2 := by rw [mul_div_assoc', mul_comm (2 * C + 1) ε, mul_div_mul_right _ _ hpos]
  have hrhs : ε / (2 * M) * (m b - m a) + ε / 2 = ε / 2 * ((m b - m a) / M + 1) := by ring
  linarith

section WeakConvergence

variable {ι : Type*} {l : Filter ι} {a b : ℝ} {m : ℝ → ℝ}
  (hm_mono : Monotone m) (hm_cont : Continuous m)
  {m_n : ι → ℝ → ℝ} (hm_n_mono : ∀ n, Monotone (m_n n)) (hm_n_cont : ∀ n, Continuous (m_n n))
  (hm_pt : ∀ x ∈ Icc a b, Tendsto (fun n ↦ m_n n x) l (𝓝 (m x)))
include hm_pt

/-- **Portmanteau Stieltjes convergence for bounded `μ_m`-a.e.-continuous integrands**: if
continuous monotone `m_n → m` pointwise on `[a, b]`, `g` is bounded on `[a, b]` and continuous
`μ_m`-a.e. on `[a, b]`, and `g` is integrable on `Ioc a b` against `μ_m` and eventually `μ_{m_n}`,
then `∫ y in Ioc a b, g y ∂μ_{m_n} → ∫ y in Ioc a b, g y ∂μ_m`. -/
theorem tendsto_setIntegral_stieltjesOfMonotoneContinuous_of_ae_continuousAt
    {C : ℝ} {g : ℝ → ℝ} (hg_bd : ∀ y ∈ Icc a b, |g y| ≤ C)
    (hg_ae_cont : ∀ᵐ y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure.restrict
      (Icc a b), ContinuousAt g y)
    (hg_int : IntegrableOn g (Ioc a b) (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)
    (hg_int_n : ∀ᶠ n in l, IntegrableOn g (Ioc a b)
      (stieltjesOfMonotoneContinuous (m_n n) (hm_n_mono n) (hm_n_cont n)).measure) :
    Tendsto (fun n ↦ ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous (m_n n)
      (hm_n_mono n) (hm_n_cont n)).measure) l
      (𝓝 (∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba, tendsto_const_nhds]
  have hC : 0 ≤ C := (abs_nonneg (g a)).trans (hg_bd a (left_mem_Icc.mpr hab.le))
  rw [Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := m b - m a + 1
  have hM_pos : 0 < M := by have : 0 ≤ m b - m a := sub_nonneg.mpr (hm_mono hab.le); linarith
  obtain ⟨N, t, ht_mem, ht_lt, hcover, hdisj, hosc_sum⟩ :=
    exists_uniform_grid_oscillation_split hab hC (half_pos hε) hM_pos hm_mono hm_cont hg_bd
      hg_ae_cont
  let uVal : ℕ → ℝ := fun k ↦ sInf (g '' Ioc (t k) (t (k + 1)))
  let vVal : ℕ → ℝ := fun k ↦ sSup (g '' Ioc (t k) (t (k + 1)))
  have hcell_sub : ∀ k < N, Ioc (t k) (t (k + 1)) ⊆ Icc a b := fun k hk _ hy ↦
    ⟨(ht_mem k hk.le).1.trans hy.1.le, hy.2.trans (ht_mem (k + 1) hk).2⟩
  have hsand : ∀ (f : ℝ → ℝ) (hf_mono : Monotone f) (hf_cont : Continuous f),
      IntegrableOn g (Ioc a b) (stieltjesOfMonotoneContinuous f hf_mono hf_cont).measure →
      (∑ k ∈ Finset.range N, uVal k * (f (t (k + 1)) - f (t k))) ≤
        ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous f hf_mono hf_cont).measure ∧
      ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous f hf_mono hf_cont).measure ≤
        ∑ k ∈ Finset.range N, vVal k * (f (t (k + 1)) - f (t k)) := by
    intro f hf_mono hf_cont hf_int
    let ν := (stieltjesOfMonotoneContinuous f hf_mono hf_cont).measure
    have hf_int_k : ∀ k ∈ Finset.range N, IntegrableOn g (Ioc (t k) (t (k + 1))) ν := fun k hk ↦
      hf_int.mono_set (Ioc_subset_Ioc (ht_mem k (Finset.mem_range.mp hk).le).1
        (ht_mem (k + 1) (Finset.mem_range.mp hk)).2)
    rw [← hcover, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc) hdisj hf_int_k]
    have hfin : ∀ k, ν (Ioc (t k) (t (k + 1))) ≠ ∞ := fun _ ↦ by
      simp [ν, StieltjesFunction.measure_Ioc]
    constructor <;> refine Finset.sum_le_sum fun k hk ↦ ?_
    · have hlo : BddBelow (g '' Ioc (t k) (t (k + 1))) := ⟨-C, by rintro _ ⟨w, hw, rfl⟩; exact
        (abs_le.mp (hg_bd w (hcell_sub k (Finset.mem_range.mp hk) hw))).1⟩
      have h1 := setIntegral_mono_on (integrableOn_const (hfin k)) (hf_int_k k hk) measurableSet_Ioc
        fun y hy ↦ csInf_le hlo ⟨y, hy, rfl⟩
      rwa [setIntegral_const, smul_eq_mul,
        stieltjesOfMonotoneContinuous_measureReal_Ioc hf_mono hf_cont (ht_lt k).le, mul_comm] at h1
    · have hhi : BddAbove (g '' Ioc (t k) (t (k + 1))) := ⟨C, by rintro _ ⟨w, hw, rfl⟩; exact
        (abs_le.mp (hg_bd w (hcell_sub k (Finset.mem_range.mp hk) hw))).2⟩
      have h1 := setIntegral_mono_on (hf_int_k k hk) (integrableOn_const (hfin k)) measurableSet_Ioc
        fun y hy ↦ le_csSup hhi ⟨y, hy, rfl⟩
      rwa [setIntegral_const, smul_eq_mul,
        stieltjesOfMonotoneContinuous_measureReal_Ioc hf_mono hf_cont (ht_lt k).le, mul_comm] at h1
  have hgap : (∑ k ∈ Finset.range N, vVal k * (m (t (k + 1)) - m (t k))) -
      (∑ k ∈ Finset.range N, uVal k * (m (t (k + 1)) - m (t k))) < ε / 2 := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← sub_mul]
    have hdiv : (m b - m a) / M ≤ 1 := (div_le_one hM_pos).mpr (by dsimp [M]; linarith)
    exact hosc_sum.trans_le (by nlinarith)
  have hstep_lim : ∀ c : ℕ → ℝ, Tendsto
      (fun n ↦ ∑ k ∈ Finset.range N, c k * (m_n n (t (k + 1)) - m_n n (t k))) l
      (𝓝 (∑ k ∈ Finset.range N, c k * (m (t (k + 1)) - m (t k)))) := fun c ↦ by
    suffices ∀ j ≤ N, Tendsto
        (fun n ↦ ∑ k ∈ Finset.range j, c k * (m_n n (t (k + 1)) - m_n n (t k))) l
        (𝓝 (∑ k ∈ Finset.range j, c k * (m (t (k + 1)) - m (t k)))) from this N le_rfl
    intro j; induction j with
    | zero => intro _; simpa using tendsto_const_nhds
    | succ j ih =>
      intro hj; simpa [Finset.sum_range_succ] using (ih (Nat.le_of_succ_le hj)).add
        (tendsto_const_nhds.mul ((hm_pt _ (ht_mem (j + 1) hj)).sub
          (hm_pt _ (ht_mem j (Nat.le_of_succ_le hj)))))
  have hI_sand := hsand m hm_mono hm_cont hg_int
  filter_upwards [hg_int_n, Metric.tendsto_nhds.mp (hstep_lim uVal) (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp (hstep_lim vVal) (ε / 2) (by positivity)] with n hn_int hn_L hn_U
  have hIn_sand := hsand (m_n n) (hm_n_mono n) (hm_n_cont n) hn_int
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(abs_lt.mp hn_L).1, (abs_lt.mp hn_U).2]

/-- **Stieltjes convergence for a fixed continuous integrand**: if continuous monotone `m_n → m`
pointwise on `[a, b]` along `l`, then for every `g` continuous on `[a, b]`,
`∫ y in Ioc a b, g y ∂μ_{m_n} → ∫ y in Ioc a b, g y ∂μ_m`. -/
theorem tendsto_setIntegral_stieltjesOfMonotoneContinuous_of_continuousOn
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n ↦ ∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous (m_n n)
      (hm_n_mono n) (hm_n_cont n)).measure) l
      (𝓝 (∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba, tendsto_const_nhds]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hg_ae : ∀ᵐ y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure.restrict (Icc a b),
      ContinuousAt g y := by
    let μ := (stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure
    have hae : ∀ᵐ y ∂μ.restrict (Icc a b), y ∈ Ioo a b := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc)]
      exact ae_restrict_mem measurableSet_Ioo
    exact hae.mono fun _ hy ↦ hg.continuousAt (Icc_mem_nhds hy.1 hy.2)
  exact tendsto_setIntegral_stieltjesOfMonotoneContinuous_of_ae_continuousAt
    hm_mono hm_cont hm_n_mono hm_n_cont hm_pt (C := C)
    (fun y hy ↦ by simpa [Real.norm_eq_abs] using hC y hy) hg_ae
    ((hg.integrableOn_Icc (μ := _)).mono_set Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun _ ↦
      (hg.integrableOn_Icc (μ := _)).mono_set Ioc_subset_Icc_self)

/-- **Uniform-integrand Stieltjes convergence**: if continuous monotone `m_n → m` pointwise on
`[a, b]`, `g_n → g` uniformly on `[a, b]` with `g` continuous on `[a, b]`, and `g_n n` is eventually
integrable on `Ioc a b` against `μ_{m_n}`, then
`∫ y in Ioc a b, g_n n y ∂μ_{m_n} → ∫ y in Ioc a b, g y ∂μ_m`. -/
theorem tendsto_setIntegral_stieltjesOfMonotoneContinuous_of_tendstoUniformlyOn
    {g_n : ι → ℝ → ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hg_unif : TendstoUniformlyOn g_n g l (Icc a b))
    (hg_int : ∀ᶠ n in l, IntegrableOn (g_n n) (Ioc a b)
      (stieltjesOfMonotoneContinuous (m_n n) (hm_n_mono n) (hm_n_cont n)).measure) :
    Tendsto (fun n ↦ ∫ y in Ioc a b, g_n n y ∂(stieltjesOfMonotoneContinuous (m_n n)
      (hm_n_mono n) (hm_n_cont n)).measure) l
      (𝓝 (∫ y in Ioc a b, g y ∂(stieltjesOfMonotoneContinuous m hm_mono hm_cont).measure)) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba, tendsto_const_nhds]
  let μ_n : ι → Measure ℝ := fun n ↦
    (stieltjesOfMonotoneContinuous (m_n n) (hm_n_mono n) (hm_n_cont n)).measure
  have hbase := tendsto_setIntegral_stieltjesOfMonotoneContinuous_of_continuousOn
    hm_mono hm_cont hm_n_mono hm_n_cont hm_pt hg
  rw [Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := m b - m a + 1
  have hM_pos : 0 < M := by have : 0 ≤ m b - m a := sub_nonneg.mpr (hm_mono hab.le); linarith
  filter_upwards [hg_int,
    (((hm_pt b (right_mem_Icc.mpr hab.le)).sub (hm_pt a (left_mem_Icc.mpr hab.le))).eventually
      (gt_mem_nhds (by simp [M] : m b - m a < M))).mono fun _ h ↦ h.le,
    Metric.tendsto_nhds.mp hbase (ε / 2) (by positivity),
    (Metric.tendstoUniformlyOn_iff.mp hg_unif (ε / (2 * M)) (by positivity)).mono
      fun n hn y hy ↦ by have h := hn y hy; rw [Real.dist_eq, abs_sub_comm] at h; exact h] with
        n hn_int hn_mass hn_base hn_unif
  have hfin : μ_n n (Ioc a b) < ∞ := by simp [μ_n, StieltjesFunction.measure_Ioc]
  have hdiff1 : |∫ y in Ioc a b, g_n n y ∂μ_n n - ∫ y in Ioc a b, g y ∂μ_n n| ≤ ε / 2 := by
    rw [← integral_sub hn_int ((hg.integrableOn_Icc (μ := μ_n n)).mono_set Ioc_subset_Icc_self)]
    have hnorm := norm_setIntegral_le_of_norm_le_const (f := fun y ↦ g_n n y - g y) hfin
      fun y hy ↦ by rw [Real.norm_eq_abs]; exact (hn_unif y (Ioc_subset_Icc_self hy)).le
    rw [Real.norm_eq_abs,
      stieltjesOfMonotoneContinuous_measureReal_Ioc (hm_n_mono n) (hm_n_cont n) hab.le] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hn_mass (by positivity)).trans_eq
      (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM_pos.ne']))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [abs_le.mp hdiff1, abs_lt.mp hn_base]

end WeakConvergence

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: `x ↦ -x` is antitone, càdlàg, and locally of bounded variation on `ℝ`. -/
theorem exists_isLocallyBV_isCadlag :
    ∃ h : ℝ → ℝ, IsLocallyBV h ∧ IsCadlag h ∧ h 0 ≠ h 1 :=
  ⟨fun x ↦ -x, Antitone.isLocallyBV (fun _ _ hxy ↦ neg_le_neg hxy), continuous_neg.isCadlag,
    by norm_num⟩

/-- Negative witness: `x ↦ if 0 < x then x⁻¹ else 0` is unbounded on `[0, 1]` and hence fails to
have locally bounded variation. -/
theorem exists_not_isLocallyBV : ∃ h : ℝ → ℝ, ¬ IsLocallyBV h := by
  let h : ℝ → ℝ := fun x ↦ if 0 < x then x⁻¹ else 0
  refine ⟨h, fun hbv ↦ ?_⟩
  obtain ⟨M, hM, _⟩ := ENNReal.lt_iff_exists_coe.mp (lt_top_iff_ne_top.mpr (hbv 0 1 zero_le_one))
  obtain ⟨n, hn⟩ := exists_nat_gt ((M : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle := eVariationOn.edist_le h (s := Icc 0 1) (x := 0) (y := ((n : ℝ) + 1)⁻¹)
    ⟨le_rfl, zero_le_one⟩ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top (hle.trans_eq hM)
  rw [ENNReal.coe_toReal, ← dist_edist, Real.dist_eq] at hreal
  simp only [h, lt_irrefl, ↓reduceIte, inv_pos.mpr hn_pos, inv_inv, zero_sub, abs_neg,
    abs_of_pos hn_pos] at hreal
  linarith

/-- Sharpness witness for atom contribution: the antitone right-continuous step function
`G(z) = 1` for `z < 0`, `G(z) = 0` for `z ≥ 0` has nonzero jump `-1` at `0` and unit Dirac atom
under `μ_{-G}`. -/
theorem exists_antitone_jump_ne_zero :
    ∃ (G : ℝ → ℝ) (hG_anti : Antitone G) (hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z),
      jump G 0 = -1 ∧
      (stieltjesOfAntitoneRightCont G hG_anti hG_rc).measure {0} = 1 := by
  let G : ℝ → ℝ := fun z ↦ if z < 0 then 1 else 0
  have hG_anti : Antitone G := fun x y hxy ↦ by dsimp [G]; split_ifs <;> linarith
  have hG_rc : ∀ z, ContinuousWithinAt G (Ici z) z := fun z ↦ by
    by_cases hz : z < 0
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds hz)) fun y hy ↦ by
          simp [G, show y < 0 from hy]) (by simp [G, hz])
    · exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset self_mem_nhdsWithin fun y hy ↦ by
          dsimp [G]; exact ite_eq_right_iff.mpr fun hlt ↦
            (not_lt.mpr ((not_lt.mp hz).trans hy) hlt).elim) (by simp [G, hz])
  have hlim : Function.leftLim G 0 = 1 := leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by simp [G, show y < 0 from hy]))
  refine ⟨G, hG_anti, hG_rc, by simp [jump_def, G, hlim], ?_⟩
  rw [stieltjesOfAntitoneRightCont_measure_singleton, hlim]; simp [G]

end MeasureTheory
