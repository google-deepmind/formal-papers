module

public import TauCeti.MeasureTheory.Function.Lp.Iterated

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Mixed-Norm Lebesgue Spaces and Anisotropic Hölder Inequalities

Given measure spaces `(α, μ)` and `(β, ν)` and exponents `q, r : ℝ≥0∞`, the mixed-norm
Lebesgue extended seminorm `MeasureTheory.eMixedLpNorm f q r μ ν` of a function
`f : α × β → ε` takes the `L^q(μ)` seminorm in the first (spatial) variable followed by the
`L^r(ν)` seminorm in the second (temporal) variable:
`‖f‖_{q, r; μ × ν} = ‖t ↦ ‖f (·, t)‖_{L^q(μ)}‖_{L^r(ν)}`.

This matches the standard anisotropic parabolic spaces `L^{q, r}(Q_T)` of
Ladyzhenskaya–Solonnikov–Ural'ceva.

## Main declarations

* `MeasureTheory.eMixedLpNorm`, `MeasureTheory.MemMixedLp`, `MeasureTheory.mixedLpNorm`.
* `MeasureTheory.eMixedLpNorm_swap`, `MeasureTheory.eMixedLpNorm_congr_ae`,
  `MeasureTheory.MemMixedLp.congr_ae`.
* `MeasureTheory.eMixedLpNorm_eq_eLpNorm_prod`, `MeasureTheory.memMixedLp_same_iff`.
* `MeasureTheory.eMixedLpNorm_enorm_rpow`, `MeasureTheory.eMixedLpNorm_norm_rpow`.
* `MeasureTheory.eMixedLpNorm_const_smul`, `MeasureTheory.eMixedLpNorm_neg`,
  `MeasureTheory.eMixedLpNorm_add_le`, `MeasureTheory.mixedLpNorm_add_le`,
  `MeasureTheory.mixedLpSubmodule`.
* `MeasureTheory.eMixedLpNorm_mono_measure`, `MeasureTheory.eMixedLpNorm_mono_ae`,
  `MeasureTheory.MemMixedLp.mono'`, `MeasureTheory.eMixedLpNorm_prod_smul`,
  `MeasureTheory.eMixedLpNorm_indicator_prod_le`, `MeasureTheory.eMixedLpNorm_indicator_set`.
* `MeasureTheory.eMixedLpNorm_mul_le`, `MeasureTheory.MemMixedLp.mul`,
  `MeasureTheory.mixedLpNorm_mul_le`, `MeasureTheory.MemMixedLp.integrable_mul`,
  `MeasureTheory.integral_abs_mul_le_mixedLpNorm_mul`,
  `MeasureTheory.abs_integral_mul_le_mixedLpNorm_mul`.
* `MeasureTheory.mixedLpSeparationWitness`,
  `MeasureTheory.memMixedLp_two_one_separationWitness`,
  `MeasureTheory.not_memMixedLp_two_two_separationWitness`.

## References

* Emilia Anna Alfano, Luisa Fattorusso, Lubomira Softova, *Boundedness of the solutions of a
  kind of nonlinear parabolic systems*, arXiv:2201.13166 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Defs

variable {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε] [ENorm ε]

/-- The **mixed-norm Lebesgue extended seminorm** `‖f‖_{q, r; μ × ν} : ℝ≥0∞` of `f : α × β → ε`,
taking the `L^q(μ)` seminorm in the first variable and the `L^r(ν)` seminorm in the second
variable: `eLpNorm (fun t ↦ eLpNorm (fun x ↦ f (x, t)) q μ) r ν`. -/
def eMixedLpNorm (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ eLpNorm (fun x ↦ f (x, t)) q μ) r ν

/-- Membership in the **mixed-norm Lebesgue space** `L^{q, r}(μ × ν)`: `f` is `μ.prod ν`-almost
everywhere strongly measurable and `eMixedLpNorm f q r μ ν < ∞`. -/
def MemMixedLp (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) : Prop :=
  AEStronglyMeasurable f (μ.prod ν) ∧ eMixedLpNorm f q r μ ν < ∞

/-- The **real-valued mixed-norm Lebesgue seminorm** `(eMixedLpNorm f q r μ ν).toReal`.
This equals `0` whenever `eMixedLpNorm f q r μ ν = ∞`. -/
def mixedLpNorm (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) : ℝ :=
  (eMixedLpNorm f q r μ ν).toReal

/-- Definitional unfolding of `MeasureTheory.eMixedLpNorm`. -/
theorem eMixedLpNorm_def (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    eMixedLpNorm f q r μ ν = eLpNorm (fun t ↦ eLpNorm (fun x ↦ f (x, t)) q μ) r ν := rfl

/-- Definitional unfolding of `MeasureTheory.mixedLpNorm`. -/
theorem mixedLpNorm_def (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    mixedLpNorm f q r μ ν = (eMixedLpNorm f q r μ ν).toReal := rfl

/-- Definitional unfolding of `MeasureTheory.MemMixedLp`. -/
theorem memMixedLp_def (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    MemMixedLp f q r μ ν ↔
      AEStronglyMeasurable f (μ.prod ν) ∧ eMixedLpNorm f q r μ ν < ∞ := Iff.rfl

@[simp, grind =]
theorem memMixedLp_iff {f : α × β → ε} {q r : ℝ≥0∞} {μ : Measure α} {ν : Measure β} :
    MemMixedLp f q r μ ν ↔
      AEStronglyMeasurable f (μ.prod ν) ∧ eMixedLpNorm f q r μ ν < ∞ := Iff.rfl

theorem MemMixedLp.aestronglyMeasurable {f : α × β → ε} {q r : ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedLp f q r μ ν) :
    AEStronglyMeasurable f (μ.prod ν) := hf.1

theorem MemMixedLp.eMixedLpNorm_lt_top {f : α × β → ε} {q r : ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedLp f q r μ ν) :
    eMixedLpNorm f q r μ ν < ∞ := hf.2

theorem MemMixedLp.eMixedLpNorm_ne_top {f : α × β → ε} {q r : ℝ≥0∞}
    {μ : Measure α} {ν : Measure β} (hf : MemMixedLp f q r μ ν) :
    eMixedLpNorm f q r μ ν ≠ ∞ := hf.2.ne

theorem ofReal_mixedLpNorm {f : α × β → ε} {q r : ℝ≥0∞} {μ : Measure α} {ν : Measure β}
    (hf : MemMixedLp f q r μ ν) :
    ENNReal.ofReal (mixedLpNorm f q r μ ν) = eMixedLpNorm f q r μ ν :=
  ENNReal.ofReal_toReal hf.eMixedLpNorm_ne_top

@[simp]
theorem mixedLpNorm_nonneg (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    0 ≤ mixedLpNorm f q r μ ν :=
  ENNReal.toReal_nonneg

/-- Rewriting `eMixedLpNorm (f ∘ Prod.swap)` directly in terms of section `eLpNorm`s of `f`,
bridging to `AEStronglyMeasurable.eLpNorm_prod_right` and `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm`.
-/
theorem eMixedLpNorm_swap (f : β × α → ε) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    eMixedLpNorm (f ∘ Prod.swap) q r μ ν =
      eLpNorm (fun t ↦ eLpNorm (fun x ↦ f (t, x)) q μ) r ν := rfl

end Defs

section BasicProps

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

section ESeminormedAddMonoid

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

@[to_fun (attr := simp) eMixedLpNorm_fun_zero]
theorem eMixedLpNorm_zero (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    eMixedLpNorm (0 : α × β → ε) q r μ ν = 0 := by
  simp [eMixedLpNorm_def]

@[to_fun (attr := simp) mixedLpNorm_fun_zero]
theorem mixedLpNorm_zero (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    mixedLpNorm (0 : α × β → ε) q r μ ν = 0 := by
  simp [mixedLpNorm_def]

end ESeminormedAddMonoid

section ZeroExponentsAndMeasures

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

@[simp]
theorem eMixedLpNorm_measure_zero_left (f : α × β → ε) (q r : ℝ≥0∞) (ν : Measure β) :
    eMixedLpNorm f q r 0 ν = 0 := by
  simp [eMixedLpNorm_def]

@[simp]
theorem eMixedLpNorm_measure_zero_right (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) :
    eMixedLpNorm f q r μ 0 = 0 := by
  simp [eMixedLpNorm_def]

@[simp]
theorem mixedLpNorm_measure_zero_left (f : α × β → ε) (q r : ℝ≥0∞) (ν : Measure β) :
    mixedLpNorm f q r 0 ν = 0 := by
  simp [mixedLpNorm_def]

@[simp]
theorem mixedLpNorm_measure_zero_right (f : α × β → ε) (q r : ℝ≥0∞) (μ : Measure α) :
    mixedLpNorm f q r μ 0 = 0 := by
  simp [mixedLpNorm_def]

@[simp]
theorem eMixedLpNorm_exponent_zero_left [SFinite μ] [SFinite ν] {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (r : ℝ≥0∞) :
    eMixedLpNorm f 0 r μ ν = 0 := by
  rw [eMixedLpNorm_def, eLpNorm_congr_ae (g := 0)]
  · exact eLpNorm_zero
  · filter_upwards [hf.prodMk_right] with t ht
    exact eLpNorm_exponent_zero ht

@[simp]
theorem mixedLpNorm_exponent_zero_left (f : α × β → ε) (r : ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    mixedLpNorm f 0 r μ ν = 0 := by
  rw [mixedLpNorm_def, eMixedLpNorm_def]
  set g : β → ℝ≥0∞ := fun t ↦ eLpNorm (fun x ↦ f (x, t)) 0 μ
  have hg_val : ∀ t, g t = 0 ∨ g t = ∞ := fun t ↦ by
    by_cases ht : AEStronglyMeasurable (fun x ↦ f (x, t)) μ
    · left; exact eLpNorm_exponent_zero ht
    · right; exact eLpNorm_of_not_aestronglyMeasurable ht
  by_cases hg : AEStronglyMeasurable g ν
  · rcases eq_or_ne r 0 with rfl | hr0
    · simp [eLpNorm_exponent_zero hg]
    · by_cases hzero : g =ᵐ[ν] 0
      · simp [eLpNorm_eq_zero_of_ae_zero hzero]
      · have hpos : ν {t | g t ≠ 0} ≠ 0 := by simpa [EventuallyEq, ae_iff] using hzero
        have hinf : eLpNorm g r ν = ∞ := by
          rcases eq_or_ne r ∞ with rfl | hrtop
          · rw [eLpNorm_exponent_top hg]
            by_contra hlt
            have hle : eLpNormEssSup g ν < ∞ := lt_top_iff_ne_top.2 hlt
            have hae : g =ᵐ[ν] 0 := by
              filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := ν)] with t ht
              rcases hg_val t with h0 | htop
              · exact h0
              · exfalso
                rw [eNorm_eq_self, htop] at ht
                exact hle.not_ge (top_le_iff.2 (top_le_iff.1 ht))
            exact hzero hae
          · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hg]
            have hlint : ∫⁻ t, ‖g t‖ₑ ^ r.toReal ∂ν = ∞ := by
              refine lintegral_eq_top_of_measure_eq_top_ne_zero
                (hg.aemeasurable.eNorm.pow_const _) ?_
              have hset : {t | ‖g t‖ₑ ^ r.toReal = ∞} = {t | g t ≠ 0} := by
                ext t
                rcases hg_val t with h0 | htop
                · simp [h0, hrpos]
                · simp [htop, hrpos]
              rwa [hset]
            rw [hlint, ENNReal.top_rpow_of_pos (one_div_pos.2 hrpos)]
        simp [hinf]
  · simp [eLpNorm_of_not_aestronglyMeasurable hg]

@[simp]
theorem mixedLpNorm_exponent_zero_right (f : α × β → ε) (q : ℝ≥0∞)
    (μ : Measure α) (ν : Measure β) :
    mixedLpNorm f q 0 μ ν = 0 := by
  rw [mixedLpNorm_def, eMixedLpNorm_def]
  by_cases hg : AEStronglyMeasurable (fun t ↦ eLpNorm (fun x ↦ f (x, t)) q μ) ν
  · simp [eLpNorm_exponent_zero hg]
  · simp [eLpNorm_of_not_aestronglyMeasurable hg]

end ZeroExponentsAndMeasures

section ContinuousENormProps

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

@[simp]
theorem eMixedLpNorm_exponent_zero_right [SFinite μ] [SFinite ν] {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (q : ℝ≥0∞) :
    eMixedLpNorm f q 0 μ ν = 0 :=
  eLpNorm_exponent_zero hf.eLpNorm_prod_left

end ContinuousENormProps

section CongruenceAndDiagonal

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

theorem eMixedLpNorm_congr_ae [SFinite μ] [SFinite ν] {f g : α × β → ε}
    (hfg : f =ᵐ[μ.prod ν] g) (q r : ℝ≥0∞) :
    eMixedLpNorm f q r μ ν = eMixedLpNorm g q r μ ν := by
  have hswap : (fun z : β × α ↦ f z.swap) =ᵐ[ν.prod μ] (fun z : β × α ↦ g z.swap) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
  refine eLpNorm_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with t ht
  exact eLpNorm_congr_ae ht

theorem mixedLpNorm_congr_ae [SFinite μ] [SFinite ν] {f g : α × β → ε}
    (hfg : f =ᵐ[μ.prod ν] g) (q r : ℝ≥0∞) :
    mixedLpNorm f q r μ ν = mixedLpNorm g q r μ ν := by
  simp only [mixedLpNorm_def, eMixedLpNorm_congr_ae hfg]

theorem memMixedLp_congr_ae [SFinite μ] [SFinite ν] {f g : α × β → ε}
    (hfg : f =ᵐ[μ.prod ν] g) (q r : ℝ≥0∞) :
    MemMixedLp f q r μ ν ↔ MemMixedLp g q r μ ν := by
  simp only [memMixedLp_iff, aestronglyMeasurable_congr hfg, eMixedLpNorm_congr_ae hfg]

theorem MemMixedLp.congr_ae [SFinite μ] [SFinite ν] {f g : α × β → ε} {q r : ℝ≥0∞}
    (hf : MemMixedLp f q r μ ν) (hfg : f =ᵐ[μ.prod ν] g) :
    MemMixedLp g q r μ ν :=
  (memMixedLp_congr_ae hfg q r).1 hf

end CongruenceAndDiagonal

section SameExponent

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- When the spatial and temporal exponents agree (`q = r`), the mixed norm on `μ.prod ν`
coincides with the isotropic `eLpNorm` on the product measure `μ.prod ν`. -/
theorem eMixedLpNorm_eq_eLpNorm_prod [SFinite μ] [SFinite ν] {f : α × β → ε}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (q : ℝ≥0∞) :
    eMixedLpNorm f q q μ ν = eLpNorm f q (μ.prod ν) := by
  rw [eMixedLpNorm_def]
  have h1 := (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (p := q) hf.prod_swap).symm
  have h2 := eLpNorm_comp_measurePreserving (p := q) hf Measure.measurePreserving_swap
  exact h1.trans h2

/-- Real-valued diagonal identification `mixedLpNorm f q q μ ν = lpNorm f q (μ.prod ν)`
for almost-everywhere strongly measurable functions. -/
theorem mixedLpNorm_eq_lpNorm_prod [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (q : ℝ≥0∞) :
    mixedLpNorm f q q μ ν = lpNorm f q (μ.prod ν) := by
  rw [mixedLpNorm_def, lpNorm, eMixedLpNorm_eq_eLpNorm_prod hf q]

/-- Diagonal membership characterization for nonzero exponents:
`MemMixedLp f q q μ ν ↔ MemLp f q (μ.prod ν)`. -/
theorem memMixedLp_same_iff [SFinite μ] [SFinite ν] {f : α × β → ε} {q : ℝ≥0∞} (hq : q ≠ 0) :
    MemMixedLp f q q μ ν ↔ MemLp f q (μ.prod ν) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [memLp_iff_eLpNorm_of_ne_zero hq, ← eMixedLpNorm_eq_eLpNorm_prod hf.1]
    exact hf.2
  · exact ⟨hf.aestronglyMeasurable, by
      rw [eMixedLpNorm_eq_eLpNorm_prod hf.aestronglyMeasurable]
      exact hf.eLpNorm_lt_top⟩

/-- Diagonal membership characterization on finite measure spaces for every exponent `q : ℝ≥0∞`:
`MemMixedLp f q q μ ν ↔ MemLp f q (μ.prod ν)`. -/
theorem memMixedLp_same_iff_of_isFiniteMeasure [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α × β → ε} {q : ℝ≥0∞} :
    MemMixedLp f q q μ ν ↔ MemLp f q (μ.prod ν) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [memLp_iff_eLpNorm_of_isFiniteMeasure, ← eMixedLpNorm_eq_eLpNorm_prod hf.1]
    exact hf.2
  · exact ⟨hf.aestronglyMeasurable, by
      rw [eMixedLpNorm_eq_eLpNorm_prod hf.aestronglyMeasurable]
      exact hf.eLpNorm_lt_top⟩

end SameExponent

section PowerLaw

/-- Power scaling law for `eMixedLpNorm` in terms of `‖f z‖ₑ ^ p`. -/
theorem eMixedLpNorm_enorm_rpow [SFinite μ] [SFinite ν] {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {f : α × β → ε} (hf : AEStronglyMeasurable f (μ.prod ν))
    {p : ℝ} (hp : 0 < p) (q r : ℝ≥0∞) :
    eMixedLpNorm (fun z ↦ ‖f z‖ₑ ^ p) q r μ ν =
      eMixedLpNorm f (ENNReal.ofReal p * q) (ENNReal.ofReal p * r) μ ν ^ p := by
  rw [eMixedLpNorm_def]
  have hsec : (fun t ↦ eLpNorm (fun x ↦ ‖f (x, t)‖ₑ ^ p) q μ) =ᵐ[ν]
      fun t ↦ eLpNorm (fun x ↦ f (x, t)) (q * ENNReal.ofReal p) μ ^ p := by
    filter_upwards [hf.prodMk_right] with t ht
    exact eLpNorm_eNorm_rpow (fun x ↦ f (x, t)) ht hp
  rw [eLpNorm_congr_ae hsec, eMixedLpNorm_def (f := f)]
  have hrhs := eLpNorm_eNorm_rpow (p := r)
    (fun t ↦ eLpNorm (fun x ↦ f (x, t)) (q * ENNReal.ofReal p) μ)
    (hf.eLpNorm_prod_left (p := q * ENNReal.ofReal p)) hp
  simpa only [eNorm_eq_self, mul_comm] using hrhs

/-- Power scaling law for `eMixedLpNorm` of `‖f z‖ ^ p`:
`eMixedLpNorm (fun z ↦ ‖f z‖ ^ p) q r μ ν =
eMixedLpNorm f (ENNReal.ofReal p * q) (ENNReal.ofReal p * r) μ ν ^ p` for `0 < p`. -/
theorem eMixedLpNorm_norm_rpow [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν))
    {p : ℝ} (hp : 0 < p) (q r : ℝ≥0∞) :
    eMixedLpNorm (fun z ↦ ‖f z‖ ^ p) q r μ ν =
      eMixedLpNorm f (ENNReal.ofReal p * q) (ENNReal.ofReal p * r) μ ν ^ p := by
  rw [eMixedLpNorm_def]
  have hsec : (fun t ↦ eLpNorm (fun x ↦ ‖f (x, t)‖ ^ p) q μ) =ᵐ[ν]
      fun t ↦ eLpNorm (fun x ↦ f (x, t)) (q * ENNReal.ofReal p) μ ^ p := by
    filter_upwards [hf.prodMk_right] with t ht
    exact eLpNorm_norm_rpow (fun x ↦ f (x, t)) ht hp
  rw [eLpNorm_congr_ae hsec, eMixedLpNorm_def (f := f)]
  have hrhs := eLpNorm_eNorm_rpow (p := r)
    (fun t ↦ eLpNorm (fun x ↦ f (x, t)) (q * ENNReal.ofReal p) μ)
    (hf.eLpNorm_prod_left (p := q * ENNReal.ofReal p)) hp
  simpa only [eNorm_eq_self, mul_comm] using hrhs

end PowerLaw

end BasicProps

section AlgebraicClosure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

section Neg

variable {E : Type*} [NormedAddCommGroup E]

@[simp]
theorem eMixedLpNorm_neg (f : α × β → E) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    eMixedLpNorm (-f) q r μ ν = eMixedLpNorm f q r μ ν := by
  simp only [eMixedLpNorm_def]
  congr 1; ext t
  exact eLpNorm_neg (fun x ↦ f (x, t)) q μ

@[simp]
theorem mixedLpNorm_neg (f : α × β → E) (q r : ℝ≥0∞) (μ : Measure α) (ν : Measure β) :
    mixedLpNorm (-f) q r μ ν = mixedLpNorm f q r μ ν := by
  simp [mixedLpNorm_def]

theorem MemMixedLp.neg {f : α × β → E} {q r : ℝ≥0∞} (hf : MemMixedLp f q r μ ν) :
    MemMixedLp (-f) q r μ ν :=
  ⟨hf.1.neg, by simpa using hf.2⟩

theorem memMixedLp_neg_iff {f : α × β → E} {q r : ℝ≥0∞} :
    MemMixedLp (-f) q r μ ν ↔ MemMixedLp f q r μ ν :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemMixedLp.neg⟩

end Neg

section SMul

theorem eMixedLpNorm_const_smul_le [SFinite μ] [SFinite ν] {𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (q r : ℝ≥0∞) :
    eMixedLpNorm (c • f) q r μ ν ≤ ‖c‖ₑ * eMixedLpNorm f q r μ ν := by
  rw [eMixedLpNorm_def, eMixedLpNorm_def]
  refine (eLpNorm_mono_eNorm (g := fun t ↦ ‖c‖ₑ * eLpNorm (fun x ↦ f (x, t)) q μ)
    ((hf.const_smul c).eLpNorm_prod_left (p := q)) fun t ↦ ?_).trans ?_
  · simp only [eNorm_eq_self, Pi.smul_apply]
    exact eLpNorm_const_smul_le (c := c) (f := fun x ↦ f (x, t))
  · rw [eLpNorm_const_mul_ennreal (hf.eLpNorm_prod_left (p := q))]

theorem eMixedLpNorm_const_smul [SFinite μ] [SFinite ν] {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (q r : ℝ≥0∞) :
    eMixedLpNorm (c • f) q r μ ν = ‖c‖ₑ * eMixedLpNorm f q r μ ν := by
  rw [eMixedLpNorm_def, eMixedLpNorm_def]
  simp only [Pi.smul_apply]
  have hsec : (fun t ↦ eLpNorm (fun x ↦ c • f (x, t)) q μ) =
      fun t ↦ ‖c‖ₑ * eLpNorm (fun x ↦ f (x, t)) q μ :=
    funext fun t ↦ eLpNorm_const_smul c (fun x ↦ f (x, t)) q μ
  rw [hsec, eLpNorm_const_mul_ennreal (hf.eLpNorm_prod_left (p := q))]

theorem mixedLpNorm_const_smul [SFinite μ] [SFinite ν] {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) (q r : ℝ≥0∞) :
    mixedLpNorm (c • f) q r μ ν = ‖c‖ * mixedLpNorm f q r μ ν := by
  simp only [mixedLpNorm_def, eMixedLpNorm_const_smul c hf q r, ENNReal.toReal_mul, toReal_eNorm]

theorem MemMixedLp.const_smul [SFinite μ] [SFinite ν] {𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : α × β → E} {q r : ℝ≥0∞} (hf : MemMixedLp f q r μ ν) (c : 𝕜) :
    MemMixedLp (c • f) q r μ ν :=
  ⟨hf.1.const_smul c,
    (eMixedLpNorm_const_smul_le c hf.1 q r).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩

end SMul

section Triangle

/-- Triangle inequality (Minkowski inequality) for `eMixedLpNorm` when `1 ≤ q` and `1 ≤ r`,
assuming `f + g` is almost-everywhere strongly measurable on `μ.prod ν`. -/
theorem eMixedLpNorm_add_le [SFinite μ] [SFinite ν] {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] [ContinuousAdd ε] {f g : α × β → ε} {q r : ℝ≥0∞}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hfg : AEStronglyMeasurable (f + g) (μ.prod ν)) :
    eMixedLpNorm (f + g) q r μ ν ≤ eMixedLpNorm f q r μ ν + eMixedLpNorm g q r μ ν := by
  rw [eMixedLpNorm_def, eMixedLpNorm_def, eMixedLpNorm_def]
  refine (eLpNorm_mono_eNorm (hfg.eLpNorm_prod_left (p := q)) fun t ↦ ?_).trans
    (eLpNorm_add_le hr)
  simp only [eNorm_eq_self, Pi.add_apply]
  exact eLpNorm_add_le (f := fun x ↦ f (x, t)) (g := fun x ↦ g (x, t)) hq

theorem MemMixedLp.zero {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {q r : ℝ≥0∞} : MemMixedLp (0 : α × β → ε) q r μ ν :=
  ⟨aestronglyMeasurable_zero, by simp⟩

theorem MemMixedLp.zero' {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {q r : ℝ≥0∞} : MemMixedLp (fun _ : α × β ↦ (0 : ε)) q r μ ν :=
  MemMixedLp.zero

theorem MemMixedLp.add [SFinite μ] [SFinite ν] {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] [ContinuousAdd ε] {f g : α × β → ε} {q r : ℝ≥0∞}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hf : MemMixedLp f q r μ ν) (hg : MemMixedLp g q r μ ν) :
    MemMixedLp (f + g) q r μ ν :=
  ⟨hf.1.add hg.1,
    (eMixedLpNorm_add_le hq hr (hf.1.add hg.1)).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

theorem MemMixedLp.sub [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    {f g : α × β → E} {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hf : MemMixedLp f q r μ ν) (hg : MemMixedLp g q r μ ν) :
    MemMixedLp (f - g) q r μ ν := by
  rw [sub_eq_add_neg]
  exact hf.add hq hr hg.neg

/-- Real-valued triangle inequality for `mixedLpNorm` when `1 ≤ q` and `1 ≤ r`. -/
theorem mixedLpNorm_add_le [SFinite μ] [SFinite ν] {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] [ContinuousAdd ε] {f g : α × β → ε} {q r : ℝ≥0∞}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hf : MemMixedLp f q r μ ν) (hg : MemMixedLp g q r μ ν) :
    mixedLpNorm (f + g) q r μ ν ≤ mixedLpNorm f q r μ ν + mixedLpNorm g q r μ ν := by
  rw [mixedLpNorm_def, mixedLpNorm_def, mixedLpNorm_def,
    ← ENNReal.toReal_add hf.eMixedLpNorm_ne_top hg.eMixedLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eMixedLpNorm_ne_top, hg.eMixedLpNorm_ne_top⟩)
    (eMixedLpNorm_add_le hq hr (hf.1.add hg.1))

/-- For `1 ≤ q` and `1 ≤ r`, functions in `MemMixedLp · q r μ ν` form a `𝕜`-submodule of
`α × β → E`. -/
def mixedLpSubmodule (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] : Submodule 𝕜 (α × β → E) where
  carrier := {f | MemMixedLp f q r μ ν}
  zero_mem' := MemMixedLp.zero
  add_mem' hf hg := hf.add hq hr hg
  smul_mem' c _ hf := hf.const_smul c

end Triangle

end AlgebraicClosure

section MonotonicityAndIndicators

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ μ' : Measure α} {ν ν' : Measure β}

section Monotonicity

theorem eMixedLpNorm_mono_measure [SFinite μ'] [SFinite ν'] {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {f : α × β → ε} (hf : AEStronglyMeasurable f (μ'.prod ν'))
    (hμ : μ' ≤ μ) (hν : ν' ≤ ν) (q r : ℝ≥0∞) :
    eMixedLpNorm f q r μ' ν' ≤ eMixedLpNorm f q r μ ν := by
  rw [eMixedLpNorm_def, eMixedLpNorm_def]
  refine (eLpNorm_mono_eNorm (hf.eLpNorm_prod_left (p := q)) fun t ↦ ?_).trans
    (eLpNorm_mono_measure _ hν)
  simpa only [eNorm_eq_self] using eLpNorm_mono_measure (fun x ↦ f (x, t)) hμ

theorem MemMixedLp.mono_measure [SFinite μ'] [SFinite ν'] [SFinite ν] {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {f : α × β → ε} {q r : ℝ≥0∞}
    (hf : MemMixedLp f q r μ ν) (hμ : μ' ≤ μ) (hν : ν' ≤ ν) :
    MemMixedLp f q r μ' ν' := by
  have hmeas : AEStronglyMeasurable f (μ'.prod ν') :=
    hf.1.mono_measure (Measure.prod_mono hμ hν)
  exact ⟨hmeas, (eMixedLpNorm_mono_measure hmeas hμ hν q r).trans_lt hf.2⟩

theorem eMixedLpNorm_mono_enorm_ae [SFinite μ] [SFinite ν] {ε ε' : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] [TopologicalSpace ε'] [ENorm ε'] {f : α × β → ε} {g : α × β → ε'}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ₑ ≤ ‖g z‖ₑ)
    (q r : ℝ≥0∞) :
    eMixedLpNorm f q r μ ν ≤ eMixedLpNorm g q r μ ν := by
  rw [eMixedLpNorm_def, eMixedLpNorm_def]
  have hswap : ∀ᵐ z ∂ν.prod μ, ‖f z.swap‖ₑ ≤ ‖g z.swap‖ₑ :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfg
  refine eLpNorm_mono_eNorm_ae (hf.eLpNorm_prod_left (p := q)) ?_
  filter_upwards [hf.prodMk_right, Measure.ae_ae_of_ae_prod hswap] with t ht htg
  simpa only [eNorm_eq_self, Prod.swap_prod_mk] using eLpNorm_mono_eNorm_ae ht htg

theorem eMixedLpNorm_mono_ae [SFinite μ] [SFinite ν] {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : α × β → E} {g : α × β → F}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ ‖g z‖)
    (q r : ℝ≥0∞) :
    eMixedLpNorm f q r μ ν ≤ eMixedLpNorm g q r μ ν :=
  eMixedLpNorm_mono_enorm_ae hf (by simpa only [eNorm_le_iff_norm_le] using hfg) q r

theorem eMixedLpNorm_mono_ae_real [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    {f : α × β → E} {g : α × β → ℝ} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ g z) (q r : ℝ≥0∞) :
    eMixedLpNorm f q r μ ν ≤ eMixedLpNorm g q r μ ν :=
  eMixedLpNorm_mono_ae hf
    (hfg.mono fun _ hx ↦ hx.trans ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)) q r

theorem MemMixedLp.of_le_enorm [SFinite μ] [SFinite ν] {ε ε' : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] [TopologicalSpace ε'] [ENorm ε'] {f : α × β → ε} {g : α × β → ε'}
    {q r : ℝ≥0∞} (hg : MemMixedLp g q r μ ν) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ₑ ≤ ‖g z‖ₑ) :
    MemMixedLp f q r μ ν :=
  ⟨hf, (eMixedLpNorm_mono_enorm_ae hf hfg q r).trans_lt hg.2⟩

theorem MemMixedLp.of_le [SFinite μ] [SFinite ν] {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : α × β → E} {g : α × β → F} {q r : ℝ≥0∞}
    (hg : MemMixedLp g q r μ ν) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfg : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ ‖g z‖) :
    MemMixedLp f q r μ ν :=
  ⟨hf, (eMixedLpNorm_mono_ae hf hfg q r).trans_lt hg.2⟩

theorem MemMixedLp.mono' [SFinite μ] [SFinite ν] {E : Type*} [NormedAddCommGroup E]
    {f : α × β → E} {g : α × β → ℝ} {q r : ℝ≥0∞}
    (hg : MemMixedLp g q r μ ν) (hf : AEStronglyMeasurable f (μ.prod ν))
    (h : ∀ᵐ z ∂μ.prod ν, ‖f z‖ ≤ g z) :
    MemMixedLp f q r μ ν :=
  ⟨hf, (eMixedLpNorm_mono_ae_real hf h q r).trans_lt hg.2⟩

end Monotonicity

section TensorAndIndicators

/-- Mixed `L^{q, r}` seminorm of a tensor product `(x, t) ↦ v t • u x` (or `u x * v t`
when `u` and `v` are real-valued). -/
theorem eMixedLpNorm_prod_smul {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] {u : α → E} {v : β → 𝕜}
    (hv : AEStronglyMeasurable v ν) (q r : ℝ≥0∞) :
    eMixedLpNorm (fun z : α × β ↦ v z.2 • u z.1) q r μ ν = eLpNorm u q μ * eLpNorm v r ν := by
  rw [eMixedLpNorm_def]
  have hsec : (fun t ↦ eLpNorm (fun x ↦ v t • u x) q μ) = fun t ↦ ‖v t‖ₑ * eLpNorm u q μ :=
    funext fun t ↦ eLpNorm_const_smul (v t) u q μ
  simp_rw [hsec, mul_comm _ (eLpNorm u q μ)]
  rw [eLpNorm_const_mul_ennreal hv.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hv, mul_comm]

/-- Mixed `L^{q, r}` seminorm of a scalar tensor product `z ↦ u z.1 * v z.2`. -/
theorem eMixedLpNorm_prod_mul {𝕜 : Type*} [NormedField 𝕜] {u : α → 𝕜} {v : β → 𝕜}
    (hv : AEStronglyMeasurable v ν) (q r : ℝ≥0∞) :
    eMixedLpNorm (fun z : α × β ↦ u z.1 * v z.2) q r μ ν = eLpNorm u q μ * eLpNorm v r ν := by
  have h := eMixedLpNorm_prod_smul (μ := μ) (u := u) (v := v) hv q r
  simpa only [smul_eq_mul, mul_comm (v _)] using h

/-- Mixed `L^{q, r}` bound for the indicator of a measurable rectangle `A ×ˢ B`, valid for all
exponents `q, r : ℝ≥0∞` (including `q = ∞` or `r = ∞`, where `(∞⁻¹).toReal = 0`). -/
theorem eMixedLpNorm_indicator_prod_le {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q r : ℝ≥0∞) :
    eMixedLpNorm ((A ×ˢ B).indicator fun _ ↦ (1 : ℝ)) q r μ ν ≤
      (μ A) ^ (q⁻¹).toReal * (ν B) ^ (r⁻¹).toReal := by
  rw [eMixedLpNorm_def]
  set c : ℝ≥0∞ := eLpNorm (A.indicator fun _ ↦ (1 : ℝ)) q μ
  have hsec : (fun t ↦ eLpNorm (fun x ↦ ((A ×ˢ B).indicator fun _ ↦ (1 : ℝ)) (x, t)) q μ) =
      B.indicator fun _ ↦ c := by
    ext t
    by_cases ht : t ∈ B
    · have hslice : (fun x ↦ ((A ×ˢ B).indicator fun _ ↦ (1 : ℝ)) (x, t)) =
          A.indicator fun _ ↦ (1 : ℝ) := by
        ext x; by_cases hx : x ∈ A <;> simp [hx, ht]
      simp only [Set.indicator_of_mem ht, hslice, c]
    · simp only [Set.indicator_of_notMem ht]
      have h0 : (fun x ↦ ((A ×ˢ B).indicator fun _ ↦ (1 : ℝ)) (x, t)) = 0 := by
        ext x; simp [Set.mem_prod, ht]
      rw [h0, eLpNorm_zero]
  rw [hsec]
  have hc_le : c ≤ (μ A) ^ (q⁻¹).toReal := by
    simpa [c, one_div, ENNReal.toReal_inv] using
      eLpNorm_indicator_const_le (1 : ℝ) q hA.nullMeasurableSet
  have houter : eLpNorm (B.indicator fun _ ↦ c) r ν ≤ c * (ν B) ^ (r⁻¹).toReal := by
    simpa [one_div, ENNReal.toReal_inv, eNorm_eq_self] using
      eLpNorm_indicator_const_le c r hB.nullMeasurableSet
  refine houter.trans ?_
  gcongr

/-- Exact integral formula for the mixed `L^{q, r}` norm of the indicator of a measurable set
`D ⊆ α × β` for finite positive exponents `0 < q < ∞` and `0 < r < ∞`:
`‖𝟏_D‖_{q, r} = (∫⁻ t, μ({x | (x, t) ∈ D}) ^ (r / q) ∂ν) ^ (1 / r)`. -/
theorem eMixedLpNorm_indicator_set [SFinite μ] {D : Set (α × β)} (hD : MeasurableSet D)
    {q r : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (hr0 : r ≠ 0) (hr : r ≠ ∞) :
    eMixedLpNorm (D.indicator fun _ ↦ (1 : ℝ)) q r μ ν =
      (∫⁻ t, (μ ((fun x ↦ (x, t)) ⁻¹' D)) ^ (r.toReal / q.toReal) ∂ν) ^ (1 / r.toReal) := by
  rw [eMixedLpNorm_def]
  have hsec : (fun t ↦ eLpNorm (fun x ↦ D.indicator (fun _ ↦ (1 : ℝ)) (x, t)) q μ) =
      fun t ↦ (μ ((fun x ↦ (x, t)) ⁻¹' D)) ^ (1 / q.toReal) := by
    ext t
    have hslice : (fun x ↦ D.indicator (fun _ ↦ (1 : ℝ)) (x, t)) =
        ((fun x ↦ (x, t)) ⁻¹' D).indicator (fun _ ↦ (1 : ℝ)) := rfl
    have hDm : MeasurableSet ((fun x ↦ (x, t)) ⁻¹' D) := measurable_prodMk_right hD
    rw [hslice, eLpNorm_indicator_const hDm.nullMeasurableSet hq0 hq, eNorm_one, one_mul]
  have hm : AEStronglyMeasurable (fun t ↦ (μ ((fun x ↦ (x, t)) ⁻¹' D)) ^ (1 / q.toReal)) ν :=
    ((measurable_measure_prodMk_right hD).pow_const _).aestronglyMeasurable
  rw [hsec, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr hm]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_eq_div]

end TensorAndIndicators

end MonotonicityAndIndicators

section AnisotropicHolder

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- **Anisotropic Hölder inequality** for `eMixedLpNorm`: for any `ENNReal.HolderTriple q₁ q₂ q`
and `ENNReal.HolderTriple r₁ r₂ r` (including `∞`),
`‖f * g‖_{q, r; μ × ν} ≤ ‖f‖_{q₁, r₁; μ × ν} * ‖g‖_{q₂, r₂; μ × ν}`. -/
theorem eMixedLpNorm_mul_le [SFinite μ] [SFinite ν] {𝕜 : Type*} [NormedRing 𝕜]
    {q₁ q₂ q r₁ r₂ r : ℝ≥0∞} [ENNReal.HolderTriple q₁ q₂ q] [ENNReal.HolderTriple r₁ r₂ r]
    {f g : α × β → 𝕜} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν)) :
    eMixedLpNorm (fun z ↦ f z * g z) q r μ ν ≤
      eMixedLpNorm f q₁ r₁ μ ν * eMixedLpNorm g q₂ r₂ μ ν := by
  rw [eMixedLpNorm_def, eMixedLpNorm_def, eMixedLpNorm_def]
  have hprod_meas : AEStronglyMeasurable (fun z ↦ f z * g z) (μ.prod ν) := hf.mul hg
  have hsec_le : ∀ᵐ t ∂ν, eLpNorm (fun x ↦ f (x, t) * g (x, t)) q μ ≤
      eLpNorm (fun x ↦ f (x, t)) q₁ μ * eLpNorm (fun x ↦ g (x, t)) q₂ μ := by
    filter_upwards [hf.prodMk_right, hg.prodMk_right] with t hft hgt
    simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm
      (p := q₁) (q := q₂) (r := q) (· * ·) 1 continuous_mul hft hgt
      (Eventually.of_forall fun x ↦ by simp [nnNorm_mul_le])
  refine (eLpNorm_mono_eNorm_ae (hprod_meas.eLpNorm_prod_left (p := q)) ?_).trans
    (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := r₁) (q := r₂) (r := r)
      (hf.eLpNorm_prod_left (p := q₁)) (hg.eLpNorm_prod_left (p := q₂)))
  simpa only [eNorm_eq_self, Pi.mul_apply] using hsec_le

theorem MemMixedLp.mul [SFinite μ] [SFinite ν] {𝕜 : Type*} [NormedRing 𝕜]
    {q₁ q₂ q r₁ r₂ r : ℝ≥0∞} [ENNReal.HolderTriple q₁ q₂ q] [ENNReal.HolderTriple r₁ r₂ r]
    {f g : α × β → 𝕜} (hf : MemMixedLp f q₁ r₁ μ ν) (hg : MemMixedLp g q₂ r₂ μ ν) :
    MemMixedLp (fun z ↦ f z * g z) q r μ ν :=
  ⟨hf.1.mul hg.1,
    (eMixedLpNorm_mul_le hf.1 hg.1).trans_lt (ENNReal.mul_lt_top hf.2 hg.2)⟩

/-- Real-valued anisotropic Hölder inequality for `mixedLpNorm`. -/
theorem mixedLpNorm_mul_le [SFinite μ] [SFinite ν] {𝕜 : Type*} [NormedRing 𝕜]
    {q₁ q₂ q r₁ r₂ r : ℝ≥0∞} [ENNReal.HolderTriple q₁ q₂ q] [ENNReal.HolderTriple r₁ r₂ r]
    {f g : α × β → 𝕜} (hf : MemMixedLp f q₁ r₁ μ ν) (hg : MemMixedLp g q₂ r₂ μ ν) :
    mixedLpNorm (fun z ↦ f z * g z) q r μ ν ≤
      mixedLpNorm f q₁ r₁ μ ν * mixedLpNorm g q₂ r₂ μ ν := by
  rw [mixedLpNorm_def, mixedLpNorm_def, mixedLpNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eMixedLpNorm_ne_top hg.eMixedLpNorm_ne_top)
    (eMixedLpNorm_mul_le hf.1 hg.1)

/-- For conjugate exponent pairs `(q, q')` and `(r, r')`, the product of `f ∈ L^{q, r}` and
`g ∈ L^{q', r'}` is Bochner integrable on `(μ.prod ν)`. -/
theorem MemMixedLp.integrable_mul [SFinite μ] [SFinite ν] {𝕜 : Type*} [NormedRing 𝕜]
    {q q' r r' : ℝ≥0∞} [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    {f g : α × β → 𝕜} (hf : MemMixedLp f q r μ ν) (hg : MemMixedLp g q' r' μ ν) :
    Integrable (fun z ↦ f z * g z) (μ.prod ν) :=
  memLp_one_iff_integrable.1 <| (memMixedLp_same_iff one_ne_zero).1 (hf.mul hg)

/-- **Anisotropic Hölder pairing inequality** for the integral of `|f z * g z|` under conjugate
exponents `(q, q')` and `(r, r')`. -/
theorem integral_abs_mul_le_mixedLpNorm_mul [SFinite μ] [SFinite ν]
    {q q' r r' : ℝ≥0∞} [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    {f g : α × β → ℝ} (hf : MemMixedLp f q r μ ν) (hg : MemMixedLp g q' r' μ ν) :
    ∫ z, |f z * g z| ∂(μ.prod ν) ≤ mixedLpNorm f q r μ ν * mixedLpNorm g q' r' μ ν := by
  have hprod : AEStronglyMeasurable (fun z ↦ f z * g z) (μ.prod ν) := hf.1.mul hg.1
  calc ∫ z, |f z * g z| ∂(μ.prod ν)
      = lpNorm (fun z ↦ f z * g z) 1 (μ.prod ν) := by
        simpa only [Real.norm_eq_abs] using (lpNorm_one_eq_integral_norm hprod).symm
    _ = mixedLpNorm (fun z ↦ f z * g z) 1 1 μ ν := (mixedLpNorm_eq_lpNorm_prod hprod 1).symm
    _ ≤ mixedLpNorm f q r μ ν * mixedLpNorm g q' r' μ ν := mixedLpNorm_mul_le hf hg

/-- **Anisotropic Hölder pairing inequality** for `|∫ z, f z * g z ∂(μ.prod ν)|`
under conjugate exponents `(q, q')` and `(r, r')`. -/
theorem abs_integral_mul_le_mixedLpNorm_mul [SFinite μ] [SFinite ν]
    {q q' r r' : ℝ≥0∞} [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    {f g : α × β → ℝ} (hf : MemMixedLp f q r μ ν) (hg : MemMixedLp g q' r' μ ν) :
    |∫ z, f z * g z ∂(μ.prod ν)| ≤ mixedLpNorm f q r μ ν * mixedLpNorm g q' r' μ ν :=
  (abs_integral_le_integral_abs).trans (integral_abs_mul_le_mixedLpNorm_mul hf hg)

end AnisotropicHolder

section Witnesses

/-- Explicit tensor-power profile `f(x, t) = x^{-1/4} t^{-1/2}` on `(0, 1) × (0, 1)`
separating `L^{2, 1}` from `L^{2, 2}`. -/
def mixedLpSeparationWitness (z : ℝ × ℝ) : ℝ :=
  z.1 ^ (-1 / 4 : ℝ) * z.2 ^ (-1 / 2 : ℝ)

private lemma aestronglyMeasurable_mixedLpSeparationWitness :
    AEStronglyMeasurable mixedLpSeparationWitness
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
  ((by fun_prop : Measurable fun z : ℝ × ℝ ↦
    z.1 ^ (-1 / 4 : ℝ) * z.2 ^ (-1 / 2 : ℝ))).aestronglyMeasurable

/-- Positive non-vacuity witness: `mixedLpSeparationWitness` belongs to `L^{2, 1}` on
`(0, 1) × (0, 1)`. -/
theorem memMixedLp_two_one_separationWitness :
    MemMixedLp mixedLpSeparationWitness 2 1
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  set u : ℝ → ℝ := fun x ↦ x ^ (-1 / 4 : ℝ)
  set v : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ)
  have hu : MemLp u 2 μ := by
    simpa [u, neg_div] using TauCeti.memLp_rpow_neg_restrict_Ioo
      (a := 1 / 4) (c := 1) (p := 2) one_pos ENNReal.ofNat_ne_top (by norm_num)
  have hv : MemLp v 1 μ := by
    simpa [v, neg_div] using TauCeti.memLp_rpow_neg_restrict_Ioo
      (a := 1 / 2) (c := 1) (p := 1) one_pos ENNReal.one_ne_top (by norm_num)
  refine ⟨aestronglyMeasurable_mixedLpSeparationWitness, ?_⟩
  rw [show mixedLpSeparationWitness = fun z : ℝ × ℝ ↦ u z.1 * v z.2 from rfl,
    eMixedLpNorm_prod_mul (u := u) (v := v) hv.aestronglyMeasurable 2 1]
  exact ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top

/-- Negative separation witness: `mixedLpSeparationWitness` fails to belong to `L^{2, 2}` on
`(0, 1) × (0, 1)`. -/
theorem not_memMixedLp_two_two_separationWitness :
    ¬ MemMixedLp mixedLpSeparationWitness 2 2
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  set u : ℝ → ℝ := fun x ↦ x ^ (-1 / 4 : ℝ)
  set v : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ)
  have hu_meas : AEStronglyMeasurable u μ := (by fun_prop : Measurable u).aestronglyMeasurable
  have hv_meas : AEStronglyMeasurable v μ := (by fun_prop : Measurable v).aestronglyMeasurable
  have hu_pos : eLpNorm u 2 μ ≠ 0 := by
    intro h0
    have hae := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
    have hnull : μ (Ioo 0 1) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae)
      have hux : 0 < u x := Real.rpow_pos_of_pos hx.1 _
      simp [hux.ne']
    have hvol : μ (Ioo 0 1) = 1 := by simp [μ]
    simp [hvol] at hnull
  have hv_top : eLpNorm v 2 μ = ∞ := by
    by_contra hne
    have hmem : MemLp v 2 μ :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_top_iff_ne_top.2 hne)
    have hint : IntegrableOn (fun t : ℝ ↦ ‖v t‖ ^ (2 : ℝ)) (Ioo 0 1) :=
      (integrable_norm_rpow_iff hv_meas (by norm_num) ENNReal.ofNat_ne_top).2 hmem
    have hint' : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 1) := by
      refine (integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo).1 hint
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le]
      norm_num
    have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) one_pos).1 hint'
    linarith
  intro hmem
  have hlt := hmem.2
  rw [show mixedLpSeparationWitness = fun z : ℝ × ℝ ↦ u z.1 * v z.2 from rfl,
    eMixedLpNorm_prod_mul (u := u) (v := v) hv_meas 2 2, hv_top, ENNReal.mul_top hu_pos] at hlt
  exact (lt_self_iff_false ∞).1 hlt

/-- Explicit existence of a function on a nontrivial product measure space belonging to `L^{2, 1}`
but not `L^{2, 2}`. -/
theorem exists_memMixedLp_two_one_and_not_two_two :
    ∃ f : ℝ × ℝ → ℝ,
      MemMixedLp f 2 1 (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ¬ MemMixedLp f 2 2 (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨mixedLpSeparationWitness, memMixedLp_two_one_separationWitness,
    not_memMixedLp_two_two_separationWitness⟩

end Witnesses

end MeasureTheory
