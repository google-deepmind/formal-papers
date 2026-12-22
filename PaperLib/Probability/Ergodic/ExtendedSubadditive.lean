module

public import PaperLib.Probability.Ergodic.KingmanSubadditive
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# Extended-Valued Subadditive Cocycles, Reversed Limits, and Orbit Growth

This module extends Kingman's subadditive ergodic theorem from integrable real-valued cocycles to
$[-\infty, \infty)$-valued subadditive cocycles via lower truncation, establishes the
forward--backward limit identification for invertible measure-preserving transformations, and
derives sublinear orbit growth for integrable observables:

- Extended real logarithm (`MeasureTheory.erealLog`) taking value `⊥` on $(-\infty, 0]$ and
  `(Real.log t : EReal)` on $(0, \infty)$, with monotonicity, multiplicativity on $[0, \infty)$,
  measurability, and comparison with `Real.posLog`.
- $[-\infty, \infty)$-valued subadditive cocycles (`MeasureTheory.IsExtendedSubadditiveCocycle`)
  and finite-valued lower truncations (`MeasureTheory.truncatedCocycle`) satisfying
  `MeasureTheory.IsSubadditiveCocycle` with bounded-below normalized expectations on finite measure
  spaces.
- Extended-valued Kingman subadditive ergodic theorem
  (`MeasureTheory.MeasurePreserving.exists_extended_subadditive_limit`) and the canonical
  $\mathcal{I}_T$-measurable extended limit (`MeasureTheory.extendedSubadditiveLimit`), defined as
  the countable infimum of truncated limits, together with
  `MeasureTheory.ae_tendsto_extendedSubadditiveLimit`.
- Forward--backward limit theorem (`MeasureTheory.reversedCocycle`,
  `MeasureTheory.isExtendedSubadditiveCocycle_reversedCocycle`,
  `MeasureTheory.extendedSubadditiveLimit_reversed_ae_eq`,
  `MeasureTheory.ae_tendsto_extendedSubadditiveLimit_reversed`) showing that for a
  measure-preserving measurable equivalence `θ`, `F n (θ.symm^[n] ω) / n` converges $\mu$-a.e. to
  `extendedSubadditiveLimit θ F μ ω`.
- Sublinear orbit growth
  (`MeasureTheory.MeasurePreserving.ae_tendsto_iterate_div_zero_of_integrable`,
  `MeasureTheory.MeasurePreserving.ae_tendsto_posLog_iterate_div_zero`) for integrable observables
  and `Real.posLog` on finite measure-preserving systems.
- Nontrivial `⊥`-valued, finite negative, and non-cocycle separation witnesses on
  `(Bool, uniformBoolMeasure)` under `Bool.not`.

## Main declarations

- `MeasureTheory.erealLog`: extended-real logarithm sending $(-\infty, 0]$ to `⊥`.
- `MeasureTheory.IsExtendedSubadditiveCocycle`: measurable $[-\infty, \infty)$-valued cocycle
  with integrable positive part at horizon $1$ and $\mu$-a.e. subadditivity.
- `MeasureTheory.truncatedCocycle`: real-valued lower truncation $\max(F_n(\omega), -M n)$,
  with `MeasureTheory.MeasurePreserving.isSubadditiveCocycle_truncatedCocycle`.
- `MeasureTheory.extendedSubadditiveLimit`,
  `MeasureTheory.ae_tendsto_extendedSubadditiveLimit`,
  `MeasureTheory.MeasurePreserving.exists_extended_subadditive_limit`: extended-valued Kingman
  limit theorem.
- `MeasureTheory.reversedCocycle`,
  `MeasureTheory.isExtendedSubadditiveCocycle_reversedCocycle`,
  `MeasureTheory.ae_tendsto_extendedSubadditiveLimit_reversed`: forward--backward subadditive limit
  theorem for invertible measure-preserving maps.
- `MeasureTheory.MeasurePreserving.ae_tendsto_iterate_div_zero_of_integrable`,
  `MeasureTheory.MeasurePreserving.ae_tendsto_posLog_iterate_div_zero`: sublinear orbit-growth
  lemmas.

## References

* László Györfi, Attila Lovas, Miklós Rásonyi, *On the strong stability of ergodic iterations*,
  arXiv:2304.04657 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section ExtendedRealLog

/-- Extended-real logarithm mapping `t ≤ 0` to `⊥` (`-∞`) and `t > 0` to `(Real.log t : EReal)`. -/
noncomputable def erealLog (t : ℝ) : EReal :=
  if t ≤ 0 then ⊥ else (Real.log t : EReal)

/-- Definitional expansion of `erealLog`. -/
lemma erealLog_def : erealLog = fun t : ℝ ↦ if t ≤ 0 then ⊥ else (Real.log t : EReal) :=
  rfl

/-- `erealLog t = ⊥` whenever `t ≤ 0`. -/
lemma erealLog_of_nonpos {t : ℝ} (ht : t ≤ 0) : erealLog t = ⊥ :=
  ite_eq_left ht

/-- `erealLog t = (Real.log t : EReal)` whenever `0 < t`. -/
lemma erealLog_of_pos {t : ℝ} (ht : 0 < t) : erealLog t = (Real.log t : EReal) :=
  ite_eq_right ht.not_ge

/-- Value of `erealLog` at `0`. -/
@[simp, grind =]
lemma erealLog_zero : erealLog 0 = ⊥ :=
  erealLog_of_nonpos le_rfl

/-- Value of `erealLog` at `1`. -/
@[simp, grind =]
lemma erealLog_one : erealLog 1 = 0 := by
  rw [erealLog_of_pos one_pos, Real.log_one, EReal.coe_zero]

/-- `erealLog t` never takes the value `⊤`. -/
@[simp]
theorem erealLog_ne_top (t : ℝ) : erealLog t ≠ ⊤ := by
  by_cases ht : t ≤ 0
  · simp [erealLog_of_nonpos ht]
  · simp [erealLog_of_pos (lt_of_not_ge ht)]

/-- `erealLog t` is strictly below `⊤`. -/
@[simp]
theorem erealLog_lt_top (t : ℝ) : erealLog t < ⊤ :=
  (erealLog_ne_top t).lt_top

/-- `erealLog` is monotone on `ℝ`. -/
@[gcongr]
theorem erealLog_mono {a b : ℝ} (hab : a ≤ b) : erealLog a ≤ erealLog b := by
  by_cases ha : a ≤ 0
  · simp [erealLog_of_nonpos ha]
  · have ha_pos : 0 < a := lt_of_not_ge ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    rw [erealLog_of_pos ha_pos, erealLog_of_pos hb_pos, EReal.coe_le_coe_iff]
    exact Real.log_le_log ha_pos hab

/-- On nonnegative reals, `erealLog` turns multiplication into addition in `EReal`. -/
theorem erealLog_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    erealLog (a * b) = erealLog a + erealLog b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  rw [erealLog_of_pos (mul_pos ha_pos hb_pos), erealLog_of_pos ha_pos, erealLog_of_pos hb_pos,
    Real.log_mul ha_pos.ne' hb_pos.ne', EReal.coe_add]

/-- `erealLog : ℝ → EReal` is Borel measurable. -/
@[fun_prop]
theorem measurable_erealLog : Measurable erealLog := by
  change Measurable (fun t : ℝ ↦ if t ≤ 0 then (⊥ : EReal) else (Real.log t : EReal))
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_coe_real_ereal.comp Real.measurable_log)

/-- `erealLog t` is bounded above by `(Real.posLog t : EReal)` for every `t : ℝ`. -/
theorem erealLog_le_posLog (t : ℝ) : erealLog t ≤ (Real.posLog t : EReal) := by
  by_cases ht : t ≤ 0
  · simp [erealLog_of_nonpos ht]
  · rw [erealLog_of_pos (lt_of_not_ge ht), EReal.coe_le_coe_iff]
    exact le_max_right _ _

/-- Pointwise evaluation of `max (erealLog t) (c : EReal)` as a real coercion. -/
theorem max_erealLog_coe_eq (t c : ℝ) :
    max (erealLog t) (c : EReal) = ((if t ≤ 0 then c else max (Real.log t) c : ℝ) : EReal) := by
  by_cases ht : t ≤ 0
  · rw [erealLog_of_nonpos ht, ite_eq_left ht, max_eq_right bot_le]
  · rw [erealLog_of_pos (lt_of_not_ge ht), ite_eq_right ht,
      ← EReal.coe_strictMono.monotone.map_max]

end ExtendedRealLog

section Truncation

variable {Ω : Type*}

/-- Lower truncation of an extended-valued sequence `F : ℕ → Ω → EReal` at slope `-M`:
`truncatedCocycle F M n ω := (max (F n ω) ((-(M : ℝ) * (n : ℝ) : ℝ) : EReal)).toReal`. -/
noncomputable def truncatedCocycle (F : ℕ → Ω → EReal) (M : ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (max (F n ω) ((-(M : ℝ) * (n : ℝ) : ℝ) : EReal)).toReal

/-- Definitional expansion of `truncatedCocycle`. -/
lemma truncatedCocycle_def (F : ℕ → Ω → EReal) (M : ℕ) :
    truncatedCocycle F M =
      fun n ω ↦ (max (F n ω) ((-(M : ℝ) * (n : ℝ) : ℝ) : EReal)).toReal :=
  rfl

/-- Pointwise evaluation of `truncatedCocycle`. -/
@[simp, grind =]
lemma truncatedCocycle_apply (F : ℕ → Ω → EReal) (M n : ℕ) (ω : Ω) :
    truncatedCocycle F M n ω = (max (F n ω) ((-(M : ℝ) * (n : ℝ) : ℝ) : EReal)).toReal :=
  rfl

private lemma coe_truncatedCocycle {F : ℕ → Ω → EReal} {M n : ℕ} {ω : Ω}
    (hnt : F n ω ≠ ⊤) :
    (truncatedCocycle F M n ω : EReal) = max (F n ω) ((-(M : ℝ) * (n : ℝ) : ℝ) : EReal) :=
  EReal.coe_toReal (max_lt hnt.lt_top (EReal.coe_lt_top _)).ne
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_max_right _ _)).ne'

private lemma neg_mul_le_truncatedCocycle {F : ℕ → Ω → EReal} {M n : ℕ} {ω : Ω}
    (hnt : F n ω ≠ ⊤) :
    -(M : ℝ) * (n : ℝ) ≤ truncatedCocycle F M n ω := by
  rw [← EReal.coe_le_coe_iff, coe_truncatedCocycle hnt]
  exact le_max_right _ _

private lemma truncatedCocycle_antitone {F : ℕ → Ω → EReal} {M₁ M₂ n : ℕ} (hM : M₁ ≤ M₂)
    {ω : Ω} (hnt : F n ω ≠ ⊤) :
    truncatedCocycle F M₂ n ω ≤ truncatedCocycle F M₁ n ω := by
  rw [← EReal.coe_le_coe_iff, coe_truncatedCocycle hnt, coe_truncatedCocycle hnt]
  refine max_le_max_left _ (EReal.coe_le_coe_iff.mpr ?_)
  have hle : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma coe_truncatedCocycle_div_eq_max {F : ℕ → Ω → EReal} {M n : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hnt : F n ω ≠ ⊤) :
    ((truncatedCocycle F M n ω / (n : ℝ) : ℝ) : EReal) =
      max (F n ω / (n : EReal)) ((-(M : ℝ) : ℝ) : EReal) := by
  have hn_pos : (0 : EReal) < (n : EReal) := by
    rw [← EReal.coe_natCast, EReal.coe_pos]
    exact Nat.cast_pos.mpr hn
  have hn_real0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [EReal.coe_div, EReal.coe_natCast, coe_truncatedCocycle hnt,
    (EReal.monotone_div_right_of_nonneg hn_pos.le).map_max]
  congr 1
  rw [← EReal.coe_natCast, ← EReal.coe_div, mul_div_cancel_right₀ _ hn_real0]

end Truncation

section ExtendedSubadditiveCocycles

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A sequence `F : ℕ → Ω → EReal` is an *extended subadditive cocycle* over a self-map `T : Ω → Ω`
with respect to a measure `μ` if for every `n ≥ 1`, `F n` is measurable and avoids `⊤`,
`max (F 1 ω).toReal 0` is `μ`-integrable, and `F (m + n) ω ≤ F m ω + F n (T^[m] ω)` holds
`μ`-almost everywhere for all `m, n ≥ 1`. -/
def IsExtendedSubadditiveCocycle (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω) : Prop :=
  (∀ ⦃n : ℕ⦄, 1 ≤ n → Measurable (F n)) ∧
    (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω, F n ω ≠ ⊤) ∧
    Integrable (fun ω ↦ max (F 1 ω).toReal 0) μ ∧
    (∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → F (m + n) ≤ᵐ[μ] fun ω ↦ F m ω + F n (T^[m] ω))

/-- Definitional expansion of `IsExtendedSubadditiveCocycle`. -/
lemma isExtendedSubadditiveCocycle_def (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω) :
    IsExtendedSubadditiveCocycle T F μ =
      ((∀ ⦃n : ℕ⦄, 1 ≤ n → Measurable (F n)) ∧
        (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω, F n ω ≠ ⊤) ∧
        Integrable (fun ω ↦ max (F 1 ω).toReal 0) μ ∧
        (∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → F (m + n) ≤ᵐ[μ] fun ω ↦ F m ω + F n (T^[m] ω))) :=
  rfl

/-- Logical equivalence characterizing `IsExtendedSubadditiveCocycle`. -/
@[simp, grind =]
lemma isExtendedSubadditiveCocycle_iff {T : Ω → Ω} {F : ℕ → Ω → EReal} {μ : Measure Ω} :
    IsExtendedSubadditiveCocycle T F μ ↔
      (∀ ⦃n : ℕ⦄, 1 ≤ n → Measurable (F n)) ∧
        (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω, F n ω ≠ ⊤) ∧
        Integrable (fun ω ↦ max (F 1 ω).toReal 0) μ ∧
        (∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → F (m + n) ≤ᵐ[μ] fun ω ↦ F m ω + F n (T^[m] ω)) :=
  Iff.rfl

/-- Measurability of every positive-horizon member `F n` (`n ≥ 1`) of an extended subadditive
cocycle. -/
theorem IsExtendedSubadditiveCocycle.measurable {T : Ω → Ω} {F : ℕ → Ω → EReal} {μ : Measure Ω}
    (hF : IsExtendedSubadditiveCocycle T F μ) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (F n) :=
  hF.1 hn

/-- Every positive-horizon member `F n` (`n ≥ 1`) of an extended subadditive cocycle avoids `⊤`. -/
theorem IsExtendedSubadditiveCocycle.ne_top {T : Ω → Ω} {F : ℕ → Ω → EReal} {μ : Measure Ω}
    (hF : IsExtendedSubadditiveCocycle T F μ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    F n ω ≠ ⊤ :=
  hF.2.1 hn ω

/-- Integrability of the positive part `max (F 1 ω).toReal 0` at horizon `1`. -/
theorem IsExtendedSubadditiveCocycle.integrable_posPart {T : Ω → Ω} {F : ℕ → Ω → EReal}
    {μ : Measure Ω} (hF : IsExtendedSubadditiveCocycle T F μ) :
    Integrable (fun ω ↦ max (F 1 ω).toReal 0) μ :=
  hF.2.2.1

/-- Almost-everywhere subadditive cocycle inequality for positive horizons `m, n ≥ 1`. -/
theorem IsExtendedSubadditiveCocycle.apply_add_ae_le {T : Ω → Ω} {F : ℕ → Ω → EReal}
    {μ : Measure Ω} (hF : IsExtendedSubadditiveCocycle T F μ) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    F (m + n) ≤ᵐ[μ] fun ω ↦ F m ω + F n (T^[m] ω) :=
  hF.2.2.2 hm hn

/-- Pointwise constructor for `IsExtendedSubadditiveCocycle`. -/
theorem IsExtendedSubadditiveCocycle.of_forall_le {T : Ω → Ω} {F : ℕ → Ω → EReal} {μ : Measure Ω}
    (hmeas : ∀ ⦃n : ℕ⦄, 1 ≤ n → Measurable (F n))
    (hnt : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ω, F n ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ max (F 1 ω).toReal 0) μ)
    (hle : ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → ∀ ω, F (m + n) ω ≤ F m ω + F n (T^[m] ω)) :
    IsExtendedSubadditiveCocycle T F μ :=
  ⟨hmeas, hnt, hint, fun _ _ hm hn ↦ Eventually.of_forall (hle hm hn)⟩

private lemma integrable_birkhoffSum_of_integrable {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffSum T f n) μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsucc : birkhoffSum T f (k + 1) = fun ω ↦ birkhoffSum T f k ω + f (T^[k] ω) := by
      ext ω
      exact birkhoffSum_succ_apply T f k ω
    rw [hsucc]
    exact ih.add ((hT.iterate k).integrable_comp_of_integrable hf)

private lemma ereal_le_posPart_coe (x : EReal) (hx : x ≠ ⊤) :
    x ≤ ((max x.toReal 0 : ℝ) : EReal) := by
  induction x with
  | bot => exact bot_le
  | coe r =>
    simp only [EReal.toReal_coe, EReal.coe_le_coe_iff]
    exact le_max_left r 0
  | top => exact (hx rfl).elim

private lemma IsExtendedSubadditiveCocycle.ae_le_birkhoffSum_posPart {T : Ω → Ω}
    {F : ℕ → Ω → EReal} (hF : IsExtendedSubadditiveCocycle T F μ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂μ, F n ω ≤ ((birkhoffSum T (fun x ↦ max (F 1 x).toReal 0) n ω : ℝ) : EReal) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp only [zero_add, birkhoffSum_one]
      exact Eventually.of_forall fun ω ↦ ereal_le_posPart_coe (F 1 ω) (hF.ne_top le_rfl ω)
    · filter_upwards [hF.apply_add_ae_le hm le_rfl, ih hm] with ω hstep hih
      rw [birkhoffSum_succ_apply, EReal.coe_add]
      have h1 : F 1 (T^[m] ω) ≤ ((max (F 1 (T^[m] ω)).toReal 0 : ℝ) : EReal) :=
        ereal_le_posPart_coe _ (hF.ne_top le_rfl _)
      exact hstep.trans (add_le_add hih h1)

/-- For any `M : ℕ`, the lower truncation `truncatedCocycle F M` of an extended subadditive cocycle
`F` over a finite-measure-preserving transformation `T` is a real-valued `IsSubadditiveCocycle`. -/
theorem MeasurePreserving.isSubadditiveCocycle_truncatedCocycle [IsFiniteMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {F : ℕ → Ω → EReal}
    (hF : IsExtendedSubadditiveCocycle T F μ) (M : ℕ) :
    IsSubadditiveCocycle T (truncatedCocycle F M) μ := by
  refine ⟨fun n hn ↦ ?_, fun m n hm hn ↦ ?_⟩
  · have hmeas : Measurable (truncatedCocycle F M n) :=
      measurable_ereal_toReal.comp ((hF.measurable hn).max measurable_const)
    have hupper : ∀ᵐ ω ∂μ,
        truncatedCocycle F M n ω ≤ birkhoffSum T (fun x ↦ max (F 1 x).toReal 0) n ω := by
      filter_upwards [hF.ae_le_birkhoffSum_posPart hn] with ω hle
      rw [← EReal.coe_le_coe_iff, coe_truncatedCocycle (hF.ne_top hn ω)]
      refine max_le hle (EReal.coe_le_coe_iff.mpr ?_)
      have hnonneg : 0 ≤ birkhoffSum T (fun x ↦ max (F 1 x).toReal 0) n ω :=
        Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      have hneg : -(M : ℝ) * (n : ℝ) ≤ 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) n]
      exact hneg.trans hnonneg
    have hdom_int : Integrable (fun ω ↦ (M : ℝ) * (n : ℝ) +
        birkhoffSum T (fun x ↦ max (F 1 x).toReal 0) n ω) μ :=
      (integrable_const _).add (integrable_birkhoffSum_of_integrable hT hF.integrable_posPart n)
    refine Integrable.mono' hdom_int hmeas.aestronglyMeasurable ?_
    filter_upwards [hupper] with ω hup
    have hlo : -(M : ℝ) * (n : ℝ) ≤ truncatedCocycle F M n ω :=
      neg_mul_le_truncatedCocycle (hF.ne_top hn ω)
    rw [Real.norm_eq_abs, abs_le]
    have hbn : 0 ≤ birkhoffSum T (fun x ↦ max (F 1 x).toReal 0) n ω :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have hMn : 0 ≤ (M : ℝ) * (n : ℝ) := by positivity
    constructor <;> linarith
  · filter_upwards [hF.apply_add_ae_le hm hn] with ω hle
    have hnt_mn : F (m + n) ω ≠ ⊤ := hF.ne_top (by omega) ω
    have hnt_m : F m ω ≠ ⊤ := hF.ne_top hm ω
    have hnt_n : F n (T^[m] ω) ≠ ⊤ := hF.ne_top hn _
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_truncatedCocycle hnt_mn,
      coe_truncatedCocycle hnt_m, coe_truncatedCocycle hnt_n]
    have hcast : ((-(M : ℝ) * ((m + n : ℕ) : ℝ) : ℝ) : EReal) =
        ((-(M : ℝ) * (m : ℝ) : ℝ) : EReal) + ((-(M : ℝ) * (n : ℝ) : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      push_cast
      ring
    rw [hcast]
    exact max_le (hle.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- For a measure-preserving map `T` on a finite measure space and an extended subadditive cocycle
`F`, every normalized expectation of `truncatedCocycle F M` for `n ≥ 1` is bounded below by
`-M * μ.real univ`. -/
theorem MeasurePreserving.neg_mul_measureReal_le_integral_div_truncatedCocycle
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {F : ℕ → Ω → EReal}
    (hF : IsExtendedSubadditiveCocycle T F μ) (M : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    -(M : ℝ) * μ.real univ ≤ (∫ ω, truncatedCocycle F M n ω ∂μ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hn_pos]
  calc -(M : ℝ) * μ.real univ * (n : ℝ)
      = ∫ _ : Ω, (-(M : ℝ) * (n : ℝ)) ∂μ := by rw [integral_const, smul_eq_mul]; ring
    _ ≤ ∫ ω, truncatedCocycle F M n ω ∂μ :=
        integral_mono (integrable_const _)
          ((hT.isSubadditiveCocycle_truncatedCocycle hF M).integrable hn)
          fun ω ↦ neg_mul_le_truncatedCocycle (hF.ne_top hn ω)

/-- On a finite measure space, the normalized expectations of `truncatedCocycle F M` on
`Set.Ici 1` are bounded below in `ℝ` (by `-M * μ.real univ`). -/
theorem MeasurePreserving.bddBelow_integral_div_truncatedCocycle
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {F : ℕ → Ω → EReal}
    (hF : IsExtendedSubadditiveCocycle T F μ) (M : ℕ) :
    BddBelow ((fun n : ℕ ↦ (∫ ω, truncatedCocycle F M n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) :=
  ⟨-(M : ℝ) * μ.real univ, by
    rintro _ ⟨n, hn, rfl⟩
    exact hT.neg_mul_measureReal_le_integral_div_truncatedCocycle hF M hn⟩

end ExtendedSubadditiveCocycles

section ExtendedKingmanSubadditive

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {F : ℕ → Ω → EReal} {μ : Measure Ω}

/-- The canonical `MeasurableSpace.invariants T`-measurable extended subadditive limit
$\inf_{M \in \mathbb{N}} F_{*,M}(\omega) \in [-\infty, \infty)$ obtained from the truncated
cocycles `truncatedCocycle F M`. -/
noncomputable def extendedSubadditiveLimit (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω)
    (ω : Ω) : EReal :=
  ⨅ M : ℕ, (subadditiveLimit T (truncatedCocycle F M) μ ω : EReal)

/-- Definitional expansion of `extendedSubadditiveLimit`. -/
lemma extendedSubadditiveLimit_def (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω) :
    extendedSubadditiveLimit T F μ =
      fun ω ↦ ⨅ M : ℕ, (subadditiveLimit T (truncatedCocycle F M) μ ω : EReal) :=
  rfl

/-- `extendedSubadditiveLimit T F μ` is `MeasurableSpace.invariants T`-measurable for any
`T`, `F`, `μ`. -/
theorem measurable_invariants_extendedSubadditiveLimit (T : Ω → Ω) (F : ℕ → Ω → EReal)
    (μ : Measure Ω) :
    Measurable[MeasurableSpace.invariants T] (extendedSubadditiveLimit T F μ) :=
  Measurable.iInf fun M ↦
    measurable_coe_real_ereal.comp
      (measurable_invariants_subadditiveLimit T (truncatedCocycle F M) μ)

/-- `extendedSubadditiveLimit T F μ` is measurable with respect to the ambient `σ`-algebra. -/
theorem measurable_extendedSubadditiveLimit (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω) :
    Measurable (extendedSubadditiveLimit T F μ) :=
  (measurable_invariants_extendedSubadditiveLimit T F μ).mono
    (MeasurableSpace.invariants_le T) le_rfl

/-- `extendedSubadditiveLimit T F μ ω` never takes the value `⊤`. -/
theorem extendedSubadditiveLimit_ne_top (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω) (ω : Ω) :
    extendedSubadditiveLimit T F μ ω ≠ ⊤ := by
  have hle : extendedSubadditiveLimit T F μ ω ≤
      (subadditiveLimit T (truncatedCocycle F 0) μ ω : EReal) :=
    iInf_le (fun M : ℕ ↦ (subadditiveLimit T (truncatedCocycle F M) μ ω : EReal)) 0
  exact (hle.trans_lt (EReal.coe_lt_top _)).ne

/-- `extendedSubadditiveLimit T F μ ω` is strictly less than `⊤`. -/
theorem extendedSubadditiveLimit_lt_top (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω) (ω : Ω) :
    extendedSubadditiveLimit T F μ ω < ⊤ :=
  (extendedSubadditiveLimit_ne_top T F μ ω).lt_top

/-- Function-level `T`-invariance
`extendedSubadditiveLimit T F μ ∘ T = extendedSubadditiveLimit T F μ`. -/
@[simp, grind =]
theorem extendedSubadditiveLimit_comp (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω) :
    extendedSubadditiveLimit T F μ ∘ T = extendedSubadditiveLimit T F μ :=
  MeasurableSpace.comp_eq_of_measurable_invariants
    (measurable_invariants_extendedSubadditiveLimit T F μ)

/-- Pointwise `T`-invariance
`extendedSubadditiveLimit T F μ (T ω) = extendedSubadditiveLimit T F μ ω`. -/
theorem extendedSubadditiveLimit_comp_apply (T : Ω → Ω) (F : ℕ → Ω → EReal) (μ : Measure Ω)
    (ω : Ω) :
    extendedSubadditiveLimit T F μ (T ω) = extendedSubadditiveLimit T F μ ω :=
  congrFun (extendedSubadditiveLimit_comp T F μ) ω

/-- Pointwise `μ`-almost-everywhere convergence of `F n ω / n` to
`extendedSubadditiveLimit T F μ ω` in `EReal`. -/
theorem ae_tendsto_extendedSubadditiveLimit [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hF : IsExtendedSubadditiveCocycle T F μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ F n ω / (n : EReal)) atTop
        (𝓝 (extendedSubadditiveLimit T F μ ω)) := by
  have hlim_all : ∀ᵐ ω ∂μ, ∀ M : ℕ,
      Tendsto (fun n : ℕ ↦ truncatedCocycle F M n ω / (n : ℝ)) atTop
        (𝓝 (subadditiveLimit T (truncatedCocycle F M) μ ω)) :=
    ae_all_iff.mpr fun M ↦
      ae_tendsto_subadditiveLimit hT (hT.isSubadditiveCocycle_truncatedCocycle hF M)
        (hT.bddBelow_integral_div_truncatedCocycle hF M)
  filter_upwards [hlim_all] with ω hω
  let L : ℕ → ℝ := fun M ↦ subadditiveLimit T (truncatedCocycle F M) μ ω
  have hL_anti : Antitone L := by
    intro M₁ M₂ hM
    refine le_of_tendsto_of_tendsto (hω M₂) (hω M₁) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right
      (truncatedCocycle_antitone hM (hF.ne_top hn ω)) (Nat.cast_nonneg n)
  by_cases hbot : extendedSubadditiveLimit T F μ ω = ⊥
  · rw [hbot, EReal.tendsto_nhds_bot_iff_real]
    intro x
    have hlt_M : ∃ M : ℕ, (L M : EReal) < (x : EReal) := by
      by_contra! hall
      have hge : (x : EReal) ≤ extendedSubadditiveLimit T F μ ω := le_iInf hall
      rw [hbot, le_bot_iff] at hge
      exact EReal.coe_ne_bot x hge
    obtain ⟨M, hLM⟩ := hlt_M
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        ((truncatedCocycle F M n ω / (n : ℝ) : ℝ) : EReal) < (x : EReal) := by
      filter_upwards [(hω M).eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hLM))] with n hn
      exact EReal.coe_lt_coe_iff.mpr hn
    filter_upwards [eventually_ge_atTop 1, hev_lt] with n hn hlt
    have hle_max : F n ω / (n : EReal) ≤
        ((truncatedCocycle F M n ω / (n : ℝ) : ℝ) : EReal) := by
      rw [coe_truncatedCocycle_div_eq_max hn (hF.ne_top hn ω)]
      exact le_max_left _ _
    exact hle_max.trans_lt hlt
  · let r : ℝ := (extendedSubadditiveLimit T F μ ω).toReal
    have hr : (r : EReal) = extendedSubadditiveLimit T F μ ω :=
      EReal.coe_toReal (extendedSubadditiveLimit_ne_top T F μ ω) hbot
    let M : ℕ := Nat.ceil (-r) + 1
    have hMr : -(M : ℝ) < r := by
      have hceil := Nat.le_ceil (-r)
      push_cast [M]
      linarith
    have hM_le_L : ∀ K : ℕ, M ≤ K → L K = L M := fun K hMK ↦ by
      have hr_le_LM : r ≤ L M := by
        rw [← EReal.coe_le_coe_iff, hr]
        exact iInf_le (fun m : ℕ ↦ (L m : EReal)) M
      have hgt_K : ∀ᶠ n : ℕ in atTop, -(K : ℝ) < truncatedCocycle F K n ω / (n : ℝ) :=
        (hω K).eventually (Ioi_mem_nhds (by
          have : (M : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hMK
          have hr_le_LK : r ≤ L K := by
            rw [← EReal.coe_le_coe_iff, hr]
            exact iInf_le (fun m : ℕ ↦ (L m : EReal)) K
          linarith))
      have hgt_M : ∀ᶠ n : ℕ in atTop, -(M : ℝ) < truncatedCocycle F M n ω / (n : ℝ) :=
        (hω M).eventually (Ioi_mem_nhds (hMr.trans_le hr_le_LM))
      have hev_eq : ∀ᶠ n : ℕ in atTop,
          truncatedCocycle F K n ω / (n : ℝ) = truncatedCocycle F M n ω / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1, hgt_K, hgt_M] with n hn _ hM
        rw [← EReal.coe_eq_coe_iff, coe_truncatedCocycle_div_eq_max hn (hF.ne_top hn ω),
          coe_truncatedCocycle_div_eq_max hn (hF.ne_top hn ω)]
        have hF_gt_M : ((-(M : ℝ) : ℝ) : EReal) < F n ω / (n : EReal) := by
          by_contra! hle
          rw [← EReal.coe_lt_coe_iff, coe_truncatedCocycle_div_eq_max hn (hF.ne_top hn ω),
            max_eq_right hle] at hM
          exact (lt_irrefl _) hM
        have hF_gt_K : ((-(K : ℝ) : ℝ) : EReal) < F n ω / (n : EReal) := by
          have hKM : ((-(K : ℝ) : ℝ) : EReal) ≤ ((-(M : ℝ) : ℝ) : EReal) := by
            rw [EReal.coe_le_coe_iff]
            have : (M : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hMK
            linarith
          exact hKM.trans_lt hF_gt_M
        rw [max_eq_left hF_gt_K.le, max_eq_left hF_gt_M.le]
      exact tendsto_nhds_unique (hω K) ((hω M).congr' (hev_eq.mono fun _ h ↦ h.symm))
    have hL_eq : extendedSubadditiveLimit T F μ ω = (L M : EReal) := by
      refine le_antisymm (iInf_le (fun m : ℕ ↦ (L m : EReal)) M) (le_iInf fun K ↦ ?_)
      rw [EReal.coe_le_coe_iff]
      rcases le_total K M with hKM | hMK
      · exact hL_anti hKM
      · exact (hM_le_L K hMK).symm.le
    have hr_le_LM : r ≤ L M := by
      rw [← EReal.coe_le_coe_iff, hr]
      exact iInf_le (fun m : ℕ ↦ (L m : EReal)) M
    have hgt_M : ∀ᶠ n : ℕ in atTop, -(M : ℝ) < truncatedCocycle F M n ω / (n : ℝ) :=
      (hω M).eventually (Ioi_mem_nhds (hMr.trans_le hr_le_LM))
    have hev_eq : ∀ᶠ n : ℕ in atTop,
        ((truncatedCocycle F M n ω / (n : ℝ) : ℝ) : EReal) = F n ω / (n : EReal) := by
      filter_upwards [eventually_ge_atTop 1, hgt_M] with n hn hM
      rw [coe_truncatedCocycle_div_eq_max hn (hF.ne_top hn ω)]
      have hF_gt_M : ((-(M : ℝ) : ℝ) : EReal) < F n ω / (n : EReal) := by
        by_contra! hle
        rw [← EReal.coe_lt_coe_iff, coe_truncatedCocycle_div_eq_max hn (hF.ne_top hn ω),
          max_eq_right hle] at hM
        exact (lt_irrefl _) hM
      exact max_eq_left hF_gt_M.le
    rw [hL_eq]
    exact (EReal.tendsto_coe.mpr (hω M)).congr' hev_eq

/-- **Extended-Valued Kingman Subadditive Ergodic Theorem.** On a finite measure space `(Ω, μ)`
with a `μ`-preserving transformation `T`, any extended subadditive cocycle `F : ℕ → Ω → EReal`
satisfies `F n ω / n → L ω` `μ`-almost everywhere as `n → ∞`, for an
`MeasurableSpace.invariants T`-measurable `T`-invariant function `L : Ω → EReal` avoiding `⊤`. -/
theorem MeasurePreserving.exists_extended_subadditive_limit [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hF : IsExtendedSubadditiveCocycle T F μ) :
    ∃ L : Ω → EReal, Measurable[MeasurableSpace.invariants T] L ∧
      (∀ ω, L ω ≠ ⊤) ∧ (∀ ω, L (T ω) = L ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : EReal)) atTop (𝓝 (L ω))) :=
  ⟨extendedSubadditiveLimit T F μ,
    measurable_invariants_extendedSubadditiveLimit T F μ,
    extendedSubadditiveLimit_ne_top T F μ,
    extendedSubadditiveLimit_comp_apply T F μ,
    ae_tendsto_extendedSubadditiveLimit hT hF⟩

/-- Almost-everywhere uniqueness of `extendedSubadditiveLimit`: any function `L : Ω → EReal`
satisfying `F n ω / n → L ω` `μ`-almost everywhere agrees `μ`-almost everywhere with
`extendedSubadditiveLimit T F μ`. -/
theorem extendedSubadditiveLimit_ae_eq_of_ae_tendsto [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hF : IsExtendedSubadditiveCocycle T F μ)
    {L : Ω → EReal}
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : EReal)) atTop (𝓝 (L ω))) :
    extendedSubadditiveLimit T F μ =ᵐ[μ] L := by
  filter_upwards [ae_tendsto_extendedSubadditiveLimit hT hF, hL] with ω h1 h2
  exact tendsto_nhds_unique h1 h2

end ExtendedKingmanSubadditive

section ForwardBackwardLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The time-reversed cocycle `reversedCocycle θ F n ω := F n (θ.symm^[n] ω)` associated to a
measurable equivalence `θ : Ω ≃ᵐ Ω`. -/
def reversedCocycle (θ : Ω ≃ᵐ Ω) (F : ℕ → Ω → EReal) (n : ℕ) (ω : Ω) : EReal :=
  F n (θ.symm^[n] ω)

/-- Definitional expansion of `reversedCocycle`. -/
lemma reversedCocycle_def (θ : Ω ≃ᵐ Ω) (F : ℕ → Ω → EReal) :
    reversedCocycle θ F = fun n ω ↦ F n (θ.symm^[n] ω) :=
  rfl

/-- Pointwise evaluation of `reversedCocycle`. -/
@[simp, grind =]
lemma reversedCocycle_apply (θ : Ω ≃ᵐ Ω) (F : ℕ → Ω → EReal) (n : ℕ) (ω : Ω) :
    reversedCocycle θ F n ω = F n (θ.symm^[n] ω) :=
  rfl

private lemma iterate_apply_iterate_symm (θ : Ω ≃ᵐ Ω) (n : ℕ) (x : Ω) :
    θ^[n] (θ.symm^[n] x) = x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, θ.apply_symm_apply]

private lemma iterate_apply_iterate_symm_add (θ : Ω ≃ᵐ Ω) (m n : ℕ) (ω : Ω) :
    θ^[n] (θ.symm^[m + n] ω) = θ.symm^[m] ω := by
  rw [add_comm m n, Function.iterate_add_apply, iterate_apply_iterate_symm]

/-- If `θ : Ω ≃ᵐ Ω` preserves `μ` and `F` is an extended subadditive cocycle over `θ`, then
`reversedCocycle θ F` is an extended subadditive cocycle over `θ.symm`. -/
theorem isExtendedSubadditiveCocycle_reversedCocycle {θ : Ω ≃ᵐ Ω} {F : ℕ → Ω → EReal}
    (hθ : MeasurePreserving θ μ μ) (hF : IsExtendedSubadditiveCocycle θ F μ) :
    IsExtendedSubadditiveCocycle θ.symm (reversedCocycle θ F) μ := by
  have hθ_symm : MeasurePreserving θ.symm μ μ := hθ.symm θ
  refine ⟨fun n hn ↦ (hF.measurable hn).comp (θ.symm.measurable.iterate n),
    fun n hn ω ↦ hF.ne_top hn _, ?_, fun m n hm hn ↦ ?_⟩
  · exact hθ_symm.integrable_comp_of_integrable hF.integrable_posPart
  · filter_upwards [(hθ_symm.iterate (m + n)).quasiMeasurePreserving.ae
      (hF.apply_add_ae_le hn hm)] with ω hle
    simp only [reversedCocycle_apply]
    have hle' : F (n + m) (θ.symm^[n + m] ω) ≤
        F n (θ.symm^[n + m] ω) + F m (θ^[n] (θ.symm^[n + m] ω)) := by
      simpa only [add_comm m n] using hle
    rw [add_comm m n]
    calc
      F (n + m) (θ.symm^[n + m] ω)
          ≤ F n (θ.symm^[n + m] ω) + F m (θ^[n] (θ.symm^[n + m] ω)) := hle'
      _ = F m (θ.symm^[m] ω) + F n (θ.symm^[n] (θ.symm^[m] ω)) := by
            rw [add_comm n m, iterate_apply_iterate_symm_add, add_comm m n,
              Function.iterate_add_apply, add_comm (F n (θ.symm^[n] (θ.symm^[m] ω)))]

private lemma invariants_symm_eq (θ : Ω ≃ᵐ Ω) :
    MeasurableSpace.invariants (θ.symm : Ω → Ω) = MeasurableSpace.invariants (θ : Ω → Ω) := by
  ext s
  simp only [MeasurableSpace.measurableSet_invariants, and_congr_right_iff]
  intro _
  constructor <;> intro hs
  · calc
      θ ⁻¹' s = θ ⁻¹' (θ.symm ⁻¹' s) := by rw [hs]
      _ = (θ.symm ∘ θ) ⁻¹' s := rfl
      _ = s := by simp [θ.symm_comp_self]
  · calc
      θ.symm ⁻¹' s = θ.symm ⁻¹' (θ ⁻¹' s) := by rw [hs]
      _ = (θ ∘ θ.symm) ⁻¹' s := rfl
      _ = s := by simp [θ.self_comp_symm]

private lemma setIntegral_tendsto_of_L1_tendsto {fSeq : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hintSeq : ∀ n, Integrable (fSeq n) μ) (hint : Integrable f μ)
    (hL1 : Tendsto (fun n : ℕ ↦ ∫ ω, |fSeq n ω - f ω| ∂μ) atTop (𝓝 0)) (A : Set Ω) :
    Tendsto (fun n : ℕ ↦ ∫ ω in A, fSeq n ω ∂μ) atTop (𝓝 (∫ ω in A, f ω ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL1
  calc
    ‖(∫ ω in A, fSeq n ω ∂μ) - ∫ ω in A, f ω ∂μ‖
        = ‖∫ ω in A, (fSeq n ω - f ω) ∂μ‖ := by
          rw [← integral_sub (hintSeq n).integrableOn hint.integrableOn]
    _ ≤ ∫ ω in A, ‖fSeq n ω - f ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖fSeq n ω - f ω‖ ∂μ :=
          setIntegral_le_integral ((hintSeq n).sub hint).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ = ∫ ω, |fSeq n ω - f ω| ∂μ := by simp_rw [Real.norm_eq_abs]

/-- For a measure-preserving measurable equivalence `θ : Ω ≃ᵐ Ω` on a finite measure space, the
forward and reversed extended subadditive limits agree `μ`-almost everywhere. -/
theorem extendedSubadditiveLimit_reversed_ae_eq [IsFiniteMeasure μ]
    {θ : Ω ≃ᵐ Ω} {F : ℕ → Ω → EReal} (hθ : MeasurePreserving θ μ μ)
    (hF : IsExtendedSubadditiveCocycle θ F μ) :
    extendedSubadditiveLimit θ.symm (reversedCocycle θ F) μ =ᵐ[μ]
      extendedSubadditiveLimit θ F μ := by
  have hθ_symm : MeasurePreserving θ.symm μ μ := hθ.symm θ
  have hF_rev : IsExtendedSubadditiveCocycle θ.symm (reversedCocycle θ F) μ :=
    isExtendedSubadditiveCocycle_reversedCocycle hθ hF
  have hM_ae : ∀ M : ℕ,
      subadditiveLimit θ.symm (truncatedCocycle (reversedCocycle θ F) M) μ =ᵐ[μ]
        subadditiveLimit θ (truncatedCocycle F M) μ := by
    intro M
    let H := truncatedCocycle F M
    let Hrev := truncatedCocycle (reversedCocycle θ F) M
    have hH_coc : IsSubadditiveCocycle θ H μ := hθ.isSubadditiveCocycle_truncatedCocycle hF M
    have hHrev_coc : IsSubadditiveCocycle θ.symm Hrev μ :=
      hθ_symm.isSubadditiveCocycle_truncatedCocycle hF_rev M
    have hH_bdd := hθ.bddBelow_integral_div_truncatedCocycle hF M
    have hHrev_bdd := hθ_symm.bddBelow_integral_div_truncatedCocycle hF_rev M
    let L := subadditiveLimit θ H μ
    let Lrev := subadditiveLimit θ.symm Hrev μ
    have hL_meas : Measurable[MeasurableSpace.invariants (θ : Ω → Ω)] L :=
      measurable_invariants_subadditiveLimit θ H μ
    have hLrev_meas : Measurable[MeasurableSpace.invariants (θ : Ω → Ω)] Lrev := by
      rw [← invariants_symm_eq θ]
      exact measurable_invariants_subadditiveLimit θ.symm Hrev μ
    have hL_int : Integrable L μ := integrable_subadditiveLimit hθ hH_coc hH_bdd
    have hLrev_int : Integrable Lrev μ := integrable_subadditiveLimit hθ_symm hHrev_coc hHrev_bdd
    have hset_eq : ∀ {A : Set Ω}, MeasurableSet[MeasurableSpace.invariants (θ : Ω → Ω)] A →
        ∫ ω in A, Lrev ω ∂μ = ∫ ω in A, L ω ∂μ := by
      intro A hA
      have hA_meas : MeasurableSet A := MeasurableSpace.invariants_le (θ : Ω → Ω) _ hA
      have hA_symm_inv : θ.symm ⁻¹' A = A := by
        have hA' : MeasurableSet[MeasurableSpace.invariants (θ.symm : Ω → Ω)] A := by
          rwa [invariants_symm_eq θ]
        exact (MeasurableSpace.measurableSet_invariants.mp hA').2
      have hA_iter_inv : ∀ n : ℕ, (θ.symm^[n]) ⁻¹' A = A := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hA_symm_inv]
      have hint_H : ∀ n : ℕ, Integrable (fun ω ↦ H n ω / (n : ℝ)) μ := fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact (hH_coc.integrable hn).div_const _
      have hint_Hrev : ∀ n : ℕ, Integrable (fun ω ↦ Hrev n ω / (n : ℝ)) μ := fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact (hHrev_coc.integrable hn).div_const _
      have ht_L := setIntegral_tendsto_of_L1_tendsto hint_H hL_int
        (tendsto_integral_abs_sub_subadditiveLimit hθ hH_coc hH_bdd) A
      have ht_Lrev := setIntegral_tendsto_of_L1_tendsto hint_Hrev hLrev_int
        (tendsto_integral_abs_sub_subadditiveLimit hθ_symm hHrev_coc hHrev_bdd) A
      have heq_n : ∀ n : ℕ, ∫ ω in A, Hrev n ω / (n : ℝ) ∂μ = ∫ ω in A, H n ω / (n : ℝ) ∂μ := by
        intro n
        have hmp_res : MeasurePreserving (θ.symm^[n]) (μ.restrict A) (μ.restrict A) := by
          simpa only [hA_iter_inv n] using (hθ_symm.iterate n).restrict_preimage hA_meas
        have hHrev_eq : (fun ω ↦ Hrev n ω / (n : ℝ)) =
            fun ω ↦ H n ((θ.symm^[n]) ω) / (n : ℝ) := by
          ext ω
          simp [H, Hrev, truncatedCocycle_apply, reversedCocycle_apply]
        rw [hHrev_eq, ← integral_map hmp_res.aemeasurable
          (f := fun x ↦ H n x / (n : ℝ))
          (hmp_res.map_eq.symm ▸ (hint_H n).integrableOn.aestronglyMeasurable), hmp_res.map_eq]
      exact tendsto_nhds_unique (ht_Lrev.congr heq_n) ht_L
    have hce_L : μ[L | MeasurableSpace.invariants (θ : Ω → Ω)] = L :=
      condExp_of_stronglyMeasurable (MeasurableSpace.invariants_le (θ : Ω → Ω))
        hL_meas.stronglyMeasurable hL_int
    have hae_ce : Lrev =ᵐ[μ] μ[L | MeasurableSpace.invariants (θ : Ω → Ω)] :=
      ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le (θ : Ω → Ω))
        hL_int (fun _ _ _ ↦ hLrev_int.integrableOn) (fun _ hs _ ↦ hset_eq hs)
        hLrev_meas.stronglyMeasurable.aestronglyMeasurable
    rwa [hce_L] at hae_ce
  filter_upwards [ae_all_iff.mpr hM_ae] with ω hω
  simp only [extendedSubadditiveLimit_def]
  congr 1
  ext M
  exact congrArg Real.toEReal (hω M)

/-- **Forward--Backward Subadditive Limit Theorem.** If `θ : Ω ≃ᵐ Ω` preserves a finite measure
`μ` and `F` is an extended subadditive cocycle over `θ`, then the reversed averages
`F n (θ.symm^[n] ω) / n` converge `μ`-almost everywhere to the forward limit
`extendedSubadditiveLimit θ F μ ω`. -/
theorem ae_tendsto_extendedSubadditiveLimit_reversed [IsFiniteMeasure μ]
    {θ : Ω ≃ᵐ Ω} {F : ℕ → Ω → EReal} (hθ : MeasurePreserving θ μ μ)
    (hF : IsExtendedSubadditiveCocycle θ F μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ F n (θ.symm^[n] ω) / (n : EReal)) atTop
        (𝓝 (extendedSubadditiveLimit θ F μ ω)) := by
  filter_upwards [ae_tendsto_extendedSubadditiveLimit (hθ.symm θ)
    (isExtendedSubadditiveCocycle_reversedCocycle hθ hF),
    extendedSubadditiveLimit_reversed_ae_eq hθ hF] with ω ht heq
  simpa only [reversedCocycle_apply, heq] using ht

end ForwardBackwardLimit

section SublinearOrbitGrowth

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Sublinear Orbit Growth.** On a finite measure space `(Ω, μ)` with a `μ`-preserving
transformation `T`, every `μ`-integrable function `f : Ω → ℝ` satisfies
`f (T^[n] ω) / n → 0` as `n → ∞` for `μ`-almost every `ω`. -/
theorem MeasurePreserving.ae_tendsto_iterate_div_zero_of_integrable [IsFiniteMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / (n : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf] with ω hω
  have hshift :
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f (n + 1) ω) atTop
        (𝓝 (μ[f | MeasurableSpace.invariants T] ω)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hω
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hlim :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1) / (n : ℝ) * birkhoffAverage ℝ T f (n + 1) ω -
          birkhoffAverage ℝ T f n ω) atTop
        (𝓝 (1 * μ[f | MeasurableSpace.invariants T] ω -
          μ[f | MeasurableSpace.invariants T] ω)) :=
    (hratio.mul hshift).sub hω
  rw [one_mul, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [birkhoffAverage, smul_eq_mul, Nat.cast_add, Nat.cast_one, birkhoffSum_succ_apply]
  field_simp [hn0, hn1]
  ring

/-- Sublinear orbit growth for `Real.posLog`: if `fun ω ↦ Real.posLog (D ω)` is `μ`-integrable
under a finite-measure-preserving map `T`, then `Real.posLog (D (T^[n] ω)) / n → 0`
`μ`-almost everywhere. -/
theorem MeasurePreserving.ae_tendsto_posLog_iterate_div_zero [IsFiniteMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {D : Ω → ℝ}
    (hD : Integrable (fun ω ↦ Real.posLog (D ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Real.posLog (D (T^[n] ω)) / (n : ℝ)) atTop (𝓝 0) :=
  hT.ae_tendsto_iterate_div_zero_of_integrable hD

end SublinearOrbitGrowth

section TwoPointWitnesses

private lemma ae_iff_forall_uniformBoolMeasure {P : Bool → Prop} :
    (∀ᵐ b ∂uniformBoolMeasure, P b) ↔ ∀ b : Bool, P b := by
  refine ⟨fun h b ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  by_contra hb
  have hsub : ({b} : Set Bool) ⊆ {x | ¬ P x} := Set.singleton_subset_iff.mpr hb
  have hle : uniformBoolMeasure {b} ≤ uniformBoolMeasure {x | ¬ P x} := measure_mono hsub
  rw [uniformBoolMeasure_singleton, ae_iff.mp h] at hle
  exact absurd hle (by norm_num)

/-- Constant `⊥` extended cocycle on `Bool`. -/
noncomputable def botExtendedCocycle (_ : ℕ) (_ : Bool) : EReal := ⊥

/-- Definitional expansion of `botExtendedCocycle`. -/
lemma botExtendedCocycle_def :
    botExtendedCocycle = fun (_ : ℕ) (_ : Bool) ↦ (⊥ : EReal) := rfl

/-- Pointwise evaluation of `botExtendedCocycle`. -/
@[simp, grind =]
lemma botExtendedCocycle_apply (n : ℕ) (b : Bool) : botExtendedCocycle n b = ⊥ := rfl

/-- `botExtendedCocycle` is an extended subadditive cocycle over `Bool.not` with respect to
`uniformBoolMeasure`. -/
theorem isExtendedSubadditiveCocycle_botExtendedCocycle :
    IsExtendedSubadditiveCocycle Bool.not botExtendedCocycle uniformBoolMeasure :=
  IsExtendedSubadditiveCocycle.of_forall_le (fun _ _ ↦ measurable_const)
    (fun _ _ _ ↦ by simp) (by simp) (fun _ _ _ _ _ ↦ by simp)

/-- Everywhere on `Bool`, `extendedSubadditiveLimit` of `botExtendedCocycle` equals `⊥`. -/
theorem extendedSubadditiveLimit_botExtendedCocycle (b : Bool) :
    extendedSubadditiveLimit Bool.not botExtendedCocycle uniformBoolMeasure b = ⊥ := by
  have ht := ae_iff_forall_uniformBoolMeasure.mp
    (ae_tendsto_extendedSubadditiveLimit measurePreserving_not_uniformBoolMeasure
      isExtendedSubadditiveCocycle_botExtendedCocycle) b
  have hev : (fun n : ℕ ↦ botExtendedCocycle n b / (n : EReal)) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : EReal) < (n : EReal) := by
      rw [← EReal.coe_natCast, EReal.coe_pos]
      exact Nat.cast_pos.mpr hn
    exact EReal.bot_div_of_pos_ne_top hn_pos (EReal.natCast_ne_top n)
  exact tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds

/-- Constant-rate negative extended cocycle `erealLog ((1 / 2 : ℝ) ^ n)` on `Bool`. -/
noncomputable def erealLogHalfPowCocycle (n : ℕ) (_ : Bool) : EReal :=
  erealLog ((1 / 2 : ℝ) ^ n)

/-- Definitional expansion of `erealLogHalfPowCocycle`. -/
lemma erealLogHalfPowCocycle_def :
    erealLogHalfPowCocycle = fun (n : ℕ) (_ : Bool) ↦ erealLog ((1 / 2 : ℝ) ^ n) := rfl

/-- Pointwise evaluation of `erealLogHalfPowCocycle`. -/
@[simp, grind =]
lemma erealLogHalfPowCocycle_apply (n : ℕ) (b : Bool) :
    erealLogHalfPowCocycle n b = erealLog ((1 / 2 : ℝ) ^ n) := rfl

/-- `erealLogHalfPowCocycle` is an extended subadditive cocycle over `Bool.not` with respect to
`uniformBoolMeasure`. -/
theorem isExtendedSubadditiveCocycle_erealLogHalfPowCocycle :
    IsExtendedSubadditiveCocycle Bool.not erealLogHalfPowCocycle uniformBoolMeasure := by
  refine IsExtendedSubadditiveCocycle.of_forall_le
    (fun _ _ ↦ measurable_const) (fun _ _ _ ↦ erealLog_ne_top _) Integrable.of_finite
    (fun m n _ _ _ ↦ ?_)
  simp only [erealLogHalfPowCocycle_apply, pow_add,
    erealLog_mul (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n), le_refl]

/-- Everywhere on `Bool`, `extendedSubadditiveLimit` of `erealLogHalfPowCocycle` equals
`(Real.log (1 / 2) : EReal) < 0`. -/
theorem extendedSubadditiveLimit_erealLogHalfPowCocycle (b : Bool) :
    extendedSubadditiveLimit Bool.not erealLogHalfPowCocycle uniformBoolMeasure b =
      (Real.log (1 / 2) : EReal) := by
  have ht := ae_iff_forall_uniformBoolMeasure.mp
    (ae_tendsto_extendedSubadditiveLimit measurePreserving_not_uniformBoolMeasure
      isExtendedSubadditiveCocycle_erealLogHalfPowCocycle) b
  have hev : (fun n : ℕ ↦ erealLogHalfPowCocycle n b / (n : EReal)) =ᶠ[atTop]
      fun _ ↦ (Real.log (1 / 2) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [erealLogHalfPowCocycle_apply, erealLog_of_pos hpos, Real.log_pow,
      ← EReal.coe_natCast, ← EReal.coe_div, mul_div_cancel_left₀ _ hn0]
  exact tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds

/-- Constant `⊤` sequence on `Bool`, failing the `≠ ⊤` condition of
`IsExtendedSubadditiveCocycle`. -/
noncomputable def topExtendedCocycle (_ : ℕ) (_ : Bool) : EReal := ⊤

/-- Definitional expansion of `topExtendedCocycle`. -/
lemma topExtendedCocycle_def :
    topExtendedCocycle = fun (_ : ℕ) (_ : Bool) ↦ (⊤ : EReal) := rfl

/-- Pointwise evaluation of `topExtendedCocycle`. -/
@[simp, grind =]
lemma topExtendedCocycle_apply (n : ℕ) (b : Bool) : topExtendedCocycle n b = ⊤ := rfl

/-- `topExtendedCocycle` is not an extended subadditive cocycle over `Bool.not` with respect to
`uniformBoolMeasure`. -/
theorem not_isExtendedSubadditiveCocycle_topExtendedCocycle :
    ¬ IsExtendedSubadditiveCocycle Bool.not topExtendedCocycle uniformBoolMeasure :=
  fun h ↦ h.ne_top le_rfl true rfl

/-- Positive nontrivial witness for `IsExtendedSubadditiveCocycle` with limit `⊥` everywhere on
`(Bool, uniformBoolMeasure)` under `Bool.not`. -/
theorem exists_nontrivial_isExtendedSubadditiveCocycle_bot :
    ∃ (μ : Measure Bool) (T : Bool → Bool) (F : ℕ → Bool → EReal),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧
        IsExtendedSubadditiveCocycle T F μ ∧
        ∀ b : Bool, extendedSubadditiveLimit T F μ b = ⊥ :=
  ⟨uniformBoolMeasure, Bool.not, botExtendedCocycle, inferInstance, inferInstance,
    ergodic_not_uniformBoolMeasure, isExtendedSubadditiveCocycle_botExtendedCocycle,
    extendedSubadditiveLimit_botExtendedCocycle⟩

/-- Positive nontrivial witness for `IsExtendedSubadditiveCocycle` with finite negative limit on
`(Bool, uniformBoolMeasure)` under `Bool.not`. -/
theorem exists_nontrivial_isExtendedSubadditiveCocycle_finite_neg :
    ∃ (μ : Measure Bool) (T : Bool → Bool) (F : ℕ → Bool → EReal) (r : ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧
        IsExtendedSubadditiveCocycle T F μ ∧ r < 0 ∧
        ∀ b : Bool, extendedSubadditiveLimit T F μ b = (r : EReal) :=
  ⟨uniformBoolMeasure, Bool.not, erealLogHalfPowCocycle, Real.log (1 / 2), inferInstance,
    inferInstance, ergodic_not_uniformBoolMeasure,
    isExtendedSubadditiveCocycle_erealLogHalfPowCocycle,
    Real.log_neg (by norm_num) (by norm_num),
    extendedSubadditiveLimit_erealLogHalfPowCocycle⟩

/-- Negative nontrivial witness for `IsExtendedSubadditiveCocycle`: on
`(Bool, uniformBoolMeasure, Bool.not)`, the measurable subadditive sequence `fun _ _ ↦ ⊤` fails
`IsExtendedSubadditiveCocycle`. -/
theorem exists_nontrivial_not_isExtendedSubadditiveCocycle :
    ∃ (μ : Measure Bool) (T : Bool → Bool) (G : ℕ → Bool → EReal),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧
        (∀ ⦃n : ℕ⦄, 1 ≤ n → Measurable (G n)) ∧
        Integrable (fun b ↦ max (G 1 b).toReal 0) μ ∧
        (∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → G (m + n) ≤ᵐ[μ] fun b ↦ G m b + G n (T^[m] b)) ∧
        ¬ IsExtendedSubadditiveCocycle T G μ :=
  ⟨uniformBoolMeasure, Bool.not, topExtendedCocycle, inferInstance, inferInstance,
    ergodic_not_uniformBoolMeasure, fun _ _ ↦ measurable_const, Integrable.of_finite,
    fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ by simp,
    not_isExtendedSubadditiveCocycle_topExtendedCocycle⟩

end TwoPointWitnesses

end MeasureTheory
