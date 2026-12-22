module

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Distributions.Affine

/-!
# Quantile Intervals, Rockafellar–Uryasev Minimizers, and Dual CVaR Representations

This module develops set-valued quantile intervals on `ℝ` with extended-real endpoint quantiles,
proves the Rockafellar–Uryasev (2002) minimizer characterization of the excess-loss objective,
establishes continuity and concavity of the tail Expected Shortfall functional together with the
Rockafellar–Royset (2014) dual $\mathrm{CVaR}$ representation of stop-loss call expectations, and
proves the Artzner–Delbaen–Eber–Heath (1999) and Rockafellar–Uryasev–Zabarankin (2006) dual
probability-measure representation of Expected Shortfall under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.lowerQuantileEReal`, `ProbabilityTheory.upperQuantileEReal`,
  `ProbabilityTheory.erealQuantileInterval`: extended-real lower/upper quantiles and set-valued
  quantile intervals at confidence level `α`.
* `ProbabilityTheory.quantile_eq_sSup_lt_cdf`, `ProbabilityTheory.erealQuantileInterval_eq_Icc`,
  `ProbabilityTheory.mem_erealQuantileInterval_iff_measureReal`,
  `ProbabilityTheory.essInf_eq_sInf_pos_cdf`, `ProbabilityTheory.essSup_eq_sSup_lt_one_cdf`,
  `ProbabilityTheory.erealQuantileInterval_map_add_right`: structural, endpoint, and translation
  properties of quantile intervals.
* `ProbabilityTheory.one_sub_mul_rockafellarUryasevObj_sub_expectedShortfall`,
  `ProbabilityTheory.rockafellarUryasevObj_eq_expectedShortfall_iff`,
  `ProbabilityTheory.argmin_rockafellarUryasevObj_eq_erealQuantileInterval`,
  `ProbabilityTheory.continuousOn_expectedShortfall`: Rockafellar–Uryasev minimizer set
  and continuity of Expected Shortfall on `[0, 1)`.
* `ProbabilityTheory.tailExpectedShortfall`, `ProbabilityTheory.concaveOn_tailExpectedShortfall`,
  `ProbabilityTheory.isGreatest_dual_expectedShortfall`,
  `ProbabilityTheory.argmax_dual_expectedShortfall`: concave tail Expected Shortfall and dual
  stop-loss maximization over `α ∈ [0, 1]`.
* `ProbabilityTheory.cvarDualMeasureSet`, `ProbabilityTheory.cvarWorstCaseDensity`,
  `ProbabilityTheory.isGreatest_cvarDualMeasureSet`: dual Radon–Nikodym risk envelope and
  explicit atom-splitting worst-case density attaining Expected Shortfall.

## References

* Anton Malandii, Stan Uryasev, *Support Vector Regression: Risk Quadrangle Framework*,
  arXiv:2212.09178 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Internal extended-real order helpers -/

private lemma ereal_le_of_forall_coe_le {a b : EReal}
    (h : ∀ z : ℝ, (z : EReal) ≤ a → (z : EReal) ≤ b) : a ≤ b := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | coe r => exact h r le_rfl
  | top =>
    induction b using EReal.rec with
    | bot => exact absurd (h 0 le_top) (by simp)
    | coe s => have hlt := EReal.coe_le_coe_iff.mp (h (s + 1) le_top); linarith
    | top => exact le_rfl

private lemma ereal_eq_of_coe_le_iff {a b : EReal}
    (h : ∀ z : ℝ, (z : EReal) ≤ a ↔ (z : EReal) ≤ b) : a = b :=
  le_antisymm (ereal_le_of_forall_coe_le fun z hz ↦ (h z).mp hz)
    (ereal_le_of_forall_coe_le fun z hz ↦ (h z).mpr hz)

private lemma ereal_le_of_forall_le_coe {a b : EReal}
    (h : ∀ z : ℝ, b ≤ (z : EReal) → a ≤ (z : EReal)) : a ≤ b := by
  induction b using EReal.rec with
  | top => exact le_top
  | coe r => exact h r le_rfl
  | bot =>
    induction a using EReal.rec with
    | top => exact absurd (h 0 bot_le) (by simp)
    | coe s => have hlt := EReal.coe_le_coe_iff.mp (h (s - 1) bot_le); linarith
    | bot => exact le_rfl

private lemma ereal_eq_of_le_coe_iff {a b : EReal}
    (h : ∀ z : ℝ, a ≤ (z : EReal) ↔ b ≤ (z : EReal)) : a = b :=
  le_antisymm (ereal_le_of_forall_le_coe fun z hz ↦ (h z).mpr hz)
    (ereal_le_of_forall_le_coe fun z hz ↦ (h z).mp hz)

private lemma coe_sub_le_ereal_iff {a : EReal} {z c : ℝ} :
    ((z - c : ℝ) : EReal) ≤ a ↔ (z : EReal) ≤ a + (c : EReal) := by
  induction a using EReal.rec with
  | bot =>
    exact ⟨fun h ↦ absurd ((EReal.bot_lt_coe _).trans_le h) (lt_irrefl _),
      fun h ↦ absurd ((EReal.bot_lt_coe z).trans_le h) (lt_irrefl _)⟩
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | top => simp

private lemma ereal_le_coe_sub_iff {a : EReal} {z c : ℝ} :
    a ≤ ((z - c : ℝ) : EReal) ↔ a + (c : EReal) ≤ (z : EReal) := by
  induction a using EReal.rec with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | top =>
    rw [EReal.top_add_coe]
    exact ⟨fun h ↦ absurd ((EReal.coe_lt_top _).trans_le h) (lt_irrefl _),
      fun h ↦ absurd ((EReal.coe_lt_top _).trans_le h) (lt_irrefl _)⟩

private lemma coe_le_essInf_iff {μ : Measure ℝ} {z : ℝ} :
    (z : EReal) ≤ essInf (fun x : ℝ ↦ (x : EReal)) μ ↔ ∀ᵐ x ∂μ, z ≤ x := by
  refine ⟨fun hz ↦ (ae_essInf_le (f := fun x : ℝ ↦ (x : EReal)) (μ := μ)).mono fun x hx ↦
    EReal.coe_le_coe_iff.mp (hz.trans hx), fun hz ↦ ?_⟩
  rw [essInf_eq_sSup]
  exact le_sSup (measure_mono_null
    (fun _ (hx : (_ : EReal) < (z : EReal)) ↦ (EReal.coe_lt_coe_iff.mp hx).not_ge) (ae_iff.mp hz))

private lemma essSup_le_coe_iff {μ : Measure ℝ} {z : ℝ} :
    essSup (fun x : ℝ ↦ (x : EReal)) μ ≤ (z : EReal) ↔ ∀ᵐ x ∂μ, x ≤ z := by
  refine ⟨fun hz ↦ (ae_le_essSup (f := fun x : ℝ ↦ (x : EReal)) (μ := μ)).mono fun x hx ↦
    EReal.coe_le_coe_iff.mp (hx.trans hz), fun hz ↦ ?_⟩
  rw [essSup_eq_sInf]
  exact sInf_le (measure_mono_null
    (fun _ (hx : (z : EReal) < (_ : EReal)) ↦ (EReal.coe_lt_coe_iff.mp hx).not_ge) (ae_iff.mp hz))

/-! ### Extended-real endpoint quantiles and set-valued quantile intervals -/

section QuantileInterval

/-- **Extended-real lower quantile** of a Borel measure `μ` on `ℝ` at level `α`: the essential
infimum for `α ≤ 0`, `μ.quantile α` for `α ∈ (0, 1)`, and the essential supremum for `1 ≤ α`. -/
noncomputable def lowerQuantileEReal (μ : Measure ℝ) (α : ℝ) : EReal :=
  if α ≤ 0 then essInf (fun x : ℝ ↦ (x : EReal)) μ
  else if α < 1 then (μ.quantile α : EReal)
  else essSup (fun x : ℝ ↦ (x : EReal)) μ

lemma lowerQuantileEReal_def (μ : Measure ℝ) :
    lowerQuantileEReal μ = fun α ↦
      if α ≤ 0 then essInf (fun x : ℝ ↦ (x : EReal)) μ
      else if α < 1 then (μ.quantile α : EReal)
      else essSup (fun x : ℝ ↦ (x : EReal)) μ := by rfl

@[simp, grind =] lemma lowerQuantileEReal_apply (μ : Measure ℝ) (α : ℝ) :
    lowerQuantileEReal μ α =
      if α ≤ 0 then essInf (fun x : ℝ ↦ (x : EReal)) μ
      else if α < 1 then (μ.quantile α : EReal)
      else essSup (fun x : ℝ ↦ (x : EReal)) μ := by rfl

/-- **Extended-real upper quantile** of a Borel measure `μ` on `ℝ` at level `α`: the essential
infimum for `α ≤ 0`, `μ.upperQuantile α` for `α ∈ (0, 1)`, and the essential supremum for
`1 ≤ α`. -/
noncomputable def upperQuantileEReal (μ : Measure ℝ) (α : ℝ) : EReal :=
  if α ≤ 0 then essInf (fun x : ℝ ↦ (x : EReal)) μ
  else if α < 1 then (μ.upperQuantile α : EReal)
  else essSup (fun x : ℝ ↦ (x : EReal)) μ

lemma upperQuantileEReal_def (μ : Measure ℝ) :
    upperQuantileEReal μ = fun α ↦
      if α ≤ 0 then essInf (fun x : ℝ ↦ (x : EReal)) μ
      else if α < 1 then (μ.upperQuantile α : EReal)
      else essSup (fun x : ℝ ↦ (x : EReal)) μ := by rfl

@[simp, grind =] lemma upperQuantileEReal_apply (μ : Measure ℝ) (α : ℝ) :
    upperQuantileEReal μ α =
      if α ≤ 0 then essInf (fun x : ℝ ↦ (x : EReal)) μ
      else if α < 1 then (μ.upperQuantile α : EReal)
      else essSup (fun x : ℝ ↦ (x : EReal)) μ := by rfl

/-- **Set-valued quantile interval** `Q_α(μ)` consisting of all real thresholds between
`lowerQuantileEReal μ α` and `upperQuantileEReal μ α`. -/
def erealQuantileInterval (μ : Measure ℝ) (α : ℝ) : Set ℝ :=
  {x : ℝ | lowerQuantileEReal μ α ≤ (x : EReal) ∧ (x : EReal) ≤ upperQuantileEReal μ α}

lemma erealQuantileInterval_def (μ : Measure ℝ) (α : ℝ) :
    erealQuantileInterval μ α =
      {x : ℝ | lowerQuantileEReal μ α ≤ (x : EReal) ∧ (x : EReal) ≤ upperQuantileEReal μ α} := by
  rfl

@[simp, grind =] lemma mem_erealQuantileInterval_iff {μ : Measure ℝ} {α x : ℝ} :
    x ∈ erealQuantileInterval μ α ↔
      lowerQuantileEReal μ α ≤ (x : EReal) ∧ (x : EReal) ≤ upperQuantileEReal μ α := by rfl

/-- `lowerQuantileEReal μ α ≤ upperQuantileEReal μ α` at every confidence level `α : ℝ`. -/
theorem lowerQuantileEReal_le_upperQuantileEReal (μ : Measure ℝ) (α : ℝ) :
    lowerQuantileEReal μ α ≤ upperQuantileEReal μ α := by
  simp only [lowerQuantileEReal_apply, upperQuantileEReal_apply]
  split_ifs with h0 h1
  · exact le_rfl
  · exact EReal.coe_le_coe_iff.mpr (Measure.quantile_le_upperQuantile μ (not_le.mp h0) h1)
  · exact le_rfl

/-- For `α ∈ (0, 1)`, the lower quantile `μ.quantile α` equals `sSup {x : ℝ | cdf μ x < α}`. -/
theorem quantile_eq_sSup_lt_cdf (μ : Measure ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    μ.quantile α = sSup {x : ℝ | cdf μ x < α} := by
  have hset : {x : ℝ | cdf μ x < α} = Set.Iio (μ.quantile α) := by
    ext x; exact (Measure.lt_quantile_iff μ hα.1 hα.2).symm
  rw [hset, csSup_Iio]

/-- For `α ∈ (0, 1)`, `erealQuantileInterval μ α` is the closed interval
`[μ.quantile α, μ.upperQuantile α]`. -/
theorem erealQuantileInterval_eq_Icc (μ : Measure ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    erealQuantileInterval μ α = Set.Icc (μ.quantile α) (μ.upperQuantile α) := by
  ext x
  simp [erealQuantileInterval_def, not_le.mpr hα.1, hα.2, Set.mem_Icc]

/-- For `α ∈ (0, 1)`, `erealQuantileInterval μ α` is nonempty. -/
theorem erealQuantileInterval_nonempty (μ : Measure ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (erealQuantileInterval μ α).Nonempty := by
  rw [erealQuantileInterval_eq_Icc μ hα]
  exact nonempty_Icc.mpr (Measure.quantile_le_upperQuantile μ hα.1 hα.2)

/-- For `α ∈ (0, 1)`, `erealQuantileInterval μ α` is compact. -/
theorem isCompact_erealQuantileInterval (μ : Measure ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsCompact (erealQuantileInterval μ α) := by
  rw [erealQuantileInterval_eq_Icc μ hα]; exact isCompact_Icc

/-- For any `μ` and `α : ℝ`, `erealQuantileInterval μ α` is convex over `ℝ`. -/
theorem convex_erealQuantileInterval (μ : Measure ℝ) (α : ℝ) :
    Convex ℝ (erealQuantileInterval μ α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_erealQuantileInterval_iff] at hx hy ⊢
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · have h1 : x ≤ a * x + b * y := by
      calc x = (a + b) * x := by rw [hab, one_mul]
        _ = a * x + b * x := add_mul a b x
        _ ≤ a * x + b * y := add_le_add_right (mul_le_mul_of_nonneg_left hxy hb) _
    have h2 : a * x + b * y ≤ y := by
      calc a * x + b * y ≤ a * y + b * y := add_le_add_left (mul_le_mul_of_nonneg_left hxy ha) _
        _ = (a + b) * y := (add_mul a b y).symm
        _ = y := by rw [hab, one_mul]
    exact ⟨hx.1.trans (EReal.coe_le_coe_iff.mpr h1), (EReal.coe_le_coe_iff.mpr h2).trans hy.2⟩
  · have h1 : y ≤ a * x + b * y := by
      calc y = (a + b) * y := by rw [hab, one_mul]
        _ = a * y + b * y := add_mul a b y
        _ ≤ a * x + b * y := add_le_add_left (mul_le_mul_of_nonneg_left hyx ha) _
    have h2 : a * x + b * y ≤ x := by
      calc a * x + b * y ≤ a * x + b * x := add_le_add_right (mul_le_mul_of_nonneg_left hyx hb) _
        _ = (a + b) * x := (add_mul a b x).symm
        _ = x := by rw [hab, one_mul]
    exact ⟨hy.1.trans (EReal.coe_le_coe_iff.mpr h1), (EReal.coe_le_coe_iff.mpr h2).trans hx.2⟩

/-- **Probability characterization of quantile intervals**: for a probability measure `μ` and
`α ∈ (0, 1)`, `x ∈ erealQuantileInterval μ α` iff `μ((-∞, x)) ≤ α ≤ F_μ(x)`. -/
theorem mem_erealQuantileInterval_iff_measureReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {x : ℝ} :
    x ∈ erealQuantileInterval μ α ↔ μ.real (Set.Iio x) ≤ α ∧ α ≤ cdf μ x := by
  rw [erealQuantileInterval_eq_Icc μ hα, Set.mem_Icc, Measure.quantile_le_iff μ hα.1 hα.2,
    Measure.le_upperQuantile_iff μ hα.1 hα.2, and_comm]

/-- At `α = 0`, `x ∈ erealQuantileInterval μ 0` iff the essential infimum of `μ` equals
`(x : EReal)`. -/
theorem mem_erealQuantileInterval_zero_iff {μ : Measure ℝ} {x : ℝ} :
    x ∈ erealQuantileInterval μ 0 ↔ essInf (fun y : ℝ ↦ (y : EReal)) μ = (x : EReal) := by
  simp [mem_erealQuantileInterval_iff, le_antisymm_iff]

/-- For a nonzero measure `μ` on `ℝ`, `essInf (fun x : ℝ ↦ (x : EReal)) μ ≠ ⊤`. -/
theorem essInf_coe_ne_top (μ : Measure ℝ) [NeZero μ] :
    essInf (fun x : ℝ ↦ (x : EReal)) μ ≠ ⊤ := by
  have : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  obtain ⟨x, hx⟩ := (ae_essInf_le (f := fun x : ℝ ↦ (x : EReal)) (μ := μ)).exists
  exact (hx.trans_lt (EReal.coe_lt_top x)).ne

/-- When `c ≤ x` `μ`-almost everywhere, `essInf (fun x : ℝ ↦ (x : EReal)) μ ≠ ⊥`. -/
theorem essInf_coe_ne_bot_of_ae_le {μ : Measure ℝ} {c : ℝ} (h : ∀ᵐ x ∂μ, c ≤ x) :
    essInf (fun x : ℝ ↦ (x : EReal)) μ ≠ ⊥ :=
  ne_of_gt ((EReal.bot_lt_coe c).trans_le (coe_le_essInf_iff.mpr h))

/-- For a probability measure `μ` bounded below `μ`-a.e. by `c`, the essential infimum is a finite
real `m ≥ c` and `erealQuantileInterval μ 0 = {m}`. -/
theorem exists_eq_coe_and_erealQuantileInterval_zero_eq_singleton {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {c : ℝ} (h : ∀ᵐ x ∂μ, c ≤ x) :
    ∃ m : ℝ, c ≤ m ∧ essInf (fun x : ℝ ↦ (x : EReal)) μ = (m : EReal) ∧
      erealQuantileInterval μ 0 = {m} := by
  let e := essInf (fun x : ℝ ↦ (x : EReal)) μ
  let m := e.toReal
  have hcoe : (m : EReal) = e :=
    EReal.coe_toReal (essInf_coe_ne_top μ) (essInf_coe_ne_bot_of_ae_le h)
  refine ⟨m, EReal.coe_le_coe_iff.mp (hcoe.symm ▸ coe_le_essInf_iff.mpr h), hcoe.symm, ?_⟩
  ext x
  rw [mem_erealQuantileInterval_zero_iff, show essInf (fun y : ℝ ↦ (y : EReal)) μ = (m : EReal) from
    hcoe.symm, EReal.coe_eq_coe_iff, mem_singleton_iff, eq_comm]

/-- **Endpoint infimum formula at `α = 0`**: for a probability measure `μ`, the essential infimum
equals `sInf {(x : EReal) | 0 < cdf μ x}`. -/
theorem essInf_eq_sInf_pos_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    essInf (fun x : ℝ ↦ (x : EReal)) μ =
      sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | 0 < cdf μ x}) := by
  refine ereal_eq_of_coe_le_iff fun z ↦ ?_
  rw [coe_le_essInf_iff, le_sInf_iff]
  have hae : (∀ᵐ x ∂μ, z ≤ x) ↔ μ.real (Iio z) ≤ 0 := by
    rw [le_iff_eq_or_lt, or_iff_left (not_lt.mpr measureReal_nonneg), measureReal_eq_zero_iff,
      ae_iff]
    simp only [not_le]; rfl
  rw [hae, Measure.measureReal_Iio_le_iff_forall_cdf_le]
  refine ⟨fun hz y hy ↦ ?_, fun hz y hyz ↦ le_of_not_gt fun hpos ↦ ?_⟩
  · rcases hy with ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hxz ↦ (hz x hxz).not_gt hx)
  · exact hyz.not_ge (EReal.coe_le_coe_iff.mp (hz (y : EReal) ⟨y, hpos, rfl⟩))

/-- **Endpoint supremum formula at `α = 1`**: for a probability measure `μ`, the essential supremum
equals `sSup {(x : EReal) | cdf μ x < 1}`. -/
theorem essSup_eq_sSup_lt_one_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    essSup (fun x : ℝ ↦ (x : EReal)) μ =
      sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x < 1}) := by
  refine ereal_eq_of_le_coe_iff fun z ↦ ?_
  rw [essSup_le_coe_iff, sSup_le_iff]
  have hae : (∀ᵐ x ∂μ, x ≤ z) ↔ cdf μ z = 1 := by
    rw [cdf_eq_real, ae_iff]
    have hcomp : {x : ℝ | ¬ x ≤ z} = (Iic z)ᶜ := by ext x; simp
    rw [hcomp, prob_compl_eq_zero_iff measurableSet_Iic, measureReal_def]
    exact ⟨fun h ↦ by simp [h], fun h ↦
      (ENNReal.toReal_eq_one_iff (μ (Iic z))).mp h⟩
  rw [hae]
  refine ⟨fun h1 y hy ↦ ?_, fun hz ↦ le_antisymm (cdf_le_one μ z) ?_⟩
  · rcases hy with ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hzx ↦ hx.ne
      (le_antisymm (cdf_le_one μ x) (h1 ▸ monotone_cdf μ hzx.le)))
  · rw [← StieltjesFunction.iInf_Ioi_eq (cdf μ) z]
    refine le_ciInf fun r ↦ le_of_not_gt fun hlt ↦ ?_
    exact r.property.not_ge (EReal.coe_le_coe_iff.mp (hz (r.val : EReal) ⟨r.val, hlt, rfl⟩))

/-- For `α ∈ (0, 1)`, `erealQuantileInterval μ α` collapses to `{μ.quantile α}` whenever
`μ.quantile α = μ.upperQuantile α`. -/
theorem erealQuantileInterval_eq_singleton_of_quantile_eq_upperQuantile (μ : Measure ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (heq : μ.quantile α = μ.upperQuantile α) :
    erealQuantileInterval μ α = {μ.quantile α} := by
  rw [erealQuantileInterval_eq_Icc μ hα, ← heq, Set.Icc_self]

/-- When `cdf μ` is continuous and strictly increasing on `cdf μ ⁻¹' (0, 1)`, the lower and upper
quantiles agree at every `α ∈ (0, 1)`. -/
theorem quantile_eq_upperQuantile_of_continuous_of_strictMonoOn (μ : Measure ℝ)
    (hcont : Continuous (cdf μ)) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : μ.quantile α = μ.upperQuantile α :=
  (Measure.upperQuantile_eq_of_cdf_eq μ hmono (Measure.cdf_quantile μ hcont hα.1 hα.2) hα).symm

/-- When `cdf μ` is continuous and strictly increasing on `cdf μ ⁻¹' (0, 1)`,
`erealQuantileInterval μ α = {μ.quantile α}` for every `α ∈ (0, 1)`. -/
theorem erealQuantileInterval_eq_singleton_of_continuous_of_strictMonoOn (μ : Measure ℝ)
    (hcont : Continuous (cdf μ)) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : erealQuantileInterval μ α = {μ.quantile α} :=
  erealQuantileInterval_eq_singleton_of_quantile_eq_upperQuantile μ hα
    (quantile_eq_upperQuantile_of_continuous_of_strictMonoOn μ hcont hmono hα)

private lemma essInf_map_add_right (μ : Measure ℝ) (c : ℝ) :
    essInf (fun x : ℝ ↦ (x : EReal)) (μ.map (· + c)) =
      essInf (fun x : ℝ ↦ (x : EReal)) μ + (c : EReal) := by
  refine ereal_eq_of_coe_le_iff fun z ↦ ?_
  have hmeas : AEMeasurable (· + c) μ := (measurable_id.add_const c).aemeasurable
  have hmap : (∀ᵐ y ∂(μ.map (· + c)), z ≤ y) ↔ ∀ᵐ x ∂μ, z ≤ x + c :=
    ae_map_iff hmeas measurableSet_Ici
  rw [coe_le_essInf_iff, ← coe_sub_le_ereal_iff, coe_le_essInf_iff, hmap]
  exact eventually_congr (Eventually.of_forall fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma essSup_map_add_right (μ : Measure ℝ) (c : ℝ) :
    essSup (fun x : ℝ ↦ (x : EReal)) (μ.map (· + c)) =
      essSup (fun x : ℝ ↦ (x : EReal)) μ + (c : EReal) := by
  refine ereal_eq_of_le_coe_iff fun z ↦ ?_
  have hmeas : AEMeasurable (· + c) μ := (measurable_id.add_const c).aemeasurable
  have hmap : (∀ᵐ y ∂(μ.map (· + c)), y ≤ z) ↔ ∀ᵐ x ∂μ, x + c ≤ z :=
    ae_map_iff hmeas measurableSet_Iic
  rw [essSup_le_coe_iff, ← ereal_le_coe_sub_iff, essSup_le_coe_iff, hmap]
  exact eventually_congr (Eventually.of_forall fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma lowerQuantileEReal_map_add_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c α : ℝ) :
    lowerQuantileEReal (μ.map (· + c)) α = lowerQuantileEReal μ α + (c : EReal) := by
  simp only [lowerQuantileEReal_apply]
  split_ifs with h0 h1
  · exact essInf_map_add_right μ c
  · have hfn : (· + c) = fun x : ℝ ↦ c + 1 * x := by ext x; ring
    rw [hfn, TauCeti.Probability.quantile_map_affine (not_le.mp h0) h1,
      ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h, one_mul, add_comm c, EReal.coe_add]
  · exact essSup_map_add_right μ c

private lemma upperQuantileEReal_map_add_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c α : ℝ) :
    upperQuantileEReal (μ.map (· + c)) α = upperQuantileEReal μ α + (c : EReal) := by
  simp only [upperQuantileEReal_apply]
  split_ifs with h0 h1
  · exact essInf_map_add_right μ c
  · have hfn : (· + c) = fun x : ℝ ↦ c + 1 * x := by ext x; ring
    rw [hfn, TauCeti.Probability.upperQuantile_map_affine (not_le.mp h0) h1,
      ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h, one_mul, add_comm c, EReal.coe_add]
  · exact essSup_map_add_right μ c

/-- **Cash-translation equivariance of quantile intervals** under `(· + c)`. -/
theorem erealQuantileInterval_map_add_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (c α : ℝ) :
    erealQuantileInterval (μ.map (· + c)) α = (· + c) '' erealQuantileInterval μ α := by
  ext x
  rw [mem_erealQuantileInterval_iff, lowerQuantileEReal_map_add_right μ c α,
    upperQuantileEReal_map_add_right μ c α, ← ereal_le_coe_sub_iff, ← coe_sub_le_ereal_iff]
  refine ⟨fun hx ↦ ⟨x - c, hx, sub_add_cancel x c⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rw [mem_erealQuantileInterval_iff] at hy
  simpa only [add_sub_cancel_right] using hy

/-- **Cash-subtraction equivariance of quantile intervals** under `(· - c)`. -/
theorem erealQuantileInterval_map_sub_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (c α : ℝ) :
    erealQuantileInterval (μ.map (· - c)) α = (· - c) '' erealQuantileInterval μ α := by
  have hfn : (· - c : ℝ → ℝ) = (· + (-c)) := by ext x; ring
  rw [hfn, erealQuantileInterval_map_add_right]

end QuantileInterval

/-! ### Tail Expected Shortfall, Rockafellar–Uryasev minimizers, and dual CVaR optimization -/

section DualOptimization

/-- For any Borel measure `μ` on `ℝ`, `μ.quantile` and `μ.upperQuantile` agree Lebesgue-almost
everywhere on `(0, 1)`. -/
theorem quantile_ae_eq_upperQuantile (μ : Measure ℝ) :
    μ.quantile =ᵐ[volume.restrict (Set.Ioo 0 1)] μ.upperQuantile := by
  have hcnt : Set.Countable
      {u ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt μ.quantile (Ioo 0 1 ∩ Ioi u) u} :=
    (Measure.monotoneOn_quantile μ).countable_not_continuousWithinAt_Ioi
  have hnull : volume
      {u ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt μ.quantile (Ioo 0 1 ∩ Ioi u) u} = 0 :=
    hcnt.measure_zero volume
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu hmem
  have hc : ContinuousWithinAt μ.quantile (Ioo 0 1 ∩ Ioi u) u := by
    by_contra hnc; exact hu ⟨hmem, hnc⟩
  rw [inter_comm] at hc
  have hc' : ContinuousWithinAt μ.quantile (Ioi u) u := by
    rwa [continuousWithinAt_inter' (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hmem))] at hc
  exact (Measure.upperQuantile_eq_quantile_of_continuousWithinAt μ hc').symm

/-- For `0 ≤ α`, `μ.quantile` and `μ.upperQuantile` have equal integrals over `(α, 1)`. -/
theorem setIntegral_quantile_eq_setIntegral_upperQuantile (μ : Measure ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∫ u in Set.Ioo α 1, μ.quantile u = ∫ u in Set.Ioo α 1, μ.upperQuantile u :=
  setIntegral_congr_ae measurableSet_Ioo
    ((ae_restrict_iff' measurableSet_Ioo).mp (quantile_ae_eq_upperQuantile μ) |>.mono
      fun _ h hu ↦ h ⟨lt_of_le_of_lt hα hu.1, hu.2⟩)

/-- For `0 ≤ α`, `expectedShortfall μ α` is unchanged upon replacing `μ.quantile` by
`μ.upperQuantile`. -/
theorem expectedShortfall_eq_mul_setIntegral_upperQuantile (μ : Measure ℝ) {α : ℝ} (hα : 0 ≤ α) :
    expectedShortfall μ α = (1 - α)⁻¹ * ∫ u in Set.Ioo α 1, μ.upperQuantile u := by
  rw [expectedShortfall_apply, setIntegral_quantile_eq_setIntegral_upperQuantile μ hα]

/-- **Tail Expected Shortfall** `∫ u in Set.Ioo α 1, μ.quantile u`, equal to
`(1 - α) * expectedShortfall μ α` for all `α ∈ [0, 1]`. -/
noncomputable def tailExpectedShortfall (μ : Measure ℝ) (α : ℝ) : ℝ :=
  ∫ u in Set.Ioo α 1, μ.quantile u

lemma tailExpectedShortfall_def (μ : Measure ℝ) :
    tailExpectedShortfall μ = fun α ↦ ∫ u in Set.Ioo α 1, μ.quantile u := by rfl

@[simp, grind =] lemma tailExpectedShortfall_apply (μ : Measure ℝ) (α : ℝ) :
    tailExpectedShortfall μ α = ∫ u in Set.Ioo α 1, μ.quantile u := by rfl

/-- For every `α ∈ [0, 1]`, `tailExpectedShortfall μ α = (1 - α) * expectedShortfall μ α`. -/
theorem tailExpectedShortfall_eq_one_sub_mul (μ : Measure ℝ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    tailExpectedShortfall μ α = (1 - α) * expectedShortfall μ α := by
  rcases hα.2.eq_or_lt with rfl | hlt
  · simp [tailExpectedShortfall_apply]
  · rw [tailExpectedShortfall_apply, expectedShortfall_apply,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hlt.ne')]

/-- For `[IsProbabilityMeasure μ]` with finite first moment, `tailExpectedShortfall μ` is
continuous on `Set.Icc 0 1`. -/
theorem continuousOn_tailExpectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : ContinuousOn (tailExpectedShortfall μ) (Set.Icc 0 1) := by
  have hq : IntegrableOn μ.quantile (Ioo 0 1) := (Measure.integrableOn_quantile_iff μ).mpr hμ
  have h_eq : ∀ α ∈ Icc (0 : ℝ) 1,
      tailExpectedShortfall μ α = ∫ u in Ioo 0 1, (Ioo α 1).indicator μ.quantile u := by
    intro α hα
    symm
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo hα.1 le_rfl), tailExpectedShortfall_apply]
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun α ↦ ?_)
  have hcongr : (Icc (0 : ℝ) 1).domRestrict (tailExpectedShortfall μ) =
      fun β : Icc (0 : ℝ) 1 ↦ ∫ u in Ioo 0 1, (Ioo (β : ℝ) 1).indicator μ.quantile u := by
    ext β; exact h_eq β.val β.property
  rw [hcongr]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ ‖μ.quantile u‖) ?_ ?_ hq.norm ?_
  · exact Eventually.of_forall fun β ↦
      hq.aestronglyMeasurable.indicator measurableSet_Ioo
  · exact Eventually.of_forall fun β ↦ Eventually.of_forall fun u ↦ norm_indicator_le_norm_self _ _
  · have hne : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), u ≠ (α : ℝ) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (α : ℝ)))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with u hu hne_u
    rcases hne_u.lt_or_gt with hlt | hgt
    · have hmem : {β : Icc (0 : ℝ) 1 | u < (β : ℝ)} ∈ 𝓝 α :=
        isOpen_lt continuous_const continuous_subtypeVal |>.mem_nhds hlt
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hmem] with β hβ
      rw [indicator_of_notMem (fun h : u ∈ Ioo (β : ℝ) 1 ↦ h.1.not_gt hβ),
        indicator_of_notMem (fun h : u ∈ Ioo (α : ℝ) 1 ↦ h.1.not_gt hlt)]
    · have hmem : {β : Icc (0 : ℝ) 1 | (β : ℝ) < u} ∈ 𝓝 α :=
        isOpen_lt continuous_subtypeVal continuous_const |>.mem_nhds hgt
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hmem] with β hβ
      rw [indicator_of_mem (s := Ioo (β : ℝ) 1) ⟨hβ, hu.2⟩,
        indicator_of_mem (s := Ioo (α : ℝ) 1) ⟨hgt, hu.2⟩]

/-- For `[IsProbabilityMeasure μ]` with finite first moment, `expectedShortfall μ` is continuous
on `Set.Ico 0 1`. -/
theorem continuousOn_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : ContinuousOn (expectedShortfall μ) (Set.Ico 0 1) := by
  have heq : EqOn (fun α ↦ (1 - α)⁻¹ * tailExpectedShortfall μ α)
      (expectedShortfall μ) (Ico 0 1) := fun α _ ↦ by
    dsimp only
    rw [expectedShortfall_apply, tailExpectedShortfall_apply]
  exact (((continuousOn_const.sub continuousOn_id).inv₀
      fun α (hα : α ∈ Ico 0 1) ↦ sub_ne_zero.mpr hα.2.ne').mul
    ((continuousOn_tailExpectedShortfall hμ).mono Ico_subset_Icc_self)).congr heq.symm

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioo a c)) :
    ∫ u in Ioo a c, f u = (∫ u in Ioo a b, f u) + ∫ u in Ioo b c, f u := by
  have h1 : IntegrableOn f (Ioo a b) := hf.mono_set (Ioo_subset_Ioo le_rfl hbc)
  have h2 : IntegrableOn f (Ioo b c) := hf.mono_set (Ioo_subset_Ioo hab le_rfl)
  rw [← setIntegral_union
    (Set.disjoint_left.mpr fun _ (h₁ : _ ∈ Ioo a b) (h₂ : _ ∈ Ioo b c) ↦ h₁.2.not_gt h₂.1)
    measurableSet_Ioo h1 h2]
  refine setIntegral_congr_set ?_
  have hsub : Ioo a b ∪ Ioo b c ⊆ Ioo a c :=
    union_subset (Ioo_subset_Ioo le_rfl hbc) (Ioo_subset_Ioo hab le_rfl)
  have hsdiff : Ioo a c \ (Ioo a b ∪ Ioo b c) ⊆ {b} := fun u hu ↦ by
    rcases lt_trichotomy u b with hlt | rfl | hgt
    · exact absurd (Or.inl ⟨hu.1.1, hlt⟩) hu.2
    · exact rfl
    · exact absurd (Or.inr ⟨hgt, hu.1.2⟩) hu.2
  exact ae_eq_set.mpr ⟨measure_mono_null hsdiff (measure_singleton b),
    by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty (μ := volume)]⟩

/-- **Concavity of tail Expected Shortfall**: `α ↦ ∫ u in Ioo α 1, μ.quantile u` is concave on
`Set.Icc 0 1` whenever `μ` is an integrable probability measure on `ℝ`. -/
theorem concaveOn_tailExpectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : ConcaveOn ℝ (Set.Icc 0 1) (tailExpectedShortfall μ) := by
  have hq : IntegrableOn μ.quantile (Ioo 0 1) := (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hstep : ∀ {x y s t : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y →
      0 ≤ s → 0 ≤ t → s + t = 1 →
      s * tailExpectedShortfall μ x + t * tailExpectedShortfall μ y ≤
        tailExpectedShortfall μ (s * x + t * y) := by
    intro x y s t hx hy hxy hs ht hst
    rcases hxy.eq_or_lt with rfl | hlt
    · rw [← add_mul, ← add_mul, hst, one_mul, one_mul]
    rcases hs.eq_or_lt with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1; simp
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hs1 : s = 1 := by linarith
      subst hs1; simp
    let m := s * x + t * y
    have hmx : m - x = t * (y - x) := by
      change s * x + t * y - x = t * (y - x)
      calc s * x + t * y - x = s * x + t * y - (s + t) * x := by rw [hst, one_mul]
        _ = t * (y - x) := by ring
    have hym : y - m = s * (y - x) := by
      change y - (s * x + t * y) = s * (y - x)
      calc y - (s * x + t * y) = (s + t) * y - (s * x + t * y) := by rw [hst, one_mul]
        _ = s * (y - x) := by ring
    have hxm : x < m := by linarith [mul_pos ht_pos (sub_pos.mpr hlt)]
    have hmy : m < y := by linarith [mul_pos hs_pos (sub_pos.mpr hlt)]
    have hm_Ioo : m ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hxm, lt_of_lt_of_le hmy hy.2⟩
    have hgx : tailExpectedShortfall μ x =
        (∫ u in Ioo x m, μ.quantile u) + tailExpectedShortfall μ m :=
      setIntegral_Ioo_split hxm.le hm_Ioo.2.le (hq.mono_set (Ioo_subset_Ioo hx.1 le_rfl))
    have hgm : tailExpectedShortfall μ m =
        (∫ u in Ioo m y, μ.quantile u) + tailExpectedShortfall μ y :=
      setIntegral_Ioo_split hmy.le hy.2 (hq.mono_set (Ioo_subset_Ioo hm_Ioo.1.le le_rfl))
    have hb1 : ∫ u in Ioo x m, μ.quantile u ≤ (m - x) * μ.quantile m :=
      (setIntegral_mono_on (hq.mono_set (Ioo_subset_Ioo hx.1 hm_Ioo.2.le))
        (integrableOn_const (by simp)) measurableSet_Ioo fun u hu ↦
          Measure.monotoneOn_quantile μ ⟨lt_of_le_of_lt hx.1 hu.1, hu.2.trans hm_Ioo.2⟩ hm_Ioo
            hu.2.le).trans_eq (by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_pos.mpr hxm).le, smul_eq_mul])
    have hb2 : (y - m) * μ.quantile m ≤ ∫ u in Ioo m y, μ.quantile u :=
      (by rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hmy).le, smul_eq_mul] :
          (y - m) * μ.quantile m = ∫ _ in Ioo m y, μ.quantile m).trans_le
        (setIntegral_mono_on (integrableOn_const (by simp))
          (hq.mono_set (Ioo_subset_Ioo hm_Ioo.1.le hy.2)) measurableSet_Ioo fun u hu ↦
            Measure.monotoneOn_quantile μ hm_Ioo ⟨hm_Ioo.1.trans hu.1, lt_of_lt_of_le hu.2 hy.2⟩
              hu.1.le)
    have hbal : s * ((m - x) * μ.quantile m) = t * ((y - m) * μ.quantile m) := by
      rw [hmx, hym]; ring
    have hmul1 := mul_le_mul_of_nonneg_left hb1 hs
    have hmul2 := mul_le_mul_of_nonneg_left hb2 ht
    have hgm_sum : tailExpectedShortfall μ m =
        s * tailExpectedShortfall μ m + t * tailExpectedShortfall μ m := by
      rw [← add_mul, hst, one_mul]
    have hgx' : s * tailExpectedShortfall μ x =
        s * (∫ u in Ioo x m, μ.quantile u) + s * tailExpectedShortfall μ m := by
      rw [hgx, mul_add]
    have hgm' : t * tailExpectedShortfall μ m =
        t * (∫ u in Ioo m y, μ.quantile u) + t * tailExpectedShortfall μ y := by
      rw [hgm, mul_add]
    linarith
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hstep hx hy hxy hs ht hst
  · rw [add_comm (s * x), add_comm (s * tailExpectedShortfall μ x)]
    exact hstep hy hx hyx ht hs (by linarith)

/-- `α ↦ (1 - α) * expectedShortfall μ α` is concave on `Set.Icc 0 1`. -/
theorem concaveOn_one_sub_mul_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun α ↦ (1 - α) * expectedShortfall μ α) :=
  (concaveOn_tailExpectedShortfall hμ).congr fun _ hα ↦ tailExpectedShortfall_eq_one_sub_mul μ hα

/-- **Exact dual CVaR remainder identity** on `α ∈ [0, 1]`: the gap between `∫ y, max (y - x) 0 ∂μ`
and `(1 - α) * (expectedShortfall μ α - x)` decomposes into lower and upper quantile integrals. -/
theorem integral_max_sub_one_sub_mul_expectedShortfall_sub {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) (x : ℝ) :
    (∫ y, max (y - x) 0 ∂μ) - (1 - α) * (expectedShortfall μ α - x) =
      (∫ u in Set.Ioo 0 α, max (μ.quantile u - x) 0) +
        (∫ u in Set.Ioo α 1, max (x - μ.quantile u) 0) := by
  have hq : IntegrableOn μ.quantile (Ioo 0 1) := (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hmax_int : IntegrableOn (fun u ↦ max (μ.quantile u - x) 0) (Ioo 0 1) :=
    (hq.sub (integrableOn_const (by simp))).sup (integrableOn_const (by simp))
  have hmap : ∫ y, max (y - x) 0 ∂μ = ∫ u in Ioo 0 1, max (μ.quantile u - x) 0 := by
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
    exact integral_map (Measure.measurable_quantile μ).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hsplit := setIntegral_Ioo_split hα.1 hα.2 hmax_int
  have hq_α : IntegrableOn μ.quantile (Ioo α 1) := hq.mono_set (Ioo_subset_Ioo hα.1 le_rfl)
  have hsub_α : (1 - α) * (expectedShortfall μ α - x) = ∫ u in Ioo α 1, (μ.quantile u - x) := by
    rw [integral_sub hq_α (integrableOn_const (by simp)), setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2), smul_eq_mul, mul_sub,
      ← tailExpectedShortfall_eq_one_sub_mul μ hα, tailExpectedShortfall_apply]
  have hdiff : (∫ u in Ioo α 1, max (μ.quantile u - x) 0) -
      (∫ u in Ioo α 1, (μ.quantile u - x)) = ∫ u in Ioo α 1, max (x - μ.quantile u) 0 := by
    refine (integral_sub (f := fun u ↦ max (μ.quantile u - x) 0) (g := fun u ↦ μ.quantile u - x)
      (hmax_int.mono_set (Ioo_subset_Ioo hα.1 le_rfl))
      (hq_α.sub (integrableOn_const (by simp)))).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rcases le_total (μ.quantile u) x with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
  rw [hmap, hsplit, hsub_α]; linarith

/-- **Exact Rockafellar–Uryasev remainder identity** for `α ∈ (0, 1)`. -/
theorem one_sub_mul_rockafellarUryasevObj_sub_expectedShortfall {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (c : ℝ) :
    (1 - α) * (rockafellarUryasevObj μ α c - expectedShortfall μ α) =
      (∫ u in Set.Ioo 0 α, max (μ.quantile u - c) 0) +
        (∫ u in Set.Ioo α 1, max (c - μ.quantile u) 0) := by
  have halg : (1 - α) * (rockafellarUryasevObj μ α c - expectedShortfall μ α) =
      (∫ y, max (y - c) 0 ∂μ) - (1 - α) * (expectedShortfall μ α - c) := by
    rw [rockafellarUryasevObj_apply, mul_sub, mul_add,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hα.2.ne')]
    ring
  rw [halg]
  exact integral_max_sub_one_sub_mul_expectedShortfall_sub hμ ⟨hα.1.le, hα.2.le⟩ c

private lemma setIntegral_max_quantile_sub_eq_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) (x : ℝ) :
    ∫ u in Set.Ioo 0 α, max (μ.quantile u - x) 0 = 0 ↔ α ≤ cdf μ x := by
  have hq : IntegrableOn μ.quantile (Ioo 0 α) :=
    ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set (Ioo_subset_Ioo le_rfl hα.2)
  have hmax_int : IntegrableOn (fun u ↦ max (μ.quantile u - x) 0) (Ioo 0 α) :=
    (hq.sub (integrableOn_const (by simp))).sup (integrableOn_const (by simp))
  refine ⟨fun h0 ↦ le_of_not_gt fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ : ℝ ↦ (le_max_right _ (0 : ℝ) : (0 : ℝ) ≤ _)) hmax_int).mp h0
    have hsub : Ioo (cdf μ x) α ⊆ Ioo 0 α := Ioo_subset_Ioo (cdf_nonneg μ x) le_rfl
    have hnull : volume (Ioo (cdf μ x) α) = 0 := by
      refine measure_mono_null (fun u hu ↦ ?_) ((ae_restrict_iff' measurableSet_Ioo).mp hae)
      intro hmem
      have hpos : x < μ.quantile u := (Measure.lt_quantile_iff μ
        (lt_of_le_of_lt (cdf_nonneg μ x) hu.1) (lt_of_lt_of_le hu.2 hα.2)).mpr hu.1
      have hz : max (μ.quantile u - x) 0 = 0 := hmem (hsub hu)
      linarith [le_max_left (μ.quantile u - x) 0]
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  · refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ max_eq_right (sub_nonpos.mpr ?_)
    exact (Measure.quantile_le_iff μ hu.1 (lt_of_lt_of_le hu.2 hα.2)).mpr (hu.2.le.trans hle)

private lemma setIntegral_max_sub_quantile_eq_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) (x : ℝ) :
    ∫ u in Set.Ioo α 1, max (x - μ.quantile u) 0 = 0 ↔ μ.real (Set.Iio x) ≤ α := by
  have hq : IntegrableOn μ.quantile (Ioo α 1) :=
    ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set (Ioo_subset_Ioo hα.1 le_rfl)
  have hmax_int : IntegrableOn (fun u ↦ max (x - μ.quantile u) 0) (Ioo α 1) :=
    ((integrableOn_const (by simp)).sub hq).sup (integrableOn_const (by simp))
  refine ⟨fun h0 ↦ (Measure.measureReal_Iio_le_iff_forall_cdf_le μ).mpr fun y hyx ↦
    le_of_not_gt fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ : ℝ ↦ (le_max_right _ (0 : ℝ) : (0 : ℝ) ≤ _)) hmax_int).mp h0
    have hsub : Ioo α (cdf μ y) ⊆ Ioo α 1 := Ioo_subset_Ioo le_rfl (cdf_le_one μ y)
    have hnull : volume (Ioo α (cdf μ y)) = 0 := by
      refine measure_mono_null (fun u hu ↦ ?_) ((ae_restrict_iff' measurableSet_Ioo).mp hae)
      intro hmem
      have hqy : μ.quantile u ≤ y := (Measure.quantile_le_iff μ
        (lt_of_le_of_lt hα.1 hu.1) (lt_of_lt_of_le hu.2 (cdf_le_one μ y))).mpr hu.2.le
      have hz : max (x - μ.quantile u) 0 = 0 := hmem (hsub hu)
      linarith [le_max_left (x - μ.quantile u) 0]
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  · refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ max_eq_right (sub_nonpos.mpr ?_)
    let s := (α + u) / 2
    have hs0 : 0 < s := by change 0 < (α + u) / 2; linarith [hα.1, hu.1]
    have hsu : s < u := by change (α + u) / 2 < u; linarith [hu.1]
    have hs1 : s < 1 := hsu.trans hu.2
    have hxs : x ≤ μ.upperQuantile s := (Measure.le_upperQuantile_iff μ hs0 hs1).mpr
      (hle.trans (by change α ≤ (α + u) / 2; linarith [hu.1]))
    exact hxs.trans (Measure.upperQuantile_le_quantile μ hs0 hsu hu.2)

/-- **Dual CVaR inequality**: `(1 - α) * (expectedShortfall μ α - x) ≤ ∫ y, max (y - x) 0 ∂μ` for
all `α ∈ [0, 1]` and `x : ℝ`. -/
theorem one_sub_mul_expectedShortfall_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) (x : ℝ) :
    (1 - α) * (expectedShortfall μ α - x) ≤ ∫ y, max (y - x) 0 ∂μ := by
  have hrem := integral_max_sub_one_sub_mul_expectedShortfall_sub hμ hα x
  have h1 : 0 ≤ ∫ u in Ioo 0 α, max (μ.quantile u - x) 0 :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have h2 : 0 ≤ ∫ u in Ioo α 1, max (x - μ.quantile u) 0 :=
    integral_nonneg fun _ ↦ le_max_right _ _
  linarith

/-- **Dual CVaR equality characterization**: for `α ∈ [0, 1]`,
`(1 - α) * (expectedShortfall μ α - x) = ∫ y, max (y - x) 0 ∂μ` iff
`α ∈ [μ((-∞, x)), F_μ(x)]`. -/
theorem one_sub_mul_expectedShortfall_sub_eq_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) {x : ℝ} :
    (1 - α) * (expectedShortfall μ α - x) = ∫ y, max (y - x) 0 ∂μ ↔
      α ∈ Set.Icc (μ.real (Set.Iio x)) (cdf μ x) := by
  have hrem := integral_max_sub_one_sub_mul_expectedShortfall_sub hμ hα x
  have h1 : 0 ≤ ∫ u in Ioo 0 α, max (μ.quantile u - x) 0 :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have h2 : 0 ≤ ∫ u in Ioo α 1, max (x - μ.quantile u) 0 :=
    integral_nonneg fun _ ↦ le_max_right _ _
  rw [Set.mem_Icc, ← setIntegral_max_sub_quantile_eq_zero_iff hμ hα x,
    ← setIntegral_max_quantile_sub_eq_zero_iff hμ hα x]
  constructor
  · intro heq; constructor <;> linarith
  · rintro ⟨hz2, hz1⟩; linarith

/-- **Rockafellar–Uryasev equality characterization**: for `α ∈ (0, 1)`,
`rockafellarUryasevObj μ α c = expectedShortfall μ α` iff `c ∈ erealQuantileInterval μ α`. -/
theorem rockafellarUryasevObj_eq_expectedShortfall_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {c : ℝ} :
    rockafellarUryasevObj μ α c = expectedShortfall μ α ↔ c ∈ erealQuantileInterval μ α := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  have hiff : rockafellarUryasevObj μ α c = expectedShortfall μ α ↔
      (1 - α) * (expectedShortfall μ α - c) = ∫ y, max (y - c) 0 ∂μ := by
    rw [rockafellarUryasevObj_apply]
    constructor <;> intro h
    · have hm := congrArg ((1 - α) * ·) h
      rw [mul_add, mul_inv_cancel_left₀ h1α] at hm; linarith
    · apply mul_left_cancel₀ h1α
      rw [mul_add, mul_inv_cancel_left₀ h1α]; linarith
  rw [hiff, one_sub_mul_expectedShortfall_sub_eq_iff hμ ⟨hα.1.le, hα.2.le⟩,
    mem_erealQuantileInterval_iff_measureReal hα, Set.mem_Icc]

/-- **Rockafellar–Uryasev minimizer set**: for `α ∈ (0, 1)`, the global minimizers of
`rockafellarUryasevObj μ α` coincide with `erealQuantileInterval μ α`. -/
theorem argmin_rockafellarUryasevObj_eq_erealQuantileInterval {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    {c : ℝ | IsMinOn (rockafellarUryasevObj μ α) Set.univ c} = erealQuantileInterval μ α := by
  ext c
  rw [mem_ofPred_eq, ← rockafellarUryasevObj_eq_expectedShortfall_iff hμ hα]
  refine ⟨fun hmin ↦ le_antisymm ?_ (expectedShortfall_le_rockafellarUryasevObj hμ hα c),
    fun heq t _ ↦ heq.trans_le (expectedShortfall_le_rockafellarUryasevObj hμ hα t)⟩
  exact (hmin (mem_univ (valueAtRisk μ α))).trans_eq (rockafellarUryasevObj_valueAtRisk hμ hα)

/-- **Rockafellar–Royset dual CVaR formula**: `∫ y, max (y - x) 0 ∂μ` is the greatest value of
`α ↦ (1 - α) * (expectedShortfall μ α - x)` over `α ∈ [0, 1]`. -/
theorem isGreatest_dual_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    IsGreatest ((fun α ↦ (1 - α) * (expectedShortfall μ α - x)) '' Set.Icc 0 1)
      (∫ y, max (y - x) 0 ∂μ) := by
  have hcdf_Icc : cdf μ x ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ x, cdf_le_one μ x⟩
  have hle_cdf : μ.real (Set.Iio x) ≤ cdf μ x := by
    rw [cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self
  refine ⟨⟨cdf μ x, hcdf_Icc,
    (one_sub_mul_expectedShortfall_sub_eq_iff hμ hcdf_Icc).mpr ⟨hle_cdf, le_rfl⟩⟩, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  exact one_sub_mul_expectedShortfall_sub_le hμ hα x

/-- **Dual CVaR maximizer interval**: the maximizers of `β ↦ (1 - β) * (expectedShortfall μ β - x)`
on `[0, 1]` form the closed interval `[μ((-∞, x)), F_μ(x)]`. -/
theorem argmax_dual_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) :
    {α ∈ Set.Icc 0 1 | IsMaxOn (fun β ↦ (1 - β) * (expectedShortfall μ β - x)) (Set.Icc 0 1) α} =
      Set.Icc (μ.real (Set.Iio x)) (cdf μ x) := by
  have hcdf_Icc : cdf μ x ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ x, cdf_le_one μ x⟩
  have hle_cdf : μ.real (Set.Iio x) ≤ cdf μ x := by
    rw [cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self
  have hatt := (one_sub_mul_expectedShortfall_sub_eq_iff hμ hcdf_Icc).mpr ⟨hle_cdf, le_rfl⟩
  ext α
  refine ⟨fun ⟨hα, hmax⟩ ↦ (one_sub_mul_expectedShortfall_sub_eq_iff hμ hα).mp ?_, fun hα_mem ↦ ?_⟩
  · exact le_antisymm (one_sub_mul_expectedShortfall_sub_le hμ hα x)
      (hatt ▸ hmax hcdf_Icc)
  · have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨measureReal_nonneg.trans hα_mem.1, hα_mem.2.trans (cdf_le_one μ x)⟩
    refine ⟨hα, fun β hβ ↦ ?_⟩
    exact (one_sub_mul_expectedShortfall_sub_le hμ hβ x).trans_eq
      ((one_sub_mul_expectedShortfall_sub_eq_iff hμ hα).mpr hα_mem).symm

end DualOptimization

/-! ### Dual probability-measure representation of Expected Shortfall -/

section DualMeasureRepresentation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **CVaR dual risk envelope** $\mathcal{Q}_\alpha(P)$ consisting of probability measures `Q ≪ P`
with Radon–Nikodym derivative `dQ / dP ≤ (1 - α)⁻¹` `P`-almost everywhere. -/
def cvarDualMeasureSet (P : Measure Ω) (α : ℝ) : Set (Measure Ω) :=
  {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
    ∀ᵐ ω ∂P, Q.rnDeriv P ω ≤ ENNReal.ofReal ((1 - α)⁻¹)}

lemma cvarDualMeasureSet_def (P : Measure Ω) (α : ℝ) :
    cvarDualMeasureSet P α = {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
      ∀ᵐ ω ∂P, Q.rnDeriv P ω ≤ ENNReal.ofReal ((1 - α)⁻¹)} := by rfl

@[simp, grind =] lemma mem_cvarDualMeasureSet_iff {P : Measure Ω} {α : ℝ} {Q : Measure Ω} :
    Q ∈ cvarDualMeasureSet P α ↔ IsProbabilityMeasure Q ∧ Q ≪ P ∧
      ∀ᵐ ω ∂P, Q.rnDeriv P ω ≤ ENNReal.ofReal ((1 - α)⁻¹) := by rfl

/-- For `σ`-finite `P` and any `α : ℝ`, `Q ∈ cvarDualMeasureSet P α` iff `Q` is a probability
measure satisfying `Q ≤ ENNReal.ofReal ((1 - α)⁻¹) • P`. -/
theorem mem_cvarDualMeasureSet_iff_le_smul {P : Measure Ω} [SigmaFinite P] {α : ℝ}
    {Q : Measure Ω} :
    Q ∈ cvarDualMeasureSet P α ↔
      IsProbabilityMeasure Q ∧ Q ≤ ENNReal.ofReal ((1 - α)⁻¹) • P := by
  let C := ENNReal.ofReal ((1 - α)⁻¹)
  rw [mem_cvarDualMeasureSet_iff]
  refine ⟨fun ⟨hQ, hQP, hrn⟩ ↦ ⟨hQ, ?_⟩, fun ⟨hQ, hle⟩ ↦ ⟨hQ, ?_, ?_⟩⟩
  · have : IsProbabilityMeasure Q := hQ
    rw [Measure.le_iff]
    intro s _
    rw [← Measure.setLIntegral_rnDeriv hQP s, smul_apply, smul_eq_mul,
      ← setLIntegral_const s C]
    exact lintegral_mono_ae (ae_restrict_of_ae hrn)
  · exact Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
      nonpos_iff_eq_zero.mp ((hle s).trans_eq (by simp [hs0]))
  · have : IsProbabilityMeasure Q := hQ
    have hQP : Q ≪ P := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
      nonpos_iff_eq_zero.mp ((hle s).trans_eq (by simp [hs0]))
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv Q P)
      fun s _ _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv hQP s, setLIntegral_const, ← smul_eq_mul, ← smul_apply]
    exact hle s

/-- At `α = 0`, the dual risk envelope `cvarDualMeasureSet P 0` reduces to `{P}`. -/
theorem cvarDualMeasureSet_zero (P : Measure Ω) [IsProbabilityMeasure P] :
    cvarDualMeasureSet P 0 = {P} := by
  ext Q
  rw [mem_cvarDualMeasureSet_iff_le_smul, sub_zero, inv_one, ENNReal.ofReal_one,
    one_smul, mem_singleton_iff]
  refine ⟨fun ⟨hQ, hle⟩ ↦ Measure.ext fun s hs ↦ ?_, fun h ↦ by subst h; exact ⟨‹_›, le_rfl⟩⟩
  have : IsProbabilityMeasure Q := hQ
  have h1 : Q s ≤ P s := hle s
  have h2 : Q sᶜ ≤ P sᶜ := hle sᶜ
  have huQ : Q s + Q sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
  have huP : P s + P sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q s) (measure_ne_top P s) |>.mp (by
    have hQ' := ENNReal.toReal_add (measure_ne_top Q s) (measure_ne_top Q sᶜ)
    have hP' := ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top P sᶜ)
    rw [huQ, ENNReal.toReal_one] at hQ'
    rw [huP, ENNReal.toReal_one] at hP'
    linarith [ENNReal.toReal_mono (measure_ne_top P s) h1,
      ENNReal.toReal_mono (measure_ne_top P sᶜ) h2])

/-- Every `P`-integrable random variable `X` is `Q`-integrable for all
`Q ∈ cvarDualMeasureSet P α`. -/
theorem integrable_of_mem_cvarDualMeasureSet {P : Measure Ω} [SigmaFinite P] {α : ℝ}
    {X : Ω → ℝ} (hX : Integrable X P) {Q : Measure Ω} (hQ : Q ∈ cvarDualMeasureSet P α) :
    Integrable X Q := by
  have hQP : Q ≪ P := hQ.2.1
  obtain ⟨_, hle⟩ := mem_cvarDualMeasureSet_iff_le_smul.mp hQ
  refine ⟨hX.aestronglyMeasurable.mono_ac hQP, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono' hle le_rfl).trans_lt ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX.hasFiniteIntegral

/-- **Dual measure upper bound**: for `α ∈ [0, 1)` and `Q ∈ cvarDualMeasureSet P α`,
`∫ ω, X ω ∂Q ≤ rvExpectedShortfall P α X`. -/
theorem integral_le_rvExpectedShortfall_of_mem_cvarDualMeasureSet {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    {Q : Measure Ω} (hQ : Q ∈ cvarDualMeasureSet P α) :
    ∫ ω, X ω ∂Q ≤ rvExpectedShortfall P α X := by
  have : IsProbabilityMeasure (Measure.map X P) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  rcases hα.1.eq_or_lt with rfl | h0
  · rw [cvarDualMeasureSet_zero P, mem_singleton_iff] at hQ
    subst hQ
    rw [rvExpectedShortfall_apply, expectedShortfall_zero]
    exact (integral_map hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id).symm.le
  · obtain ⟨hQ_prob, hle⟩ := mem_cvarDualMeasureSet_iff_le_smul.mp hQ
    have : IsProbabilityMeasure Q := hQ_prob
    have hX_map : Integrable id (Measure.map X P) :=
      (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
    have hXQ : Integrable X Q := integrable_of_mem_cvarDualMeasureSet hX hQ
    let t := valueAtRisk (Measure.map X P) α
    have hcall_P : Integrable (fun ω ↦ max (X ω - t) 0) P :=
      (hX.sub (integrable_const t)).sup (integrable_const 0)
    have hcall_smul : Integrable (fun ω ↦ max (X ω - t) 0)
        (ENNReal.ofReal ((1 - α)⁻¹) • P) := hcall_P.smul_measure ENNReal.ofReal_ne_top
    have hcall_Q : Integrable (fun ω ↦ max (X ω - t) 0) Q :=
      (hXQ.sub (integrable_const t)).sup (integrable_const 0)
    have h1 : (∫ ω, X ω ∂Q) - t ≤ ∫ ω, max (X ω - t) 0 ∂Q := by
      have hsub : (∫ ω, X ω ∂Q) - t = ∫ ω, (X ω - t) ∂Q := by
        rw [integral_sub hXQ (integrable_const t), integral_const, probReal_univ, one_smul]
      rw [hsub]
      exact integral_mono (hXQ.sub (integrable_const t)) hcall_Q fun _ ↦ le_max_left _ _
    have h2 : ∫ ω, max (X ω - t) 0 ∂Q ≤ (1 - α)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P :=
      (integral_mono_measure hle
        (Eventually.of_forall fun _ : Ω ↦ (le_max_right _ (0 : ℝ) : (0 : ℝ) ≤ _))
        hcall_smul).trans_eq (by
          rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hα.2).le),
            smul_eq_mul])
    have h3 : t + (1 - α)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P = rvExpectedShortfall P α X := by
      rw [rvExpectedShortfall_apply, ← rockafellarUryasevObj_valueAtRisk hX_map ⟨h0, hα.2⟩,
        rockafellarUryasevObj_apply,
        integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    linarith

/-- **Explicit worst-case Radon–Nikodym density** attaining `rvExpectedShortfall P α X`: equal to
`1` at `α ≤ 0`, `(1 - α)⁻¹` on `{X > VaR_α(X)}`, atom-splitting on `{X = VaR_α(X)}` for
`α ∈ (0, 1)`, and `0` below `VaR_α(X)` (or when `1 ≤ α`). -/
noncomputable def cvarWorstCaseDensity (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if α ≤ 0 then 1
  else if α < 1 then
    let t := (P.map X).quantile α
    if t < X ω then (1 - α)⁻¹
    else if X ω = t then
      if 0 < P.real {ω' | X ω' = t} then
        (cdf (P.map X) t - α) / ((1 - α) * P.real {ω' | X ω' = t})
      else 0
    else 0
  else 0

lemma cvarWorstCaseDensity_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarWorstCaseDensity P α X = fun ω ↦
      if α ≤ 0 then 1
      else if α < 1 then
        let t := (P.map X).quantile α
        if t < X ω then (1 - α)⁻¹
        else if X ω = t then
          if 0 < P.real {ω' | X ω' = t} then
            (cdf (P.map X) t - α) / ((1 - α) * P.real {ω' | X ω' = t})
          else 0
        else 0
      else 0 := by rfl

@[simp, grind =] lemma cvarWorstCaseDensity_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (ω : Ω) :
    cvarWorstCaseDensity P α X ω =
      if α ≤ 0 then 1
      else if α < 1 then
        let t := (P.map X).quantile α
        if t < X ω then (1 - α)⁻¹
        else if X ω = t then
          if 0 < P.real {ω' | X ω' = t} then
            (cdf (P.map X) t - α) / ((1 - α) * P.real {ω' | X ω' = t})
          else 0
        else 0
      else 0 := by rfl

private noncomputable def lawWorstCaseDensity (μ : Measure ℝ) (α : ℝ) (y : ℝ) : ℝ :=
  if α ≤ 0 then 1
  else if α < 1 then
    let t := μ.quantile α
    if t < y then (1 - α)⁻¹
    else if y = t then
      if 0 < μ.real {t} then (cdf μ t - α) / ((1 - α) * μ.real {t}) else 0
    else 0
  else 0

private lemma measurable_lawWorstCaseDensity (μ : Measure ℝ) (α : ℝ) :
    Measurable (lawWorstCaseDensity μ α) := by
  unfold lawWorstCaseDensity
  split_ifs with h0 h1
  · exact measurable_const
  · dsimp only
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)
  · exact measurable_const

private lemma cvarWorstCaseDensity_eq_lawWorstCaseDensity {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (α : ℝ) (ω : Ω) :
    cvarWorstCaseDensity P α X ω = lawWorstCaseDensity (P.map X) α (X ω) := by
  simp only [cvarWorstCaseDensity_apply, lawWorstCaseDensity]
  have hsing : (P.map X).real {(P.map X).quantile α} =
      P.real {ω' | X ω' = (P.map X).quantile α} :=
    map_measureReal_apply_of_aemeasurable hX (measurableSet_singleton _)
  rw [hsing]

private lemma lawWorstCaseDensity_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) (y : ℝ) :
    0 ≤ lawWorstCaseDensity μ α y ∧ lawWorstCaseDensity μ α y ≤ (1 - α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  unfold lawWorstCaseDensity
  rcases hα.1.eq_or_lt with rfl | h0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h0 (not_lt.mpr h), ite_eq_left_iff.mpr fun h ↦
      absurd hα.2 h]
    dsimp only
    let t := μ.quantile α
    split_ifs with hgt heq hpos
    · exact ⟨inv_nonneg.mpr h1α.le, le_rfl⟩
    · have hcdf_ge : α ≤ cdf μ t := Measure.le_cdf_quantile μ hα.2
      have hiio : μ.real (Iio t) ≤ α := Measure.measureReal_Iio_quantile_le μ h0
      have hdecomp : cdf μ t = μ.real (Iio t) + μ.real {t} := by
        rw [cdf_eq_real, ← Iio_union_right, measureReal_union
          (Set.disjoint_singleton_right.mpr fun h : t < t ↦ h.false) (measurableSet_singleton t)]
      refine ⟨div_nonneg (sub_nonneg.mpr hcdf_ge) (mul_pos h1α hpos).le, ?_⟩
      rw [div_le_iff₀ (mul_pos h1α hpos), ← mul_assoc, inv_mul_cancel₀ h1α.ne', one_mul]
      linarith
    · exact ⟨le_rfl, inv_nonneg.mpr h1α.le⟩
    · exact ⟨le_rfl, inv_nonneg.mpr h1α.le⟩

private lemma integral_lawWorstCaseDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    ∫ y, lawWorstCaseDensity μ α y ∂μ = 1 := by
  rcases hα.1.eq_or_lt with rfl | h0
  · have heq : lawWorstCaseDensity μ 0 = fun _ ↦ (1 : ℝ) := by ext y; simp [lawWorstCaseDensity]
    rw [heq, integral_const, probReal_univ, one_smul]
  · have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    let t := μ.quantile α
    let w := if 0 < μ.real {t} then (cdf μ t - α) / ((1 - α) * μ.real {t}) else 0
    have hd_eq : ∀ y, lawWorstCaseDensity μ α y =
        (Ioi t).indicator (fun _ ↦ (1 - α)⁻¹) y + ({t} : Set ℝ).indicator (fun _ ↦ w) y := by
      intro y
      unfold lawWorstCaseDensity
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h0 (not_lt.mpr h),
        ite_eq_left_iff.mpr fun h ↦ absurd hα.2 h]
      change (if t < y then (1 - α)⁻¹ else if y = t then w else 0) =
        (Ioi t).indicator (fun _ ↦ (1 - α)⁻¹) y + ({t} : Set ℝ).indicator (fun _ ↦ w) y
      split_ifs with hgt heq
      · rw [indicator_of_mem hgt, indicator_of_notMem (by rw [mem_singleton_iff]; exact hgt.ne'),
          add_zero]
      · rw [indicator_of_notMem hgt, indicator_of_mem (mem_singleton_iff.mpr heq), zero_add]
      · rw [indicator_of_notMem hgt, indicator_of_notMem (by rwa [mem_singleton_iff]), add_zero]
    have hint1 : Integrable ((Ioi t).indicator fun _ : ℝ ↦ (1 - α)⁻¹) μ :=
      (integrable_const _).indicator measurableSet_Ioi
    have hint2 : Integrable (({t} : Set ℝ).indicator fun _ : ℝ ↦ w) μ :=
      (integrable_const _).indicator (measurableSet_singleton t)
    simp_rw [hd_eq]
    rw [integral_add hint1 hint2, integral_indicator measurableSet_Ioi,
      integral_indicator (measurableSet_singleton t), setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul]
    have h_ioi : μ.real (Ioi t) = 1 - cdf μ t := by
      have hu : μ.real (Iic t) + μ.real (Ioi t) = 1 := by
        rw [← measureReal_union (μ := μ)
          (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Iic t) (h2 : _ ∈ Ioi t) ↦ h1.not_gt h2)
          measurableSet_Ioi, Iic_union_Ioi, probReal_univ]
      rw [cdf_eq_real]; linarith
    rw [h_ioi]
    dsimp only [w]
    by_cases hpos : 0 < μ.real {t}
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
      field_simp [h1α.ne', hpos.ne']; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
      have hz0 : μ.real {t} = 0 := le_antisymm (not_lt.mp hpos) measureReal_nonneg
      have hμ0 : μ {t} = 0 := by rwa [measureReal_eq_zero_iff] at hz0
      have hcdf : cdf μ t = α := Measure.cdf_quantile' μ h0 hα.2 hμ0
      rw [hcdf, mul_zero, add_zero, mul_inv_cancel₀ h1α.ne']

/-- For `α ∈ [0, 1)` and `AEMeasurable X P`, `P.withDensity (ENNReal.ofReal ∘ cvarWorstCaseDensity)`
belongs to `cvarDualMeasureSet P α`. -/
theorem withDensity_cvarWorstCaseDensity_mem_cvarDualMeasureSet {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {α : ℝ}
    (hα : α ∈ Set.Ico 0 1) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (cvarWorstCaseDensity P α X ω)) ∈
      cvarDualMeasureSet P α := by
  have : IsProbabilityMeasure (Measure.map X P) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let d := lawWorstCaseDensity (P.map X) α
  have hd_meas : Measurable d := measurable_lawWorstCaseDensity (P.map X) α
  have heq : (fun ω ↦ ENNReal.ofReal (cvarWorstCaseDensity P α X ω)) =
      fun ω ↦ ENNReal.ofReal (d (X ω)) := by
    ext ω; rw [cvarWorstCaseDensity_eq_lawWorstCaseDensity hX]
  rw [heq, mem_cvarDualMeasureSet_iff_le_smul]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_map' hd_meas.ennreal_ofReal.aemeasurable hX]
    have hd_int : Integrable d (P.map X) := Integrable.of_bound hd_meas.aestronglyMeasurable
      ((1 - α)⁻¹) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lawWorstCaseDensity_bounds hα y).1]
        exact (lawWorstCaseDensity_bounds hα y).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hd_int
      (Eventually.of_forall fun y ↦ (lawWorstCaseDensity_bounds hα y).1),
      integral_lawWorstCaseDensity hα, ENNReal.ofReal_one]
  · rw [Measure.le_iff]
    intro s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul,
      ← setLIntegral_const s (ENNReal.ofReal ((1 - α)⁻¹))]
    exact setLIntegral_mono measurable_const fun ω _ ↦
      ENNReal.ofReal_le_ofReal (lawWorstCaseDensity_bounds hα (X ω)).2

/-- **Dual measure attainment**: the expectation of `X` under
`P.withDensity (ENNReal.ofReal ∘ cvarWorstCaseDensity P α X)` equals `rvExpectedShortfall P α X`. -/
theorem integral_withDensity_cvarWorstCaseDensity_eq_rvExpectedShortfall {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    (∫ ω, X ω ∂P.withDensity (fun ω ↦ ENNReal.ofReal (cvarWorstCaseDensity P α X ω))) =
      rvExpectedShortfall P α X := by
  have : IsProbabilityMeasure (Measure.map X P) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hX_map : Integrable id (Measure.map X P) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  let d := lawWorstCaseDensity (P.map X) α
  have hd_meas : Measurable d := measurable_lawWorstCaseDensity (P.map X) α
  have hf_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (cvarWorstCaseDensity P α X ω)) P := by
    have heq : (fun ω ↦ ENNReal.ofReal (cvarWorstCaseDensity P α X ω)) =
        fun ω ↦ ENNReal.ofReal (d (X ω)) := by
      ext ω; rw [cvarWorstCaseDensity_eq_lawWorstCaseDensity hX.aemeasurable]
    rw [heq]; exact hd_meas.ennreal_ofReal.comp_aemeasurable hX.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun ω ↦ (ENNReal.ofReal (cvarWorstCaseDensity P α X ω)).toReal • X ω) =
      fun ω ↦ d (X ω) * X ω := by
    ext ω
    rw [cvarWorstCaseDensity_eq_lawWorstCaseDensity hX.aemeasurable,
      ENNReal.toReal_ofReal (lawWorstCaseDensity_bounds hα (X ω)).1, smul_eq_mul]
  rw [hsmul, ← integral_map hX.aemeasurable (f := fun y ↦ d y * y)
    ((hd_meas.mul measurable_id).aestronglyMeasurable)]
  rcases hα.1.eq_or_lt with rfl | h0
  · have hd0 : (fun y : ℝ ↦ d y * y) = id := by ext y; simp [d, lawWorstCaseDensity]
    rw [hd0, rvExpectedShortfall_apply, expectedShortfall_zero]; rfl
  · let t := (P.map X).quantile α
    have hpt : (fun y : ℝ ↦ d y * y) = fun y ↦ t * d y + (1 - α)⁻¹ * max (y - t) 0 := by
      ext y
      have hdiff : d y * (y - t) = (1 - α)⁻¹ * max (y - t) 0 := by
        let w := if 0 < (P.map X).real {t} then
          (cdf (P.map X) t - α) / ((1 - α) * (P.map X).real {t}) else 0
        change lawWorstCaseDensity (P.map X) α y * (y - t) = (1 - α)⁻¹ * max (y - t) 0
        unfold lawWorstCaseDensity
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h0 (not_lt.mpr h),
          ite_eq_left_iff.mpr fun h ↦ absurd hα.2 h]
        change (if t < y then (1 - α)⁻¹ else if y = t then w else 0) * (y - t) =
          (1 - α)⁻¹ * max (y - t) 0
        split_ifs with hgt heq
        · rw [max_eq_left (sub_pos.mpr hgt).le]
        · rw [heq, sub_self, mul_zero, max_self, mul_zero]
        · rw [zero_mul, max_eq_right (sub_nonpos.mpr (le_of_not_gt hgt)), mul_zero]
      linarith
    have hd_int : Integrable d (P.map X) := Integrable.of_bound hd_meas.aestronglyMeasurable
      ((1 - α)⁻¹) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lawWorstCaseDensity_bounds hα y).1]
        exact (lawWorstCaseDensity_bounds hα y).2)
    have hcall_int : Integrable (fun y ↦ max (y - t) 0) (P.map X) := by
      simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hX_map t
    rw [hpt, integral_add (hd_int.const_mul t) (hcall_int.const_mul (1 - α)⁻¹),
      integral_const_mul, integral_const_mul, integral_lawWorstCaseDensity hα, mul_one,
      rvExpectedShortfall_apply, ← rockafellarUryasevObj_valueAtRisk hX_map ⟨h0, hα.2⟩,
      rockafellarUryasevObj_apply, valueAtRisk_apply]

/-- **Dual Measure Representation of Expected Shortfall**: for `α ∈ [0, 1)` and `X ∈ L¹(P)`,
`rvExpectedShortfall P α X` is the greatest expectation `∫ ω, X ω ∂Q` over
`Q ∈ cvarDualMeasureSet P α`. -/
theorem isGreatest_cvarDualMeasureSet {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    IsGreatest ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' cvarDualMeasureSet P α)
      (rvExpectedShortfall P α X) :=
  ⟨⟨P.withDensity (fun ω ↦ ENNReal.ofReal (cvarWorstCaseDensity P α X ω)),
    withDensity_cvarWorstCaseDensity_mem_cvarDualMeasureSet hX.aemeasurable hα,
    integral_withDensity_cvarWorstCaseDensity_eq_rvExpectedShortfall hX hα⟩,
   by
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_rvExpectedShortfall_of_mem_cvarDualMeasureSet hX hα hQ⟩

end DualMeasureRepresentation

/-! ### Concrete two-point benchmark witnesses -/

section BenchmarkWitnesses

private lemma cdf_map_uniformOn_fin2 (x : ℝ) :
    cdf ((uniformOn (Set.univ : Set (Fin 2))).map (fun i : Fin 2 ↦ (i.val : ℝ))) x =
      if x < 0 then 0 else if x < 1 then 1 / 2 else 1 := by
  have hm : Measurable (fun i : Fin 2 ↦ (i.val : ℝ)) := measurable_of_finite _
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hm.aemeasurable measurableSet_Iic]
  split_ifs with h0 h1
  · have he : ((fun i : Fin 2 ↦ (i.val : ℝ)) ⁻¹' Iic x) = ∅ := by
      ext i; fin_cases i <;> simp <;> linarith
    rw [he, measureReal_empty]
  · have he : ((fun i : Fin 2 ↦ (i.val : ℝ)) ⁻¹' Iic x) = {0} := by
      ext i; fin_cases i <;> simp <;> linarith
    rw [he, measureReal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
      Measure.count_singleton, ENNReal.toReal_div]; norm_num
  · have he : ((fun i : Fin 2 ↦ (i.val : ℝ)) ⁻¹' Iic x) = univ := by
      ext i; fin_cases i <;> simp <;> linarith
    rw [he, probReal_univ]

private lemma measureReal_Iio_map_uniformOn_fin2 (x : ℝ) :
    ((uniformOn (Set.univ : Set (Fin 2))).map (fun i : Fin 2 ↦ (i.val : ℝ))).real (Iio x) =
      if x ≤ 0 then 0 else if x ≤ 1 then 1 / 2 else 1 := by
  have hm : Measurable (fun i : Fin 2 ↦ (i.val : ℝ)) := measurable_of_finite _
  rw [map_measureReal_apply_of_aemeasurable hm.aemeasurable measurableSet_Iio]
  split_ifs with h0 h1
  · have he : ((fun i : Fin 2 ↦ (i.val : ℝ)) ⁻¹' Iio x) = ∅ := by
      ext i; fin_cases i <;> simp <;> linarith
    rw [he, measureReal_empty]
  · have he : ((fun i : Fin 2 ↦ (i.val : ℝ)) ⁻¹' Iio x) = {0} := by
      ext i; fin_cases i <;> simp <;> linarith
    rw [he, measureReal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
      Measure.count_singleton, ENNReal.toReal_div]; norm_num
  · have he : ((fun i : Fin 2 ↦ (i.val : ℝ)) ⁻¹' Iio x) = univ := by
      ext i; fin_cases i <;> simp <;> linarith
    rw [he, probReal_univ]

/-- **Non-singleton quantile interval witness**: under the uniform distribution on `{0, 1}`,
`erealQuantileInterval` at `α = 1 / 2` is the full unit interval `Set.Icc 0 1`. -/
theorem erealQuantileInterval_map_uniformOn_fin2_half :
    erealQuantileInterval ((uniformOn (Set.univ : Set (Fin 2))).map (fun i : Fin 2 ↦ (i.val : ℝ)))
      (1 / 2) = Set.Icc 0 1 := by
  have hm : Measurable (fun i : Fin 2 ↦ (i.val : ℝ)) := measurable_of_finite _
  have : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (Fin 2))).map (fun i : Fin 2 ↦ (i.val : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  ext x
  rw [mem_erealQuantileInterval_iff_measureReal ⟨by norm_num, by norm_num⟩,
    measureReal_Iio_map_uniformOn_fin2, cdf_map_uniformOn_fin2, Set.mem_Icc]
  split_ifs <;> refine ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Atom-splitting worst-case density witness**: on `Fin 2` at `α = 1 / 4`, the worst-case
Radon–Nikodym density assigns fractional weight `2 / 3 ∈ (0, (1 - 1 / 4)⁻¹)` to the atom `0`. -/
theorem cvarWorstCaseDensity_uniformOn_fin2_quarter_zero :
    cvarWorstCaseDensity (uniformOn (Set.univ : Set (Fin 2))) (1 / 4)
      (fun i : Fin 2 ↦ (i.val : ℝ)) 0 = 2 / 3 := by
  let P := uniformOn (Set.univ : Set (Fin 2))
  let X : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  have hq : (P.map X).quantile (1 / 4) = 0 := by
    rw [TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff _ ⟨by norm_num, by norm_num⟩,
      Fintype.card_fin]
    have h1 : (Finset.univ.filter fun i : Fin 2 ↦ X i < 0) = ∅ := by
      ext i; fin_cases i <;> simp [X]
    have h2 : (Finset.univ.filter fun i : Fin 2 ↦ X i ≤ 0) = {0} := by
      ext i; fin_cases i <;> simp [X]
    rw [h1, h2]; norm_num
  have hp0 : P.real {ω' : Fin 2 | X ω' = 0} = 1 / 2 := by
    have he : {ω' : Fin 2 | X ω' = 0} = {0} := by ext i; fin_cases i <;> simp [X]
    rw [he, measureReal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
      Measure.count_singleton, ENNReal.toReal_div]; norm_num
  rw [cvarWorstCaseDensity_apply, hq]
  dsimp only
  rw [cdf_map_uniformOn_fin2 0, hp0]
  simp; norm_num

/-- Under the uniform distribution on `Fin 2`, `rvExpectedShortfall` of `i ↦ (i : ℝ)` at
`α = 1 / 4` equals `2 / 3`. -/
theorem rvExpectedShortfall_uniformOn_fin2_quarter :
    rvExpectedShortfall (uniformOn (Set.univ : Set (Fin 2))) (1 / 4)
      (fun i : Fin 2 ↦ (i.val : ℝ)) = 2 / 3 := by
  let P := uniformOn (Set.univ : Set (Fin 2))
  let X : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  have hX : Integrable X P := Integrable.of_finite
  have hq : (P.map X).quantile (1 / 4) = 0 := by
    rw [TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff _ ⟨by norm_num, by norm_num⟩,
      Fintype.card_fin]
    have h1 : (Finset.univ.filter fun i : Fin 2 ↦ X i < 0) = ∅ := by
      ext i; fin_cases i <;> simp [X]
    have h2 : (Finset.univ.filter fun i : Fin 2 ↦ X i ≤ 0) = {0} := by
      ext i; fin_cases i <;> simp [X]
    rw [h1, h2]; norm_num
  have : IsProbabilityMeasure (Measure.map X P) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hX_map : Integrable id (Measure.map X P) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  rw [rvExpectedShortfall_apply, ← rockafellarUryasevObj_valueAtRisk hX_map
    ⟨by norm_num, by norm_num⟩, rockafellarUryasevObj_apply, valueAtRisk_apply, hq,
    integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
  simp [X]; norm_num

end BenchmarkWitnesses

end ProbabilityTheory
