module

public import PaperLib.Dynamics.Ergodic.BrinKatok.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support

/-!
# Brin–Katok Local Entropy Predicate, Measurability, Log Bridge, and Invariance

This module extends the canonical Brin–Katok local entropy carriers
`PaperLib.MeasureTheory.brinKatokLowerScale`, `PaperLib.MeasureTheory.brinKatokUpperScale`,
`PaperLib.MeasureTheory.brinKatokLowerEntropy`, and `PaperLib.MeasureTheory.brinKatokUpperEntropy`
from `PaperLib.Dynamics.Ergodic.BrinKatok.Basic` with:

- The coincidence predicate `PaperLib.MeasureTheory.HasLocalEntropy` (and its ergodic specialization
  `PaperLib.Ergodic.ae_hasLocalEntropy_kolmogorovSinaiEntropy`).
- Bridges between `PaperLib.MeasureTheory.negLogENNReal` and `ENNReal.log (·)⁻¹`, scale-to-entropy
  upper bounds, and Borel measurability of Bowen-ball measures and Brin–Katok scales and entropies.
- `μ`-a.e. positivity of open Bowen dynamical balls and real `-log / n` limit characterizations.
- Pointwise monotonicity and almost-everywhere invariance of Brin–Katok entropies under continuous
  measure-preserving maps (valid for both finite and infinite metric entropy).

## Main declarations

- `PaperLib.MeasureTheory.HasLocalEntropy`, `PaperLib.MeasureTheory.hasLocalEntropy_def`,
  `PaperLib.MeasureTheory.hasLocalEntropy_iff`,
  `PaperLib.Ergodic.ae_hasLocalEntropy_kolmogorovSinaiEntropy`.
- `PaperLib.MeasureTheory.negLogENNReal_eq_toENNReal_log_inv`,
  `PaperLib.MeasureTheory.coe_negLogENNReal_eq_ennreal_log_inv`,
  `PaperLib.MeasureTheory.brinKatokLowerScale_le_brinKatokLowerEntropy`,
  `PaperLib.MeasureTheory.brinKatokUpperScale_le_brinKatokUpperEntropy`.
- `PaperLib.MeasureTheory.measurable_negLogENNReal`,
  `PaperLib.MeasureTheory.measurable_measure_bowenBall`,
  `PaperLib.MeasureTheory.measurable_brinKatokUpperScale`,
  `PaperLib.MeasureTheory.measurable_brinKatokLowerScale`,
  `PaperLib.MeasureTheory.measurable_brinKatokUpperEntropy`,
  `PaperLib.MeasureTheory.measurable_brinKatokLowerEntropy`.
- `PaperLib.MeasureTheory.ae_pos_measure_bowenBall`,
  `PaperLib.MeasureTheory.coe_brinKatokLowerScale_eq_liminf_log_inv`,
  `PaperLib.MeasureTheory.coe_brinKatokUpperScale_eq_limsup_log_inv`,
  `PaperLib.MeasureTheory.coe_brinKatokLowerScale_eq_liminf`,
  `PaperLib.MeasureTheory.coe_brinKatokUpperScale_eq_limsup`,
  `PaperLib.MeasureTheory.toReal_brinKatokLowerScale_eq_liminf`,
  `PaperLib.MeasureTheory.toReal_brinKatokUpperScale_eq_limsup`,
  `PaperLib.MeasureTheory.HasLocalEntropy.tendsto_coe_liminf_neg_log_bowenBall_div`,
  `PaperLib.MeasureTheory.HasLocalEntropy.tendsto_coe_limsup_neg_log_bowenBall_div`,
  `PaperLib.MeasureTheory.HasLocalEntropy.tendsto_liminf_neg_log_bowenBall_div`,
  `PaperLib.MeasureTheory.HasLocalEntropy.tendsto_limsup_neg_log_bowenBall_div`.
- `PaperLib.MeasureTheory.brinKatokUpperScale_comp_le`,
  `PaperLib.MeasureTheory.brinKatokLowerScale_comp_le`,
  `PaperLib.MeasureTheory.brinKatokUpperEntropy_comp_le`,
  `PaperLib.MeasureTheory.brinKatokLowerEntropy_comp_le`,
  `PaperLib.MeasureTheory.ae_brinKatokUpperEntropy_comp_eq`,
  `PaperLib.MeasureTheory.ae_brinKatokLowerEntropy_comp_eq`.

## References

* Maria Carvalho, Sebastián A. Pérez, *A formula for the local metric pressure*,
  arXiv:1901.07198 (2019) (source licensed under CC BY 4.0).
-/

public section

open Dynamics Filter Finset Function Set _root_.MeasureTheory
open scoped ENNReal MeasureTheory Topology

namespace PaperLib.MeasureTheory

/-! ### Section 1: Coincidence Predicate and Logarithm / Scale Bridges -/

section PredicateAndScale

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Predicate stating that `(μ, f)` has Brin–Katok local entropy `h` at `x`: both the lower and
upper Brin–Katok local entropies equal `h`. -/
@[expose] def HasLocalEntropy (μ : Measure X) (f : X → X) (x : X) (h : ℝ≥0∞) : Prop :=
  brinKatokLowerEntropy μ f x = h ∧ brinKatokUpperEntropy μ f x = h

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasLocalEntropy`. -/
lemma hasLocalEntropy_def (μ : Measure X) (f : X → X) (x : X) (h : ℝ≥0∞) :
    HasLocalEntropy μ f x h =
      (brinKatokLowerEntropy μ f x = h ∧ brinKatokUpperEntropy μ f x = h) := rfl

/-- Characterization of `PaperLib.MeasureTheory.HasLocalEntropy`. -/
@[simp, grind =]
lemma hasLocalEntropy_iff {μ : Measure X} {f : X → X} {x : X} {h : ℝ≥0∞} :
    HasLocalEntropy μ f x h ↔
      brinKatokLowerEntropy μ f x = h ∧ brinKatokUpperEntropy μ f x = h := Iff.rfl

omit [PseudoMetricSpace X] [MeasurableSpace X] in
/-- For every `a : ℝ≥0∞`, `negLogENNReal a` equals `(ENNReal.log a⁻¹).toENNReal`. -/
lemma negLogENNReal_eq_toENNReal_log_inv (a : ℝ≥0∞) :
    negLogENNReal a = (ENNReal.log a⁻¹).toENNReal := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases ha_top : a = ⊤
  · subst ha_top; simp
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha ha_top
  rw [negLogENNReal_of_ne_zero ha,
    ENNReal.log_pos_real (ENNReal.inv_ne_zero.mpr ha_top) (ENNReal.inv_ne_top.mpr ha),
    ENNReal.toReal_inv, Real.log_inv]
  simp [EReal.toENNReal]

omit [PseudoMetricSpace X] [MeasurableSpace X] in
/-- For `a ≤ 1`, `(negLogENNReal a : EReal) = ENNReal.log a⁻¹`. -/
lemma coe_negLogENNReal_eq_ennreal_log_inv {a : ℝ≥0∞} (ha1 : a ≤ 1) :
    (negLogENNReal a : EReal) = ENNReal.log a⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha ha_top
  have ha_le : a.toReal ≤ 1 := (ENNReal.toReal_le_toReal ha_top ENNReal.one_ne_top).mpr ha1
  have hlog_nn : 0 ≤ -Real.log a.toReal := neg_nonneg.mpr (Real.log_nonpos ha_pos.le ha_le)
  rw [negLogENNReal_of_ne_zero ha, EReal.coe_ennreal_ofReal, max_eq_left hlog_nn,
    ENNReal.log_pos_real (ENNReal.inv_ne_zero.mpr ha_top) (ENNReal.inv_ne_top.mpr ha),
    ENNReal.toReal_inv, Real.log_inv]

/-- For `0 < ε`, `brinKatokLowerScale μ f ε x ≤ brinKatokLowerEntropy μ f x`. -/
theorem brinKatokLowerScale_le_brinKatokLowerEntropy (μ : Measure X) (f : X → X) (x : X)
    {ε : ℝ} (hε : 0 < ε) : brinKatokLowerScale μ f ε x ≤ brinKatokLowerEntropy μ f x := by
  rw [brinKatokLowerEntropy_def]
  exact le_iSup₂ (f := fun ε' (_ : ε' ∈ Set.Ioi (0 : ℝ)) ↦ brinKatokLowerScale μ f ε' x) ε hε

/-- For `0 < ε`, `brinKatokUpperScale μ f ε x ≤ brinKatokUpperEntropy μ f x`. -/
theorem brinKatokUpperScale_le_brinKatokUpperEntropy (μ : Measure X) (f : X → X) (x : X)
    {ε : ℝ} (hε : 0 < ε) : brinKatokUpperScale μ f ε x ≤ brinKatokUpperEntropy μ f x := by
  rw [brinKatokUpperEntropy_def]
  exact le_iSup₂ (f := fun ε' (_ : ε' ∈ Set.Ioi (0 : ℝ)) ↦ brinKatokUpperScale μ f ε' x) ε hε

end PredicateAndScale

/-! ### Section 2: Measurability of Bowen-Ball Measures and Brin–Katok Local Entropies -/

section Measurability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Borel measurability of `negLogENNReal : ℝ≥0∞ → ℝ≥0∞`. -/
theorem measurable_negLogENNReal : Measurable negLogENNReal := by
  have hfn : negLogENNReal = fun a : ℝ≥0∞ ↦ (ENNReal.log a⁻¹).toENNReal :=
    funext negLogENNReal_eq_toENNReal_log_inv
  rw [hfn]
  exact EReal.continuous_toENNReal.measurable.comp (continuous_inv.measurable.ennreal_log)

variable [SecondCountableTopology X] [OpensMeasurableSpace X]

/-- Measurability of `x ↦ μ (bowenBall f n x ε)` for a measurable map `f` and s-finite `μ`. -/
theorem measurable_measure_bowenBall {μ : Measure X} [SFinite μ] {f : X → X} (hf : Measurable f)
    (n : ℕ) (ε : ℝ) : Measurable fun x : X ↦ μ (bowenBall f n x ε) := by
  let S : Set (X × X) :=
    ⋂ k ∈ Finset.range n, {p : X × X | dist (f^[k] p.2) (f^[k] p.1) < ε}
  have hS_meas : MeasurableSet S := Finset.measurableSet_biInter _ fun k _ ↦
    (((hf.iterate k).comp measurable_snd).dist ((hf.iterate k).comp measurable_fst))
      measurableSet_Iio
  have hEq : (fun x : X ↦ μ (bowenBall f n x ε)) = fun x : X ↦ μ (Prod.mk x ⁻¹' S) := by
    funext x; congr 1; ext y
    simp only [mem_bowenBall_iff, Set.mem_preimage, Set.mem_iInter, Finset.mem_range, S,
      Set.mem_ofPred_eq]
  rw [hEq]; exact measurable_measure_prodMk_left hS_meas

/-- Measurability of `x ↦ brinKatokUpperScale μ f ε x`. -/
theorem measurable_brinKatokUpperScale {μ : Measure X} [SFinite μ] {f : X → X}
    (hf : Measurable f) (ε : ℝ) : Measurable fun x : X ↦ brinKatokUpperScale μ f ε x := by
  simp_rw [brinKatokUpperScale_def]
  exact Measurable.limsup fun n ↦
    (measurable_negLogENNReal.comp (measurable_measure_bowenBall hf n ε)).div_const (n : ℝ≥0∞)

/-- Measurability of `x ↦ brinKatokLowerScale μ f ε x`. -/
theorem measurable_brinKatokLowerScale {μ : Measure X} [SFinite μ] {f : X → X}
    (hf : Measurable f) (ε : ℝ) : Measurable fun x : X ↦ brinKatokLowerScale μ f ε x := by
  simp_rw [brinKatokLowerScale_def]
  exact Measurable.liminf fun n ↦
    (measurable_negLogENNReal.comp (measurable_measure_bowenBall hf n ε)).div_const (n : ℝ≥0∞)

/-- Measurability of `x ↦ brinKatokUpperEntropy μ f x`. -/
theorem measurable_brinKatokUpperEntropy {μ : Measure X} [SFinite μ] {f : X → X}
    (hf : Measurable f) : Measurable fun x : X ↦ brinKatokUpperEntropy μ f x := by
  rw [show (fun x ↦ brinKatokUpperEntropy μ f x) =
      fun x ↦ ⨆ k : ℕ, brinKatokUpperScale μ f (1 / ((k : ℝ) + 1)) x from
    funext fun x ↦ brinKatokUpperEntropy_eq_iSup_inv_succ μ f x]
  exact Measurable.iSup fun k ↦ measurable_brinKatokUpperScale hf _

/-- Measurability of `x ↦ brinKatokLowerEntropy μ f x`. -/
theorem measurable_brinKatokLowerEntropy {μ : Measure X} [SFinite μ] {f : X → X}
    (hf : Measurable f) : Measurable fun x : X ↦ brinKatokLowerEntropy μ f x := by
  rw [show (fun x ↦ brinKatokLowerEntropy μ f x) =
      fun x ↦ ⨆ k : ℕ, brinKatokLowerScale μ f (1 / ((k : ℝ) + 1)) x from
    funext fun x ↦ brinKatokLowerEntropy_eq_iSup_inv_succ μ f x]
  exact Measurable.iSup fun k ↦ measurable_brinKatokLowerScale hf _

end Measurability

/-! ### Section 3: Support Positivity and Real `-log / n` Bridge -/

section MeasurePosAndLogBridge

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- For continuous `f` on a second-countable pseudometric space, `μ`-a.e. `x` satisfies
`0 < μ (bowenBall f n x ε)` for all `n : ℕ` and all `ε > 0`. -/
theorem ae_pos_measure_bowenBall [SecondCountableTopology X]
    {f : X → X} (hf : Continuous f) :
    ∀ᵐ x ∂μ, ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε) := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx n ε hε
  exact (Measure.mem_support_iff_forall x).mp hx _ ((isOpen_bowenBall hf n x ε).mem_nhds
    (mem_bowenBall_iff.mpr fun k _ ↦ by simpa [dist_self] using hε))

omit [PseudoMetricSpace X] [MeasurableSpace X] in
private lemma coe_liminf_ennreal_eq (u : ℕ → ℝ≥0∞) :
    ((liminf u atTop : ℝ≥0∞) : EReal) = liminf (fun n : ℕ ↦ (u n : EReal)) atTop := by
  have hnn : 0 ≤ liminf (fun n : ℕ ↦ (u n : EReal)) atTop := by
    rw [← liminf_const (f := atTop (α := ℕ)) (0 : EReal)]
    exact liminf_le_liminf (Eventually.of_forall fun _ ↦ EReal.coe_ennreal_nonneg _)
  set L : ℝ≥0∞ := (liminf (fun n : ℕ ↦ (u n : EReal)) atTop).toENNReal
  have hL_eq : liminf (fun n : ℕ ↦ (u n : EReal)) atTop = (L : EReal) :=
    (EReal.coe_toENNReal hnn).symm
  rw [hL_eq, EReal.coe_ennreal_eq_coe_ennreal_iff]
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    obtain ⟨a, ha_lt, ha_inf⟩ := exists_between hlt
    have hev : ∀ᶠ n : ℕ in atTop, (a : EReal) ≤ (u n : EReal) :=
      (eventually_lt_of_lt_liminf ha_inf).mono fun _ hn ↦
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hn.le
    have h1 := EReal.toENNReal_le_toENNReal (le_liminf_of_le (by isBoundedDefault) hev)
    rw [EReal.toENNReal_coe] at h1
    exact not_le_of_gt ha_lt h1
  · by_contra hlt; push Not at hlt
    obtain ⟨a, ha_inf, ha_lt⟩ := exists_between hlt
    have ha_er : (a : EReal) < liminf (fun n : ℕ ↦ (u n : EReal)) atTop := by
      rw [hL_eq]; exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr ha_lt
    have hev : ∀ᶠ n : ℕ in atTop, a ≤ u n :=
      (eventually_lt_of_lt_liminf ha_er).mono fun _ hn ↦
        (EReal.coe_ennreal_lt_coe_ennreal_iff.mp hn).le
    exact not_le_of_gt ha_inf (le_liminf_of_le (by isBoundedDefault) hev)

omit [PseudoMetricSpace X] [MeasurableSpace X] in
private lemma coe_limsup_ennreal_eq (u : ℕ → ℝ≥0∞) :
    ((limsup u atTop : ℝ≥0∞) : EReal) = limsup (fun n : ℕ ↦ (u n : EReal)) atTop := by
  have hnn : 0 ≤ limsup (fun n : ℕ ↦ (u n : EReal)) atTop := by
    rw [← limsup_const (f := atTop (α := ℕ)) (0 : EReal)]
    exact limsup_le_limsup (Eventually.of_forall fun _ ↦ EReal.coe_ennreal_nonneg _)
  set L : ℝ≥0∞ := (limsup (fun n : ℕ ↦ (u n : EReal)) atTop).toENNReal
  have hL_eq : limsup (fun n : ℕ ↦ (u n : EReal)) atTop = (L : EReal) :=
    (EReal.coe_toENNReal hnn).symm
  rw [hL_eq, EReal.coe_ennreal_eq_coe_ennreal_iff]
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    obtain ⟨a, ha_lt, ha_sup⟩ := exists_between hlt
    have ha_er : limsup (fun n : ℕ ↦ (u n : EReal)) atTop < (a : EReal) := by
      rw [hL_eq]; exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr ha_lt
    have hev : ∀ᶠ n : ℕ in atTop, u n ≤ a :=
      (eventually_lt_of_limsup_lt ha_er).mono fun _ hn ↦
        (EReal.coe_ennreal_lt_coe_ennreal_iff.mp hn).le
    exact not_le_of_gt ha_sup (limsup_le_of_le (by isBoundedDefault) hev)
  · by_contra hlt; push Not at hlt
    obtain ⟨a, ha_sup, ha_lt⟩ := exists_between hlt
    have hev : ∀ᶠ n : ℕ in atTop, (u n : EReal) ≤ (a : EReal) :=
      (eventually_lt_of_limsup_lt ha_sup).mono fun _ hn ↦
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hn.le
    have h1 := EReal.toENNReal_le_toENNReal (limsup_le_of_le (by isBoundedDefault) hev)
    rw [EReal.toENNReal_coe] at h1
    exact not_le_of_gt ha_lt h1

omit [PseudoMetricSpace X] [MeasurableSpace X] in
private lemma coe_ennreal_div_nat (a : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    ((a / (n : ℝ≥0∞) : ℝ≥0∞) : EReal) = (a : EReal) / (n : EReal) := by
  have hn_pos : (0 : EReal) < (n : EReal) := Nat.cast_pos'.mpr hn
  have hn_top : (n : EReal) ≠ ⊤ := EReal.natCast_ne_top n
  cases a with
  | top =>
    rw [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n), EReal.coe_ennreal_top,
      EReal.top_div_of_pos_ne_top hn_pos hn_top]
  | coe r =>
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn),
      EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg r.coe_nonneg n.cast_nonneg),
      EReal.coe_ennreal_ofReal, max_eq_left r.coe_nonneg, ← EReal.coe_natCast, ← EReal.coe_div]

/-- Extended-real identification of `brinKatokLowerScale` with
`liminf (ENNReal.log (μ (bowenBall f n x ε))⁻¹ / n)` on probability spaces. -/
theorem coe_brinKatokLowerScale_eq_liminf_log_inv [IsProbabilityMeasure μ]
    (f : X → X) (ε : ℝ) (x : X) :
    (brinKatokLowerScale μ f ε x : EReal) =
      liminf (fun n : ℕ ↦ ENNReal.log (μ (bowenBall f n x ε))⁻¹ / (n : EReal)) atTop := by
  rw [brinKatokLowerScale_def, coe_liminf_ennreal_eq]
  refine liminf_congr ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  rw [coe_ennreal_div_nat _ hn, coe_negLogENNReal_eq_ennreal_log_inv
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)]

/-- Extended-real identification of `brinKatokUpperScale` with
`limsup (ENNReal.log (μ (bowenBall f n x ε))⁻¹ / n)` on probability spaces. -/
theorem coe_brinKatokUpperScale_eq_limsup_log_inv [IsProbabilityMeasure μ]
    (f : X → X) (ε : ℝ) (x : X) :
    (brinKatokUpperScale μ f ε x : EReal) =
      limsup (fun n : ℕ ↦ ENNReal.log (μ (bowenBall f n x ε))⁻¹ / (n : EReal)) atTop := by
  rw [brinKatokUpperScale_def, coe_limsup_ennreal_eq]
  refine limsup_congr ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  rw [coe_ennreal_div_nat _ hn, coe_negLogENNReal_eq_ennreal_log_inv
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)]

omit [PseudoMetricSpace X] in
private lemma ennreal_log_inv_measure_eq [IsFiniteMeasure μ] {s : Set X} (hs_pos : 0 < μ s) :
    ENNReal.log (μ s)⁻¹ = ((-Real.log (μ.real s) : ℝ) : EReal) := by
  rw [ENNReal.log_pos_real (ENNReal.inv_ne_zero.mpr (measure_ne_top μ s))
    (ENNReal.inv_ne_top.mpr hs_pos.ne'), ENNReal.toReal_inv, ← Measure.real_def, Real.log_inv]

/-- `EReal` identification of `brinKatokLowerScale` with `liminf (-log μ(B_n(x, ε)) / n)`. -/
theorem coe_brinKatokLowerScale_eq_liminf [IsProbabilityMeasure μ] {f : X → X} {x : X}
    {ε : ℝ} (hpos : ∀ n : ℕ, 0 < μ (bowenBall f n x ε)) :
    (brinKatokLowerScale μ f ε x : EReal) =
      liminf (fun n : ℕ ↦ ((-Real.log (μ.real (bowenBall f n x ε)) / (n : ℝ) : ℝ) : EReal))
        atTop := by
  rw [coe_brinKatokLowerScale_eq_liminf_log_inv]
  exact liminf_congr (Eventually.of_forall fun n ↦ by
    rw [ennreal_log_inv_measure_eq (hpos n), ← EReal.coe_natCast, EReal.coe_div])

/-- `EReal` identification of `brinKatokUpperScale` with `limsup (-log μ(B_n(x, ε)) / n)`. -/
theorem coe_brinKatokUpperScale_eq_limsup [IsProbabilityMeasure μ] {f : X → X} {x : X}
    {ε : ℝ} (hpos : ∀ n : ℕ, 0 < μ (bowenBall f n x ε)) :
    (brinKatokUpperScale μ f ε x : EReal) =
      limsup (fun n : ℕ ↦ ((-Real.log (μ.real (bowenBall f n x ε)) / (n : ℝ) : ℝ) : EReal))
        atTop := by
  rw [coe_brinKatokUpperScale_eq_limsup_log_inv]
  exact limsup_congr (Eventually.of_forall fun n ↦ by
    rw [ennreal_log_inv_measure_eq (hpos n), ← EReal.coe_natCast, EReal.coe_div])

omit [PseudoMetricSpace X] [MeasurableSpace X] in
private lemma toReal_liminf_coe_ereal_eq {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    {c : ℝ≥0∞} (hc : c < ⊤) (hlim : (c : EReal) = liminf (fun n : ℕ ↦ (u n : EReal)) atTop) :
    c.toReal = liminf u atTop := by
  have hc_eq : (c : EReal) = (c.toReal : EReal) := by
    rw [← ENNReal.ofReal_toReal hc.ne, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.ne]
  have hcob_ge : atTop.IsCoboundedUnder (· ≥ ·) u := by
    have hlt : liminf (fun n : ℕ ↦ (u n : EReal)) atTop < ((c.toReal + 1 : ℝ) : EReal) := by
      rw [← hlim, hc_eq]; exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
    refine ⟨c.toReal + 1, fun a ha ↦ ?_⟩
    obtain ⟨_, h1, h2⟩ := ((eventually_map.mp ha).and_frequently
      (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt)).exists
    exact h1.trans (EReal.coe_lt_coe_iff.mp h2).le
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hu_nn)⟩
  refine le_antisymm (le_of_forall_lt fun r hr ↦ ?_) (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
  · have hlt : (((r + c.toReal) / 2 : ℝ) : EReal) < liminf (fun n : ℕ ↦ (u n : EReal)) atTop := by
      rw [← hlim, hc_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hle := le_liminf_of_le hcob_ge
      ((eventually_lt_of_lt_liminf hlt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)
    linarith
  · have hgt : liminf (fun n : ℕ ↦ (u n : EReal)) atTop < (r : EReal) := by
      rw [← hlim, hc_eq]; exact EReal.coe_lt_coe_iff.mpr hr
    exact liminf_le_of_frequently_le ((frequently_lt_of_liminf_lt (by isBoundedDefault) hgt).mono
      fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le) hbdd_ge

omit [PseudoMetricSpace X] [MeasurableSpace X] in
private lemma toReal_limsup_coe_ereal_eq {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    {c : ℝ≥0∞} (hc : c < ⊤) (hlim : (c : EReal) = limsup (fun n : ℕ ↦ (u n : EReal)) atTop) :
    c.toReal = limsup u atTop := by
  have hc_eq : (c : EReal) = (c.toReal : EReal) := by
    rw [← ENNReal.ofReal_toReal hc.ne, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.ne]
  have hlt1 : limsup (fun n : ℕ ↦ (u n : EReal)) atTop < ((c.toReal + 1 : ℝ) : EReal) := by
    rw [← hlim, hc_eq]; exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) u := ⟨c.toReal + 1, eventually_map.mpr
    ((eventually_lt_of_limsup_lt hlt1).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)⟩
  have hcob_le : atTop.IsCoboundedUnder (· ≤ ·) u :=
    ⟨0, fun _ ha ↦ let ⟨n, h⟩ := (eventually_map.mp ha).exists; (hu_nn n).trans h⟩
  refine le_antisymm (le_of_forall_lt fun r hr ↦ ?_) (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
  · have hlt : (((r + c.toReal) / 2 : ℝ) : EReal) < limsup (fun n : ℕ ↦ (u n : EReal)) atTop := by
      rw [← hlim, hc_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hle := le_limsup_of_frequently_le ((frequently_lt_of_lt_limsup (by isBoundedDefault)
      hlt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le) hbdd_le
    linarith
  · have hgt : limsup (fun n : ℕ ↦ (u n : EReal)) atTop < (r : EReal) := by
      rw [← hlim, hc_eq]; exact EReal.coe_lt_coe_iff.mpr hr
    exact limsup_le_of_le hcob_le
      ((eventually_lt_of_limsup_lt hgt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)

omit [PseudoMetricSpace X] in
private lemma neg_log_measureReal_div_nonneg [IsProbabilityMeasure μ] {s : Set X}
    (hs_pos : 0 < μ s) (n : ℕ) : 0 ≤ -Real.log (μ.real s) / (n : ℝ) :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos
    (ENNReal.toReal_pos hs_pos.ne' (measure_ne_top μ s)).le
    ((measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ))) (Nat.cast_nonneg n)

/-- Real identification of `(brinKatokLowerScale μ f ε x).toReal` with
`liminf (-log μ(B_n(x, ε)) / n)`. -/
theorem toReal_brinKatokLowerScale_eq_liminf [IsProbabilityMeasure μ] {f : X → X} {x : X}
    {ε : ℝ} (hpos : ∀ n : ℕ, 0 < μ (bowenBall f n x ε))
    (hfin : brinKatokLowerScale μ f ε x < ⊤) :
    (brinKatokLowerScale μ f ε x).toReal =
      liminf (fun n : ℕ ↦ -Real.log (μ.real (bowenBall f n x ε)) / (n : ℝ)) atTop :=
  toReal_liminf_coe_ereal_eq (fun n ↦ neg_log_measureReal_div_nonneg (hpos n) n) hfin
    (coe_brinKatokLowerScale_eq_liminf hpos)

/-- Real identification of `(brinKatokUpperScale μ f ε x).toReal` with
`limsup (-log μ(B_n(x, ε)) / n)`. -/
theorem toReal_brinKatokUpperScale_eq_limsup [IsProbabilityMeasure μ] {f : X → X} {x : X}
    {ε : ℝ} (hpos : ∀ n : ℕ, 0 < μ (bowenBall f n x ε))
    (hfin : brinKatokUpperScale μ f ε x < ⊤) :
    (brinKatokUpperScale μ f ε x).toReal =
      limsup (fun n : ℕ ↦ -Real.log (μ.real (bowenBall f n x ε)) / (n : ℝ)) atTop :=
  toReal_limsup_coe_ereal_eq (fun n ↦ neg_log_measureReal_div_nonneg (hpos n) n) hfin
    (coe_brinKatokUpperScale_eq_limsup hpos)

/-- `EReal` scale-limit form of `HasLocalEntropy` (`liminf (-log μ(B_n(x, ε)) / n) → h`). -/
theorem HasLocalEntropy.tendsto_coe_liminf_neg_log_bowenBall_div [IsProbabilityMeasure μ]
    {f : X → X} {x : X} {h : ℝ≥0∞} (hloc : HasLocalEntropy μ f x h)
    (hpos : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε)) :
    Tendsto (fun ε : ℝ ↦
        liminf (fun n : ℕ ↦ ((-Real.log (μ.real (bowenBall f n x ε)) / (n : ℝ) : ℝ) : EReal))
          atTop) (𝓝[>] 0) (𝓝 (h : EReal)) :=
  ((continuous_coe_ennreal_ereal.tendsto h).comp
    (hloc.1 ▸ tendsto_brinKatokLowerScale μ f x)).congr'
    (eventually_nhdsWithin_of_forall fun _ hε ↦ coe_brinKatokLowerScale_eq_liminf fun n ↦
      hpos n hε)

/-- `EReal` scale-limit form of `HasLocalEntropy` (`limsup (-log μ(B_n(x, ε)) / n) → h`). -/
theorem HasLocalEntropy.tendsto_coe_limsup_neg_log_bowenBall_div [IsProbabilityMeasure μ]
    {f : X → X} {x : X} {h : ℝ≥0∞} (hloc : HasLocalEntropy μ f x h)
    (hpos : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε)) :
    Tendsto (fun ε : ℝ ↦
        limsup (fun n : ℕ ↦ ((-Real.log (μ.real (bowenBall f n x ε)) / (n : ℝ) : ℝ) : EReal))
          atTop) (𝓝[>] 0) (𝓝 (h : EReal)) :=
  ((continuous_coe_ennreal_ereal.tendsto h).comp
    (hloc.2 ▸ tendsto_brinKatokUpperScale μ f x)).congr'
    (eventually_nhdsWithin_of_forall fun _ hε ↦ coe_brinKatokUpperScale_eq_limsup fun n ↦
      hpos n hε)

/-- Real scale-limit form of `HasLocalEntropy` for finite `h`
(`liminf (-log μ(B_n(x, ε)) / n)`). -/
theorem HasLocalEntropy.tendsto_liminf_neg_log_bowenBall_div [IsProbabilityMeasure μ]
    {f : X → X} {x : X} {h : ℝ≥0∞} (hloc : HasLocalEntropy μ f x h) (hfin : h < ⊤)
    (hpos : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε)) :
    Tendsto (fun ε : ℝ ↦ liminf (fun n : ℕ ↦ -Real.log (μ.real (bowenBall f n x ε)) / (n : ℝ))
        atTop) (𝓝[>] 0) (𝓝 h.toReal) :=
  ((ENNReal.tendsto_toReal hfin.ne).comp
    (hloc.1 ▸ tendsto_brinKatokLowerScale μ f x)).congr'
    (eventually_nhdsWithin_of_forall fun _ hε ↦ toReal_brinKatokLowerScale_eq_liminf
      (fun n ↦ hpos n hε)
      ((brinKatokLowerScale_le_brinKatokLowerEntropy μ f x hε).trans_lt (hloc.1 ▸ hfin)))

/-- Real scale-limit form of `HasLocalEntropy` for finite `h`
(`limsup (-log μ(B_n(x, ε)) / n)`). -/
theorem HasLocalEntropy.tendsto_limsup_neg_log_bowenBall_div [IsProbabilityMeasure μ]
    {f : X → X} {x : X} {h : ℝ≥0∞} (hloc : HasLocalEntropy μ f x h) (hfin : h < ⊤)
    (hpos : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → 0 < μ (bowenBall f n x ε)) :
    Tendsto (fun ε : ℝ ↦ limsup (fun n : ℕ ↦ -Real.log (μ.real (bowenBall f n x ε)) / (n : ℝ))
        atTop) (𝓝[>] 0) (𝓝 h.toReal) :=
  ((ENNReal.tendsto_toReal hfin.ne).comp
    (hloc.2 ▸ tendsto_brinKatokUpperScale μ f x)).congr'
    (eventually_nhdsWithin_of_forall fun _ hε ↦ toReal_brinKatokUpperScale_eq_limsup
      (fun n ↦ hpos n hε)
      ((brinKatokUpperScale_le_brinKatokUpperEntropy μ f x hε).trans_lt (hloc.2 ▸ hfin)))

end MeasurePosAndLogBridge

/-! ### Section 4: Invariance of Local Entropies Under `f` -/

section Invariance

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
private lemma bowenBall_succ_subset_preimage (f : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    bowenBall f (n + 1) x ε ⊆ f ⁻¹' bowenBall f n (f x) ε := fun y hy k hk ↦ by
  simpa only [Function.iterate_succ_apply] using
    mem_bowenBall_iff.mp hy (k + 1) (Nat.succ_lt_succ hk)

private lemma negLogENNReal_bowenBall_comp_le [OpensMeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (x : X) (ε : ℝ) (n : ℕ) :
    negLogENNReal (μ (bowenBall f n (f x) ε)) ≤
      negLogENNReal (μ (bowenBall f (n + 1) x ε)) := by
  refine negLogENNReal_anti ?_
  rw [← hmp.measure_preimage (isOpen_bowenBall hf n (f x) ε).measurableSet.nullMeasurableSet]
  exact measure_mono (bowenBall_succ_subset_preimage f n x ε)

private lemma ennreal_div_nat_eq_div_succ_mul (a : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    a / (n : ℝ≥0∞) =
      (a / ((n + 1 : ℕ) : ℝ≥0∞)) * (((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← mul_assoc (((n + 1 : ℕ) : ℝ≥0∞)⁻¹),
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top (n + 1)),
    one_mul]

private lemma eventually_succ_div_nat_le_of_one_lt {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, (((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) ≤ ENNReal.ofReal c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c - 1))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnN : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N 1).trans hn)
  have hc_sub : 0 < c - 1 := sub_pos.mpr hc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ c := by
    rw [div_le_iff₀ hn_pos]
    have hmul : 1 < (n : ℝ) * (c - 1) := (div_lt_iff₀ hc_sub).mp (hN.trans_le hnN)
    push_cast
    linarith
  rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_div_of_pos hn_pos]
  exact ENNReal.ofReal_le_ofReal hdiv

private lemma exists_mul_factor_between {L R : ℝ≥0∞} (hLR : L < R) :
    ∃ (A : ℝ≥0∞) (c : ℝ), L < A ∧ 1 < c ∧ A * ENNReal.ofReal c < R := by
  obtain ⟨B, hLB, hBR⟩ := exists_between hLR
  obtain ⟨A, hLA, hAB⟩ := exists_between hLB
  have hA_pos : 0 < A := (zero_le : 0 ≤ L).trans_lt hLA
  have hA_top : A ≠ ⊤ := ((hAB.trans hBR).trans_le le_top).ne
  have hAB_real : A.toReal < B.toReal := (ENNReal.toReal_lt_toReal hA_top
    ((hBR.trans_le le_top).ne)).mpr hAB
  have hA_real_pos : 0 < A.toReal := ENNReal.toReal_pos hA_pos.ne' hA_top
  let c : ℝ := (A.toReal + B.toReal) / (2 * A.toReal)
  have hc : 1 < c := by dsimp [c]; rw [one_lt_div (by positivity)]; linarith
  have hmul : A * ENNReal.ofReal c < B := by
    rw [← ENNReal.ofReal_toReal hA_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_toReal ((hBR.trans_le le_top).ne),
      ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos ((zero_le : 0 ≤ L).trans_lt hLB).ne'
        ((hBR.trans_le le_top).ne))]
    dsimp [c]
    have hmul_eq : A.toReal * ((A.toReal + B.toReal) / (2 * A.toReal)) =
        (A.toReal + B.toReal) / 2 := by
      field_simp [hA_real_pos.ne']
    linarith
  exact ⟨A, c, hLA, hc, hmul.trans hBR⟩

/-- Pointwise inequality `brinKatokUpperScale μ f ε (f x) ≤ brinKatokUpperScale μ f ε x`. -/
theorem brinKatokUpperScale_comp_le [OpensMeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (x : X) (ε : ℝ) :
    brinKatokUpperScale μ f ε (f x) ≤ brinKatokUpperScale μ f ε x := by
  by_contra hlt; push Not at hlt
  obtain ⟨A, c, hLA, hc, hAR⟩ := exists_mul_factor_between hlt
  have hLA' : limsup (fun n : ℕ ↦ negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)) atTop <
      A := by simpa only [brinKatokUpperScale_def] using hLA
  have hev1 : ∀ᶠ n : ℕ in atTop,
      negLogENNReal (μ (bowenBall f (n + 1) x ε)) / ((n + 1 : ℕ) : ℝ≥0∞) < A :=
    (tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt hLA')
  have hev_le : ∀ᶠ n : ℕ in atTop,
      negLogENNReal (μ (bowenBall f n (f x) ε)) / (n : ℝ≥0∞) ≤ A * ENNReal.ofReal c := by
    filter_upwards [eventually_ge_atTop 1, hev1,
      eventually_succ_div_nat_le_of_one_lt hc] with n hn hlt_n hc_n
    calc negLogENNReal (μ (bowenBall f n (f x) ε)) / (n : ℝ≥0∞)
        ≤ negLogENNReal (μ (bowenBall f (n + 1) x ε)) / (n : ℝ≥0∞) :=
            ENNReal.div_le_div_right (negLogENNReal_bowenBall_comp_le hf hmp x ε n) _
      _ = (negLogENNReal (μ (bowenBall f (n + 1) x ε)) / ((n + 1 : ℕ) : ℝ≥0∞)) *
            (((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) :=
            ennreal_div_nat_eq_div_succ_mul _ hn
      _ ≤ A * ENNReal.ofReal c := mul_le_mul' hlt_n.le hc_n
  have hsup_le : brinKatokUpperScale μ f ε (f x) ≤ A * ENNReal.ofReal c := by
    rw [brinKatokUpperScale_def]
    exact limsup_le_of_le (by isBoundedDefault) hev_le
  exact not_le_of_gt hAR hsup_le

/-- Pointwise inequality `brinKatokLowerScale μ f ε (f x) ≤ brinKatokLowerScale μ f ε x`. -/
theorem brinKatokLowerScale_comp_le [OpensMeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (x : X) (ε : ℝ) :
    brinKatokLowerScale μ f ε (f x) ≤ brinKatokLowerScale μ f ε x := by
  by_contra hlt; push Not at hlt
  obtain ⟨A, c, hLA, hc, hAR⟩ := exists_mul_factor_between hlt
  have hLA' : liminf (fun n : ℕ ↦ negLogENNReal (μ (bowenBall f n x ε)) / (n : ℝ≥0∞)) atTop <
      A := by simpa only [brinKatokLowerScale_def] using hLA
  have hfreq1 : ∃ᶠ n : ℕ in atTop,
      negLogENNReal (μ (bowenBall f (n + 1) x ε)) / ((n + 1 : ℕ) : ℝ≥0∞) < A := by
    rw [frequently_atTop]; intro N
    have hfreq := frequently_atTop.mp (frequently_lt_of_liminf_lt (by isBoundedDefault) hLA')
    obtain ⟨m, hm, hmA⟩ := hfreq (N + 1)
    exact ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hfreq_le : ∃ᶠ n : ℕ in atTop,
      negLogENNReal (μ (bowenBall f n (f x) ε)) / (n : ℝ≥0∞) ≤ A * ENNReal.ofReal c := by
    refine (hfreq1.and_eventually ((eventually_ge_atTop 1).and
      (eventually_succ_div_nat_le_of_one_lt hc))).mono fun n ⟨hlt_n, hn, hc_n⟩ ↦ ?_
    calc negLogENNReal (μ (bowenBall f n (f x) ε)) / (n : ℝ≥0∞)
        ≤ negLogENNReal (μ (bowenBall f (n + 1) x ε)) / (n : ℝ≥0∞) :=
            ENNReal.div_le_div_right (negLogENNReal_bowenBall_comp_le hf hmp x ε n) _
      _ = (negLogENNReal (μ (bowenBall f (n + 1) x ε)) / ((n + 1 : ℕ) : ℝ≥0∞)) *
            (((n + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) :=
            ennreal_div_nat_eq_div_succ_mul _ hn
      _ ≤ A * ENNReal.ofReal c := mul_le_mul' hlt_n.le hc_n
  have hinf_le : brinKatokLowerScale μ f ε (f x) ≤ A * ENNReal.ofReal c := by
    rw [brinKatokLowerScale_def]
    exact liminf_le_of_frequently_le hfreq_le (by isBoundedDefault)
  exact not_le_of_gt hAR hinf_le

/-- Pointwise inequality `brinKatokUpperEntropy μ f (f x) ≤ brinKatokUpperEntropy μ f x`. -/
theorem brinKatokUpperEntropy_comp_le [OpensMeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (x : X) :
    brinKatokUpperEntropy μ f (f x) ≤ brinKatokUpperEntropy μ f x :=
  iSup₂_mono fun _ _ ↦ brinKatokUpperScale_comp_le hf hmp x _

/-- Pointwise inequality `brinKatokLowerEntropy μ f (f x) ≤ brinKatokLowerEntropy μ f x`. -/
theorem brinKatokLowerEntropy_comp_le [OpensMeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ) (x : X) :
    brinKatokLowerEntropy μ f (f x) ≤ brinKatokLowerEntropy μ f x :=
  iSup₂_mono fun _ _ ↦ brinKatokLowerScale_comp_le hf hmp x _

omit [PseudoMetricSpace X] in
private lemma ae_comp_eq_of_comp_le_ennreal {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → X} (hmp : MeasurePreserving f μ μ) {g : X → ℝ≥0∞} (hg : Measurable g)
    (hle : ∀ x : X, g (f x) ≤ g x) : ∀ᵐ x ∂μ, g (f x) = g x := by
  have hm : ∀ m : ℕ, ∀ᵐ x ∂μ, min (g (f x)) (m : ℝ≥0∞) = min (g x) (m : ℝ≥0∞) := fun m ↦ by
    let gm : X → ℝ≥0∞ := fun x ↦ min (g x) (m : ℝ≥0∞)
    have hgm_meas : Measurable gm := hg.min measurable_const
    have hgm_le : ∀ x : X, gm (f x) ≤ gm x := fun x ↦ min_le_min (hle x) le_rfl
    have hgm_int_lt : ∫⁻ x, gm x ∂μ < ⊤ := by
      refine (lintegral_mono fun _ ↦ min_le_right _ _).trans_lt ?_
      rw [lintegral_const]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (measure_lt_top μ _)
    have hcomp_eq : ∫⁻ x, gm (f x) ∂μ = ∫⁻ x, gm x ∂μ := hmp.lintegral_comp hgm_meas
    have hadd : ∫⁻ x, gm x ∂μ = ∫⁻ x, (gm ∘ f) x ∂μ + ∫⁻ x, (gm x - gm (f x)) ∂μ := by
      rw [← lintegral_add_left (hgm_meas.comp hmp.measurable)]
      exact lintegral_congr fun x ↦ (add_tsub_cancel_of_le (hgm_le x)).symm
    have hadd' : ∫⁻ x, gm (f x) ∂μ + ∫⁻ x, (gm x - gm (f x)) ∂μ = ∫⁻ x, gm (f x) ∂μ + 0 := by
      dsimp only [Function.comp_apply] at hadd; rw [← hadd, hcomp_eq, add_zero]
    filter_upwards [(lintegral_eq_zero_iff (hgm_meas.sub (hgm_meas.comp hmp.measurable))).mp
      ((ENNReal.add_right_inj (hcomp_eq ▸ hgm_int_lt).ne).mp hadd')] with x hx
    exact le_antisymm (hgm_le x) (tsub_eq_zero_iff_le.mp hx)
  filter_upwards [ae_all_iff.mpr hm] with x hx
  refine le_antisymm (hle x) ?_; by_contra hlt; push Not at hlt
  obtain ⟨m, hm_gt⟩ := ENNReal.exists_nat_gt (hlt.trans_le le_top).ne
  have hm_eq := hx m; rw [min_eq_left hm_gt.le] at hm_eq
  have : g x ≤ g (f x) := by
    rcases le_total (g x) (m : ℝ≥0∞) with hgm | hgm
    · rw [min_eq_left hgm] at hm_eq; exact hm_eq.symm.le
    · rw [min_eq_right hgm] at hm_eq; exact absurd (hm_eq ▸ hm_gt) (lt_irrefl _)
  exact not_lt_of_ge this hlt

/-- Almost-everywhere `f`-invariance of `brinKatokUpperEntropy` (works even when `h_μ(f) = ⊤`). -/
theorem ae_brinKatokUpperEntropy_comp_eq [SecondCountableTopology X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → X} (hf : Continuous f)
    (hmp : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, brinKatokUpperEntropy μ f (f x) = brinKatokUpperEntropy μ f x :=
  ae_comp_eq_of_comp_le_ennreal hmp (measurable_brinKatokUpperEntropy hf.measurable)
    (brinKatokUpperEntropy_comp_le hf hmp)

/-- Almost-everywhere `f`-invariance of `brinKatokLowerEntropy` (works even when `h_μ(f) = ⊤`). -/
theorem ae_brinKatokLowerEntropy_comp_eq [SecondCountableTopology X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → X} (hf : Continuous f)
    (hmp : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, brinKatokLowerEntropy μ f (f x) = brinKatokLowerEntropy μ f x :=
  ae_comp_eq_of_comp_le_ennreal hmp (measurable_brinKatokLowerEntropy hf.measurable)
    (brinKatokLowerEntropy_comp_le hf hmp)

end Invariance

end PaperLib.MeasureTheory

namespace PaperLib.Ergodic

open PaperLib.MeasureTheory _root_.MeasureTheory

/-- **Ergodic Brin–Katok local entropy equivalence (`HasLocalEntropy` form)**:
for a continuous ergodic transformation on a compact Borel metric space, `(μ, f)` has local
entropy `kolmogorovSinaiEntropy f μ` `μ`-almost everywhere (wrapping
`PaperLib.MeasureTheory.brinKatok_ae_eq_kolmogorovSinaiEntropy`). -/
theorem ae_hasLocalEntropy_kolmogorovSinaiEntropy {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}
    (hf : Continuous f) (hErg : _root_.Ergodic f μ) :
    ∀ᵐ x ∂μ, HasLocalEntropy μ f x (kolmogorovSinaiEntropy f μ) :=
  (brinKatok_ae_eq_kolmogorovSinaiEntropy hf hErg).mono fun _ h ↦ h

end PaperLib.Ergodic
