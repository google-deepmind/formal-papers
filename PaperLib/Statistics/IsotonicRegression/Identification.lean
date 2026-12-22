module

public import PaperLib.Statistics.IsotonicRegression.Basic
public import PaperLib.Statistics.IsotonicRegression.MinMax
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Univariate Isotonic Regression for Identifiable Functionals and Bayes-Risk Elicitation

General order-restricted regression theory for univariate functionals induced by a directional
identification function $V : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, together with
order-sensitivity of elementary score mixtures and generalized Bregman elicitation of a
functional paired with its Bayes risk.

## Main declarations

- `ProbabilityTheory.IsIdentificationFun`: predicate asserting that $x \mapsto V(x, y)$ is
  monotone nondecreasing and left-continuous for every $y \in \mathbb{R}$, instantiated on linear
  (mean) and step (quantile) identification functions.
- `ProbabilityTheory.idFunctionalLower`, `ProbabilityTheory.idFunctionalUpper`: lower and upper
  endpoints $T^{-}(P_S^w)$ and $T^{+}(P_S^w)$ of the induced interval functional on a weighted
  finite sample.
- `ProbabilityTheory.elemIdScore`, `ProbabilityTheory.mixtureIdLoss`,
  `ProbabilityTheory.isOrderSensitiveId`, `ProbabilityTheory.isOrderSensitiveId_mixtureIdLoss`:
  elementary scoring functions $S_{\eta, 1}(x_1, y)$, locally finite mixture losses
  $\int S_{\eta, 1}(x_1, y)\, dH_1(\eta)$, and order sensitivity under open-interval positivity.
- `ProbabilityTheory.isotoneIdLower`, `ProbabilityTheory.isotoneIdUpper`: lower and upper
  isotonic estimators defined via $\max$--$\min$ over induced upper and lower sets, with
  $\min$--$\max$ duality, superlevel-set characterization, optimality, and solution sandwich
  bounds.
- `ProbabilityTheory.bregmanBayesScore`, `ProbabilityTheory.bregmanBayesScore_consistent`,
  `ProbabilityTheory.bregmanBayesScore_strictlyConsistent`: generalized Bregman scoring function
  for a functional paired with its Bayes risk and its consistency / strict consistency theorems.

## References

* Anja Mühlemann, Johanna F. Ziegel, *Isotonic regression for functionals of elicitation
  complexity greater than one*, arXiv:2106.15369 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Identification functions and induced interval functionals -/

section IdentificationDefs

/-- A function `V : ℝ → ℝ → ℝ` is an identification function if `x ↦ V x y` is monotone
nondecreasing and left-continuous for every `y : ℝ`. -/
def IsIdentificationFun (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, Monotone (fun x ↦ V x y) ∧ ∀ x : ℝ, ContinuousWithinAt (fun t ↦ V t y) (Iic x) x

theorem isIdentificationFun_def (V : ℝ → ℝ → ℝ) :
    IsIdentificationFun V ↔
      ∀ y : ℝ, Monotone (fun x ↦ V x y) ∧
        ∀ x : ℝ, ContinuousWithinAt (fun t ↦ V t y) (Iic x) x := Iff.rfl

@[simp, grind =] theorem isIdentificationFun_iff {V : ℝ → ℝ → ℝ} :
    IsIdentificationFun V ↔
      ∀ y : ℝ, Monotone (fun x ↦ V x y) ∧
        ∀ x : ℝ, ContinuousWithinAt (fun t ↦ V t y) (Iic x) x := Iff.rfl

theorem IsIdentificationFun.monotone {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) (y : ℝ) :
    Monotone (fun x ↦ V x y) := (hV y).1

theorem IsIdentificationFun.leftContinuous {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    (y x : ℝ) : ContinuousWithinAt (fun t ↦ V t y) (Iic x) x := (hV y).2 x

/-- The linear identification function `V(x, y) = x - y` for the expectation is an identification
function. -/
theorem IsIdentificationFun.of_linear : IsIdentificationFun (fun x y : ℝ ↦ x - y) := fun y ↦
  ⟨fun _ _ h ↦ sub_le_sub_right h y,
    fun _ ↦ (continuous_id.sub continuous_const).continuousWithinAt⟩

/-- The step identification function `V(x, y) = 1{y < x} - α` for the `α`-quantile is an
identification function. -/
theorem IsIdentificationFun.of_quantile (α : ℝ) :
    IsIdentificationFun (fun x y : ℝ ↦ (if y < x then (1 : ℝ) else 0) - α) := by
  intro y
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · by_cases hya : y < a
    · simp [hya, lt_of_lt_of_le hya hab]
    · by_cases hyb : y < b <;> simp [hya, hyb]
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases hyx : y < x
    · refine ⟨x - y, sub_pos.mpr hyx, fun t ht hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hyt : y < t := by linarith
      simp [hyx, hyt, hε]
    · refine ⟨1, zero_lt_one, fun t ht _ ↦ ?_⟩
      have hyt : ¬ y < t := not_lt.mpr (le_trans ht (not_lt.mp hyx))
      simp [hyx, hyt, hε]

theorem IsIdentificationFun.weightedSum_monotone {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i) :
    Monotone (fun x ↦ ∑ i ∈ S, w i * V x (y i)) :=
  fun _ _ hab ↦ Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left ((hV.monotone (y i)) hab) (hw i hi)

theorem IsIdentificationFun.weightedSum_leftContinuous {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) (w y : ι → ℝ) (S : Finset ι) (x : ℝ) :
    ContinuousWithinAt (fun t ↦ ∑ i ∈ S, w i * V t (y i)) (Iic x) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | @insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, w i * V t (y i)) =
        fun t ↦ w a * V t (y a) + ∑ i ∈ s, w i * V t (y i) := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (continuousWithinAt_const.mul (hV.leftContinuous (y a) x)).add ih

/-- Lower endpoint `T⁻(P_S^w) = sup {x | ∑ i ∈ S, w i * V x (y i) < 0}`. -/
@[expose] noncomputable def idFunctionalLower {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ)
    (S : Finset ι) : ℝ :=
  sSup {x : ℝ | ∑ i ∈ S, w i * V x (y i) < 0}

theorem idFunctionalLower_def {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (S : Finset ι) :
    idFunctionalLower V w y S = sSup {x : ℝ | ∑ i ∈ S, w i * V x (y i) < 0} := rfl

/-- Upper endpoint `T⁺(P_S^w) = inf {x | 0 < ∑ i ∈ S, w i * V x (y i)}`. -/
@[expose] noncomputable def idFunctionalUpper {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ)
    (S : Finset ι) : ℝ :=
  sInf {x : ℝ | 0 < ∑ i ∈ S, w i * V x (y i)}

theorem idFunctionalUpper_def {ι : Type*} (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (S : Finset ι) :
    idFunctionalUpper V w y S = sInf {x : ℝ | 0 < ∑ i ∈ S, w i * V x (y i)} := rfl

private lemma bddAbove_negSet {ι : Type*} {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpos : ∃ b : ℝ, 0 < ∑ i ∈ S, w i * V b (y i)) :
    BddAbove {x : ℝ | ∑ i ∈ S, w i * V x (y i) < 0} := by
  obtain ⟨b, hb⟩ := hpos
  refine ⟨b, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmono := hV.weightedSum_monotone (y := y) hw hlt.le
  linarith [show ∑ i ∈ S, w i * V x (y i) < 0 from hx]

private lemma bddBelow_posSet {ι : Type*} {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hneg : ∃ a : ℝ, ∑ i ∈ S, w i * V a (y i) < 0) :
    BddBelow {x : ℝ | 0 < ∑ i ∈ S, w i * V x (y i)} := by
  obtain ⟨a, ha⟩ := hneg
  refine ⟨a, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmono := hV.weightedSum_monotone (y := y) hw hlt.le
  linarith [show 0 < ∑ i ∈ S, w i * V x (y i) from hx]

theorem idFunctionalLower_le_idFunctionalUpper {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hneg : ∃ a : ℝ, ∑ i ∈ S, w i * V a (y i) < 0)
    (hpos : ∃ b : ℝ, 0 < ∑ i ∈ S, w i * V b (y i)) :
    idFunctionalLower V w y S ≤ idFunctionalUpper V w y S := by
  refine csSup_le hneg fun x hx ↦ le_csInf hpos fun z hz ↦ ?_
  by_contra hgt; push Not at hgt
  have hmono := hV.weightedSum_monotone (y := y) hw hgt.le
  linarith [show ∑ i ∈ S, w i * V x (y i) < 0 from hx, show 0 < ∑ i ∈ S, w i * V z (y i) from hz]

theorem weightedSum_idFunctionalLower_nonpos {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hneg : ∃ a : ℝ, ∑ i ∈ S, w i * V a (y i) < 0)
    (hpos : ∃ b : ℝ, 0 < ∑ i ∈ S, w i * V b (y i)) :
    ∑ i ∈ S, w i * V (idFunctionalLower V w y S) (y i) ≤ 0 := by
  set t := idFunctionalLower V w y S
  have hlc := hV.weightedSum_leftContinuous w y S t
  by_contra hgt; push Not at hgt
  rw [Metric.continuousWithinAt_iff] at hlc
  obtain ⟨δ, hδ, hball⟩ := hlc ((∑ i ∈ S, w i * V t (y i)) / 2) (half_pos hgt)
  have hbdd := bddAbove_negSet hV hw hpos
  let ⟨a, ha⟩ := hneg
  obtain ⟨x, hx_mem, hx_gt⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ (sub_lt_self t hδ)
  have hx_le : x ≤ t := le_csSup hbdd hx_mem
  have hdist : dist x t < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx_le)]; linarith
  have hclose := hball hx_le hdist
  rw [Real.dist_eq, abs_lt] at hclose
  linarith [show ∑ i ∈ S, w i * V x (y i) < 0 from hx_mem]

theorem weightedSum_lt_zero_of_lt_idFunctionalLower {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hneg : ∃ a : ℝ, ∑ i ∈ S, w i * V a (y i) < 0) {x : ℝ}
    (hx : x < idFunctionalLower V w y S) :
    ∑ i ∈ S, w i * V x (y i) < 0 := by
  let ⟨a, ha⟩ := hneg
  obtain ⟨r, hr_mem, hxr⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ hx
  exact lt_of_le_of_lt (hV.weightedSum_monotone (y := y) hw hxr.le) hr_mem

theorem le_idFunctionalLower_of_weightedSum_lt_zero {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpos : ∃ b : ℝ, 0 < ∑ i ∈ S, w i * V b (y i)) {x : ℝ}
    (hx : ∑ i ∈ S, w i * V x (y i) < 0) :
    x ≤ idFunctionalLower V w y S :=
  le_csSup (bddAbove_negSet hV hw hpos) hx

theorem idFunctionalUpper_lt_iff {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hneg : ∃ a : ℝ, ∑ i ∈ S, w i * V a (y i) < 0)
    (hpos : ∃ b : ℝ, 0 < ∑ i ∈ S, w i * V b (y i)) (x : ℝ) :
    idFunctionalUpper V w y S < x ↔ 0 < ∑ i ∈ S, w i * V x (y i) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · let ⟨b, hb⟩ := hpos
    obtain ⟨r, hr_mem, hrx⟩ := exists_lt_of_csInf_lt ⟨b, hb⟩ hx
    exact lt_of_lt_of_le hr_mem (hV.weightedSum_monotone (y := y) hw hrx.le)
  · have hlc := hV.weightedSum_leftContinuous w y S x
    rw [Metric.continuousWithinAt_iff] at hlc
    obtain ⟨δ, hδ, hball⟩ := hlc ((∑ i ∈ S, w i * V x (y i)) / 2) (half_pos hx)
    have hle : x - δ / 2 ≤ x := by linarith
    have hdist : dist (x - δ / 2) x < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hclose := hball hle hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hpos' : 0 < ∑ i ∈ S, w i * V (x - δ / 2) (y i) := by linarith
    exact lt_of_le_of_lt (csInf_le (bddBelow_posSet hV hw hneg) hpos') (by linarith)

theorem weightedSum_le_zero_of_lt_idFunctionalUpper {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} {S : Finset ι} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hneg : ∃ a : ℝ, ∑ i ∈ S, w i * V a (y i) < 0)
    (hpos : ∃ b : ℝ, 0 < ∑ i ∈ S, w i * V b (y i)) {x : ℝ}
    (hx : x < idFunctionalUpper V w y S) :
    ∑ i ∈ S, w i * V x (y i) ≤ 0 := by
  by_contra hgt; push Not at hgt
  exact not_lt.mpr hx.le ((idFunctionalUpper_lt_iff hV hw hneg hpos x).mpr hgt)

end IdentificationDefs

/-! ### Elementary scores, mixture losses, and order sensitivity -/

section ElementaryAndMixture

/-- Elementary scoring function `S_{η, 1}(x₁, y) = (1{η ≤ x₁} - 1{η ≤ y}) V(η, y)`. -/
@[expose] noncomputable def elemIdScore (V : ℝ → ℝ → ℝ) (η x₁ y : ℝ) : ℝ :=
  ((if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ y then (1 : ℝ) else 0)) * V η y

theorem elemIdScore_def (V : ℝ → ℝ → ℝ) (η x₁ y : ℝ) :
    elemIdScore V η x₁ y =
      ((if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ y then (1 : ℝ) else 0)) * V η y := rfl

@[simp, grind =] theorem elemIdScore_self (V : ℝ → ℝ → ℝ) (η y : ℝ) :
    elemIdScore V η y y = 0 := by
  simp [elemIdScore]

theorem elemIdScore_sub_elemIdScore (V : ℝ → ℝ → ℝ) (η x₁ x₂ y : ℝ) :
    elemIdScore V η x₁ y - elemIdScore V η x₂ y =
      ((if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ x₂ then (1 : ℝ) else 0)) * V η y := by
  simp only [elemIdScore_def]; ring

theorem integrable_elemIdScore {V : ℝ → ℝ → ℝ} (hmono : ∀ y, Monotone (fun η ↦ V η y))
    (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁] (x₁ y : ℝ) :
    Integrable (fun η ↦ elemIdScore V η x₁ y) H₁ := by
  set a := min x₁ y
  set b := max x₁ y
  have hmeas : Measurable (fun η ↦ elemIdScore V η x₁ y) :=
    ((measurable_const.ite measurableSet_Iic measurable_const).sub
      (measurable_const.ite measurableSet_Iic measurable_const)).mul (hmono y).measurable
  have hsupp : ∀ η ∉ Icc a b, elemIdScore V η x₁ y = 0 := by
    intro η hη
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hη
    rcases hη with hlt | hgt
    · have h1 : η ≤ x₁ := le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
      have h2 : η ≤ y := le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
      simp [elemIdScore, h1, h2]
    · have h1 : ¬ η ≤ x₁ := not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hgt)
      have h2 : ¬ η ≤ y := not_le.mpr (lt_of_le_of_lt (le_max_right _ _) hgt)
      simp [elemIdScore, h1, h2]
  have hbound : ∀ η ∈ Icc a b, ‖elemIdScore V η x₁ y‖ ≤ max |V a y| |V b y| := by
    intro η hη
    rw [Real.norm_eq_abs, elemIdScore_def, abs_mul]
    have hdiff : |(if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ y then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hVab : |V η y| ≤ max |V a y| |V b y| := by
      rw [abs_le]
      have h1 : V a y ≤ V η y := hmono y hη.1
      have h2 : V η y ≤ V b y := hmono y hη.2
      constructor
      · linarith [neg_abs_le (V a y), le_max_left |V a y| |V b y|]
      · linarith [le_abs_self (V b y), le_max_right |V a y| |V b y|]
    calc |(if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ y then (1 : ℝ) else 0)| * |V η y|
        ≤ 1 * |V η y| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
      _ = |V η y| := one_mul _
      _ ≤ max |V a y| |V b y| := hVab
  have h_eq : (fun η ↦ elemIdScore V η x₁ y) =
      (Icc a b).indicator (fun η ↦ elemIdScore V η x₁ y) := by
    ext η; by_cases hη : η ∈ Icc a b <;> simp [hη, hsupp]
  rw [h_eq]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  exact Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hmeas.aestronglyMeasurable
    (ae_of_all _ fun η ↦ by
      by_cases hη : η ∈ Icc a b
      · exact hbound η hη
      · simp [hsupp η hη])

/-- Mixture loss function `L(x₁, y) = ∫ S_{η, 1}(x₁, y) dH₁(η)`. -/
@[expose] noncomputable def mixtureIdLoss (V : ℝ → ℝ → ℝ) (H₁ : Measure ℝ) (x₁ y : ℝ) : ℝ :=
  ∫ η, elemIdScore V η x₁ y ∂H₁

theorem mixtureIdLoss_def (V : ℝ → ℝ → ℝ) (H₁ : Measure ℝ) (x₁ y : ℝ) :
    mixtureIdLoss V H₁ x₁ y = ∫ η, elemIdScore V η x₁ y ∂H₁ := rfl

@[simp, grind =] theorem mixtureIdLoss_apply (V : ℝ → ℝ → ℝ) (H₁ : Measure ℝ) (x₁ y : ℝ) :
    mixtureIdLoss V H₁ x₁ y = ∫ η, elemIdScore V η x₁ y ∂H₁ := rfl

theorem mixtureIdLoss_sub_mixtureIdLoss {V : ℝ → ℝ → ℝ}
    (hmono : ∀ y, Monotone (fun η ↦ V η y)) (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁]
    (x₁ x₂ y : ℝ) :
    mixtureIdLoss V H₁ x₁ y - mixtureIdLoss V H₁ x₂ y =
      ∫ η, ((if η ≤ x₁ then (1 : ℝ) else 0) - (if η ≤ x₂ then (1 : ℝ) else 0)) * V η y ∂H₁ := by
  simp only [mixtureIdLoss_apply]
  rw [← integral_sub (integrable_elemIdScore hmono H₁ x₁ y) (integrable_elemIdScore hmono H₁ x₂ y)]
  exact integral_congr_ae (ae_of_all _ fun η ↦ elemIdScore_sub_elemIdScore V η x₁ x₂ y)

/-- Order-sensitivity predicate on a weighted sample `(w, y, S)` for `(V, L)`. -/
@[expose] def isOrderSensitiveId {ι : Type*} (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (w y : ι → ℝ)
    (S : Finset ι) : Prop :=
  ∀ t₁ t₂ : ℝ,
    (t₂ < t₁ ∧ t₁ ≤ idFunctionalLower V w y S) ∨ (idFunctionalUpper V w y S ≤ t₁ ∧ t₁ < t₂) →
      ∑ i ∈ S, w i * L t₁ (y i) < ∑ i ∈ S, w i * L t₂ (y i)

theorem isOrderSensitiveId_def {ι : Type*} (V : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (w y : ι → ℝ)
    (S : Finset ι) :
    isOrderSensitiveId V L w y S ↔
      ∀ t₁ t₂ : ℝ,
        (t₂ < t₁ ∧ t₁ ≤ idFunctionalLower V w y S) ∨ (idFunctionalUpper V w y S ≤ t₁ ∧ t₁ < t₂) →
          ∑ i ∈ S, w i * L t₁ (y i) < ∑ i ∈ S, w i * L t₂ (y i) := Iff.rfl

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (H₁ : Measure ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) H₁) :
    Integrable (fun η ↦ ∑ i ∈ s, f i η) H₁ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) H₁ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) H₁ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun η ↦ ∑ i ∈ insert a s, f i η) = fun η ↦ f a η + ∑ i ∈ s, f i η := by
      ext η; exact Finset.sum_insert ha
    rw [hfun]
    exact hf_a.add (ih hf_s)

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (H₁ : Measure ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) H₁) :
    ∫ η, ∑ i ∈ s, f i η ∂H₁ = ∑ i ∈ s, ∫ η, f i η ∂H₁ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) H₁ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) H₁ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hf_a (integrable_finset_sum' s f H₁ hf_s), ih hf_s]

private lemma sum_mul_mixtureIdLoss_sub {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hmono : ∀ y, Monotone (fun η ↦ V η y)) (H₁ : Measure ℝ) [IsLocallyFiniteMeasure H₁]
    (s : Finset ι) (w y g₁ g₂ : ι → ℝ) :
    (∑ i ∈ s, (w i * mixtureIdLoss V H₁ (g₁ i) (y i) - w i * mixtureIdLoss V H₁ (g₂ i) (y i))) =
      ∫ η, ∑ i ∈ s, w i * (((if η ≤ g₁ i then (1 : ℝ) else 0) -
        (if η ≤ g₂ i then (1 : ℝ) else 0)) * V η (y i)) ∂H₁ := by
  have hterm : ∀ i ∈ s,
      w i * mixtureIdLoss V H₁ (g₁ i) (y i) - w i * mixtureIdLoss V H₁ (g₂ i) (y i) =
        ∫ η, w i * (((if η ≤ g₁ i then (1 : ℝ) else 0) - (if η ≤ g₂ i then (1 : ℝ) else 0)) *
          V η (y i)) ∂H₁ := by
    intro i _
    rw [← mul_sub, mixtureIdLoss_sub_mixtureIdLoss hmono H₁ (g₁ i) (g₂ i) (y i),
      integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← integral_finset_sum']
  intro i _
  have hint := (integrable_elemIdScore hmono H₁ (g₁ i) (y i)).sub
    (integrable_elemIdScore hmono H₁ (g₂ i) (y i))
  refine (hint.const_mul (w i)).congr (ae_of_all _ fun η ↦ ?_)
  change w i * (elemIdScore V η (g₁ i) (y i) - elemIdScore V η (g₂ i) (y i)) = _
  rw [elemIdScore_sub_elemIdScore]

private lemma integral_lt_zero_of_nonpos_of_Ioo {H₁ : Measure ℝ} {f : ℝ → ℝ}
    (hf_int : Integrable f H₁) (hf_nonpos : ∀ η, f η ≤ 0) {a b : ℝ}
    (hH₁_pos : 0 < H₁ (Ioo a b)) (hneg_on : ∀ η ∈ Ioo a b, f η < 0) :
    ∫ η, f η ∂H₁ < 0 := by
  have hnot_ae : ¬ (-f) =ᵐ[H₁] 0 := by
    intro hae
    have hzero : H₁ {η | f η ≠ 0} = 0 := by
      have heq : {η | f η ≠ 0} = {η | (-f) η ≠ 0} := by ext η; simp
      rw [heq]; exact hae
    have hsub : Ioo a b ⊆ {η | f η ≠ 0} := fun η hη ↦ (hneg_on η hη).ne
    exact hH₁_pos.ne' (le_antisymm (le_trans (measure_mono hsub) hzero.le) zero_le)
  have hpos_int : 0 < ∫ η, (-f) η ∂H₁ := by
    have hge0 : 0 ≤ ∫ η, (-f) η ∂H₁ :=
      integral_nonneg_of_ae (ae_of_all _ fun η ↦ neg_nonneg.mpr (hf_nonpos η))
    refine lt_of_le_of_ne hge0 fun heq ↦ hnot_ae ?_
    exact (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun η ↦ neg_nonneg.mpr (hf_nonpos η)) hf_int.neg).mp heq.symm
  dsimp only [Pi.neg_apply] at hpos_int
  rw [integral_neg] at hpos_int
  linarith

/-- Every locally finite mixture loss `mixtureIdLoss V H₁` whose mixing measure `H₁` assigns
strictly positive mass to all nonempty open intervals is order-sensitive (Steinwart et al. 2014). -/
theorem isOrderSensitiveId_mixtureIdLoss {ι : Type*} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {w y : ι → ℝ} {S : Finset ι}
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hneg : ∃ a : ℝ, ∑ i ∈ S, w i * V a (y i) < 0)
    (hpos : ∃ b : ℝ, 0 < ∑ i ∈ S, w i * V b (y i)) :
    isOrderSensitiveId V (mixtureIdLoss V H₁) w y S := by
  intro t₁ t₂ hcase
  rw [← sub_lt_zero, ← Finset.sum_sub_distrib]
  set f : ℝ → ℝ := fun η ↦
    ((if η ≤ t₁ then (1 : ℝ) else 0) - (if η ≤ t₂ then (1 : ℝ) else 0)) *
      (∑ i ∈ S, w i * V η (y i))
  have hf_int : Integrable f H₁ := by
    have hint := integrable_finset_sum' S
      (fun i η ↦ w i * (elemIdScore V η t₁ (y i) - elemIdScore V η t₂ (y i))) H₁ fun i _ ↦
      ((integrable_elemIdScore hV.monotone H₁ t₁ (y i)).sub
        (integrable_elemIdScore hV.monotone H₁ t₂ (y i))).const_mul (w i)
    refine hint.congr (ae_of_all _ fun η ↦ ?_)
    simp only [f, Finset.mul_sum, elemIdScore_sub_elemIdScore]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum :
      (∑ i ∈ S, (w i * mixtureIdLoss V H₁ t₁ (y i) - w i * mixtureIdLoss V H₁ t₂ (y i))) =
        ∫ η, f η ∂H₁ := by
    rw [sum_mul_mixtureIdLoss_sub hV.monotone H₁ S w y (fun _ ↦ t₁) (fun _ ↦ t₂)]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    simp only [f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  rcases hcase with ⟨ht21, ht1_le⟩ | ⟨ht1_ge, ht12⟩
  · refine integral_lt_zero_of_nonpos_of_Ioo hf_int (fun η ↦ ?_) (hH₁ t₂ t₁ ht21) (fun η hη ↦ ?_)
    · by_cases h1 : η ≤ t₁
      · by_cases h2 : η ≤ t₂
        · simp [f, h1, h2]
        · have hVle : ∑ i ∈ S, w i * V η (y i) ≤ 0 := by
            rcases lt_or_eq_of_le (h1.trans ht1_le) with hlt_id | heq_id
            · exact (weightedSum_lt_zero_of_lt_idFunctionalLower hV hw hneg hlt_id).le
            · rw [heq_id]; exact weightedSum_idFunctionalLower_nonpos hV hw hneg hpos
          simp [f, h1, h2, hVle]
      · have h2 : ¬ η ≤ t₂ := fun h2 ↦ h1 (h2.trans ht21.le)
        simp [f, h1, h2]
    · have h1 : η ≤ t₁ := hη.2.le
      have h2 : ¬ η ≤ t₂ := not_le.mpr hη.1
      have hVlt : ∑ i ∈ S, w i * V η (y i) < 0 :=
        weightedSum_lt_zero_of_lt_idFunctionalLower hV hw hneg (lt_of_lt_of_le hη.2 ht1_le)
      simpa [f, h1, h2] using hVlt
  · refine integral_lt_zero_of_nonpos_of_Ioo hf_int (fun η ↦ ?_) (hH₁ t₁ t₂ ht12) (fun η hη ↦ ?_)
    · by_cases h2 : η ≤ t₂
      · by_cases h1 : η ≤ t₁
        · simp [f, h1, h2]
        · have hVgt : 0 < ∑ i ∈ S, w i * V η (y i) :=
            (idFunctionalUpper_lt_iff hV hw hneg hpos η).mp
              (lt_of_le_of_lt ht1_ge (not_le.mp h1))
          have : f η = -(∑ i ∈ S, w i * V η (y i)) := by simp [f, h1, h2]
          linarith
      · have h1 : ¬ η ≤ t₁ := fun h1 ↦ h2 (h1.trans ht12.le)
        simp [f, h1, h2]
    · have h1 : ¬ η ≤ t₁ := not_le.mpr hη.1
      have h2 : η ≤ t₂ := hη.2.le
      have hVgt : 0 < ∑ i ∈ S, w i * V η (y i) :=
        (idFunctionalUpper_lt_iff hV hw hneg hpos η).mp (lt_of_le_of_lt ht1_ge hη.1)
      have : f η = -(∑ i ∈ S, w i * V η (y i)) := by simp [f, h1, h2]
      linarith

end ElementaryAndMixture

/-! ### Min-max duality and optimality of isotonic estimators -/

section IsotoneIdEstimators

private lemma sum_union_add_sum_inter {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (A B : Finset ι) :
    (∑ i ∈ A ∪ B, f i) + (∑ i ∈ A ∩ B, f i) = (∑ i ∈ A, f i) + (∑ i ∈ B, f i) := by
  exact Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)

private lemma exists_largest_upperSet_minimizer {ι X : Type*} [LE X] [Fintype ι]
    (x : ι → X) (f : ι → ℝ) :
    ∃ Umax ∈ inducedUpperSets x,
      (∀ U ∈ inducedUpperSets x, ∑ i ∈ Umax, f i ≤ ∑ i ∈ U, f i) ∧
      (∀ U ∈ inducedUpperSets x, (∀ U' ∈ inducedUpperSets x, ∑ i ∈ U, f i ≤ ∑ i ∈ U', f i) →
        U ⊆ Umax) := by
  classical
  set M := {U ∈ inducedUpperSets x | ∀ U' ∈ inducedUpperSets x, ∑ i ∈ U, f i ≤ ∑ i ∈ U', f i}
  have hM_ne : M.Nonempty := by
    obtain ⟨U₀, hU₀, hmin⟩ :=
      Finset.exists_min_image (inducedUpperSets x) (fun U ↦ ∑ i ∈ U, f i)
        ⟨∅, empty_mem_inducedUpperSets x⟩
    exact ⟨U₀, Finset.mem_filter.mpr ⟨hU₀, hmin⟩⟩
  set Umax := M.biUnion id
  have hUmax_up : Umax ∈ inducedUpperSets x := by
    rw [mem_inducedUpperSets_iff, isInducedUpperSet_iff]
    intro i j hi hij
    rw [Finset.mem_biUnion] at hi ⊢
    obtain ⟨U, hUM, hiU⟩ := hi
    have hU := (Finset.mem_filter.mp hUM).1
    exact ⟨U, hUM, (mem_inducedUpperSets_iff.mp hU) hiU hij⟩
  have hUmax_min : ∀ U' ∈ inducedUpperSets x, ∑ i ∈ Umax, f i ≤ ∑ i ∈ U', f i := by
    have hstep : ∀ s : Finset (Finset ι), s ⊆ M → s.Nonempty →
        ∀ U' ∈ inducedUpperSets x, ∑ i ∈ s.biUnion id, f i ≤ ∑ i ∈ U', f i := by
      intro s hs hne
      induction hne using Finset.Nonempty.cons_induction with
      | singleton U =>
        intro U' hU'
        simpa using (Finset.mem_filter.mp (hs (Finset.mem_singleton_self U))).2 U' hU'
      | cons U t hUt ht ih =>
        intro U' hU'
        have hU_mem := hs (Finset.mem_cons_self U t)
        have ht_sub : t ⊆ M := fun V hV ↦ hs (Finset.mem_cons_of_mem hV)
        have hU_up : U ∈ inducedUpperSets x := (Finset.mem_filter.mp hU_mem).1
        have hT_up : t.biUnion id ∈ inducedUpperSets x := by
          rw [mem_inducedUpperSets_iff, isInducedUpperSet_iff]
          intro i j hi hij
          rw [Finset.mem_biUnion] at hi ⊢
          obtain ⟨V, hVt, hiV⟩ := hi
          have hV := (Finset.mem_filter.mp (ht_sub hVt)).1
          exact ⟨V, hVt, (mem_inducedUpperSets_iff.mp hV) hiV hij⟩
        have hU_min := (Finset.mem_filter.mp hU_mem).2 U' hU'
        have hT_min := ih ht_sub (U ∩ t.biUnion id) (inter_mem_inducedUpperSets hU_up hT_up)
        have hmod := sum_union_add_sum_inter f U (t.biUnion id)
        have hcons : (Finset.cons U t hUt).biUnion id = U ∪ t.biUnion id := by
          rw [Finset.cons_eq_insert, Finset.biUnion_insert, id_eq]
        rw [hcons]; linarith
    exact hstep M (Finset.Subset.refl _) hM_ne
  refine ⟨Umax, hUmax_up, hUmax_min, fun U hU hmin ↦ ?_⟩
  exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨hU, hmin⟩)

/-- Lower isotonic estimator `ĝ₁⁻(j) = max_{U ∈ U_x(j)} min_{L ∈ L_x(j)} T⁻(P_{U ∩ L}^w)`. -/
@[expose] noncomputable def isotoneIdLower {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (x : ι → X) (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (j : ι) : ℝ :=
  (upperSetsContaining x j).sup' (upperSetsContaining_nonempty x j) fun U ↦
    (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
      idFunctionalLower V w y (U ∩ L)

theorem isotoneIdLower_def {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (x : ι → X) (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (j : ι) :
    isotoneIdLower x V w y j =
      (upperSetsContaining x j).sup' (upperSetsContaining_nonempty x j) fun U ↦
        (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
          idFunctionalLower V w y (U ∩ L) := rfl

/-- Upper isotonic estimator `ĝ₁⁺(j) = max_{U ∈ U_x(j)} min_{L ∈ L_x(j)} T⁺(P_{U ∩ L}^w)`. -/
@[expose] noncomputable def isotoneIdUpper {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (x : ι → X) (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (j : ι) : ℝ :=
  (upperSetsContaining x j).sup' (upperSetsContaining_nonempty x j) fun U ↦
    (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
      idFunctionalUpper V w y (U ∩ L)

theorem isotoneIdUpper_def {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    (x : ι → X) (V : ℝ → ℝ → ℝ) (w y : ι → ℝ) (j : ι) :
    isotoneIdUpper x V w y j =
      (upperSetsContaining x j).sup' (upperSetsContaining_nonempty x j) fun U ↦
        (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
          idFunctionalUpper V w y (U ∩ L) := rfl

theorem isotoneIdLower_le_isotoneIdUpper {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (j : ι) :
    isotoneIdLower x V w y j ≤ isotoneIdUpper x V w y j := by
  refine sup'_le _ _ fun U hU ↦ le_sup'_of_le _ hU ?_
  refine le_inf' _ _ fun L hL ↦ inf'_le_of_le _ hL ?_
  have hne : (U ∩ L).Nonempty :=
    inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU hL
  obtain ⟨hneg, hpos⟩ := hbracket (U ∩ L) hne
  exact idFunctionalLower_le_idFunctionalUpper hV (fun i _ ↦ hw i) hneg hpos

private lemma lt_isotoneIdLower_iff_exists_strict {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V) {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (η : ℝ) (j : ι) :
    η < isotoneIdLower x V w y j ↔
      ∃ r > η, ∃ U ∈ upperSetsContaining x j, ∀ L ∈ lowerSetsContaining x j,
        ∑ i ∈ U ∩ L, w i * V r (y i) < 0 := by
  refine ⟨fun hη ↦ ?_, fun ⟨r, hηr, U, hU, hneg⟩ ↦ ?_⟩
  · rw [isotoneIdLower_def, Finset.lt_sup'_iff] at hη
    obtain ⟨U, hU, hlt⟩ := hη
    set m := (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
      idFunctionalLower V w y (U ∩ L)
    let r := (η + m) / 2
    have hr_def : r = (η + m) / 2 := rfl
    refine ⟨r, by linarith, U, hU, fun L hL ↦ ?_⟩
    have hr_lt : r < idFunctionalLower V w y (U ∩ L) :=
      lt_of_lt_of_le (by linarith : r < m) (Finset.inf'_le _ hL)
    have hne : (U ∩ L).Nonempty :=
      inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU hL
    obtain ⟨hneg, _⟩ := hbracket (U ∩ L) hne
    exact weightedSum_lt_zero_of_lt_idFunctionalLower hV (fun i _ ↦ hw i) hneg hr_lt
  · refine lt_of_lt_of_le hηr ?_
    rw [isotoneIdLower_def]
    refine le_trans (Finset.le_inf' (lowerSetsContaining_nonempty x j) _ fun L hL ↦ ?_)
      (Finset.le_sup'
        (fun U ↦ (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
          idFunctionalLower V w y (U ∩ L)) hU)
    have hne : (U ∩ L).Nonempty :=
      inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU hL
    obtain ⟨_, hpos⟩ := hbracket (U ∩ L) hne
    exact le_idFunctionalLower_of_weightedSum_lt_zero hV (fun i _ ↦ hw i) hpos (hneg L hL)

private lemma gtFinset_isotoneIdLower_mem_inducedUpperSets {ι X : Type*} [LE X] [Fintype ι]
    [DecidableEq ι] {x : ι → X} {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (η : ℝ) :
    gtFinset (isotoneIdLower x V w y) η ∈ inducedUpperSets x := by
  rw [mem_inducedUpperSets_iff, isInducedUpperSet_iff]
  intro i j hi hij
  rw [mem_gtFinset_iff, lt_isotoneIdLower_iff_exists_strict hV hw hbracket] at hi ⊢
  obtain ⟨r, hηr, U, hU, hneg⟩ := hi
  have hUj : U ∈ upperSetsContaining x j := by
    rw [mem_upperSetsContaining_iff] at hU ⊢
    exact ⟨hU.1, (mem_inducedUpperSets_iff.mp hU.1) hU.2 hij⟩
  exact ⟨r, hηr, U, hUj, fun L hL ↦ hneg L (by
    rw [mem_lowerSetsContaining_iff] at hL ⊢
    exact ⟨hL.1, (mem_inducedLowerSets_iff.mp hL.1) hL.2 hij⟩)⟩

theorem isotoneIdLower_mem_isotoneCone {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i))) :
    isotoneIdLower x V w y ∈ isotoneCone x := by
  intro i j hij
  refine le_of_forall_lt fun η hη ↦ ?_
  have hi : i ∈ gtFinset (isotoneIdLower x V w y) η := mem_gtFinset_iff.mpr hη
  have hup := gtFinset_isotoneIdLower_mem_inducedUpperSets (x := x) hV hw hbracket η
  exact mem_gtFinset_iff.mp ((mem_inducedUpperSets_iff.mp hup) hi hij)

private lemma gtFinset_isotoneIdLower_nonpos_lower {ι X : Type*} [LE X] [Fintype ι]
    [DecidableEq ι] {x : ι → X} {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (r : ℝ) (L : Finset ι) (hL : IsInducedLowerSet x L) :
    ∑ i ∈ gtFinset (isotoneIdLower x V w y) r ∩ L, w i * V r (y i) ≤ 0 := by
  set W := gtFinset (isotoneIdLower x V w y) r
  have hW_sub : ∀ j ∈ W, ∃ Uj ∈ upperSetsContaining x j, Uj ⊆ W ∧
      ∀ L' ∈ lowerSetsContaining x j, ∑ i ∈ Uj ∩ L', w i * V r (y i) < 0 := by
    intro j hj
    rw [mem_gtFinset_iff, lt_isotoneIdLower_iff_exists_strict hV hw hbracket] at hj
    obtain ⟨r', hrr', U₀, hU₀, hneg₀⟩ := hj
    have hmin_ex : ∀ (n : ℕ) (U : Finset ι), U.card = n → U ∈ upperSetsContaining x j →
        (∀ L' ∈ lowerSetsContaining x j, ∑ i ∈ U ∩ L', w i * V r' (y i) < 0) →
        ∃ Uj ∈ upperSetsContaining x j,
          (∀ L' ∈ lowerSetsContaining x j, ∑ i ∈ Uj ∩ L', w i * V r' (y i) < 0) ∧
          (∀ U' ∈ upperSetsContaining x j, U' ⊂ Uj →
            ∃ L' ∈ lowerSetsContaining x j, 0 ≤ ∑ i ∈ U' ∩ L', w i * V r' (y i)) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro U hcard hU hneg
        by_cases hmin : ∀ U' ∈ upperSetsContaining x j, U' ⊂ U →
            ∃ L' ∈ lowerSetsContaining x j, 0 ≤ ∑ i ∈ U' ∩ L', w i * V r' (y i)
        · exact ⟨U, hU, hneg, hmin⟩
        · push Not at hmin
          obtain ⟨U', hU', hU'sub, hneg'⟩ := hmin
          exact ih U'.card (hcard ▸ Finset.card_lt_card hU'sub) U' rfl hU' hneg'
    obtain ⟨Uj, hUj, hneg, hUj_min⟩ := hmin_ex U₀.card U₀ rfl hU₀ hneg₀
    refine ⟨Uj, hUj, fun k hk ↦ ?_, fun L' hL' ↦ ?_⟩
    · rw [mem_gtFinset_iff, lt_isotoneIdLower_iff_exists_strict hV hw hbracket]
      have hUk : Uj ∈ upperSetsContaining x k :=
        mem_upperSetsContaining_iff.mpr ⟨(mem_upperSetsContaining_iff.mp hUj).1, hk⟩
      refine ⟨r', hrr', Uj, hUk, fun L' hL' ↦ ?_⟩
      by_cases hjL : j ∈ L'
      · exact hneg L'
          (mem_lowerSetsContaining_iff.mpr ⟨(mem_lowerSetsContaining_iff.mp hL').1, hjL⟩)
      · have hL_low := (mem_lowerSetsContaining_iff.mp hL').1
        have hLc_up : L'ᶜ ∈ inducedUpperSets x :=
          mem_inducedLowerSets_iff_compl_mem_inducedUpperSets.mp hL_low
        have hU'_cont : Uj ∩ L'ᶜ ∈ upperSetsContaining x j :=
          mem_upperSetsContaining_iff.mpr ⟨inter_mem_inducedUpperSets
            (mem_upperSetsContaining_iff.mp hUj).1 hLc_up,
            Finset.mem_inter.mpr ⟨(mem_upperSetsContaining_iff.mp hUj).2, Finset.mem_compl.mpr hjL⟩⟩
        have hU'_ssub : Uj ∩ L'ᶜ ⊂ Uj := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ ?_⟩
          have hk' : k ∈ Uj ∩ L'ᶜ := by rw [heq]; exact hk
          exact (Finset.mem_compl.mp (Finset.mem_inter.mp hk').2)
            (mem_lowerSetsContaining_iff.mp hL').2
        obtain ⟨L'', hL'', hnonneg⟩ := hUj_min (Uj ∩ L'ᶜ) hU'_cont hU'_ssub
        have hL''_mem := mem_lowerSetsContaining_iff.mp hL''
        have hun_cont : L' ∪ L'' ∈ lowerSetsContaining x j :=
          mem_lowerSetsContaining_iff.mpr ⟨union_mem_inducedLowerSets hL_low hL''_mem.1,
            Finset.mem_union_right _ hL''_mem.2⟩
        have htot_neg := hneg (L' ∪ L'') hun_cont
        have hsplit : Uj ∩ (L' ∪ L'') = (Uj ∩ L') ∪ ((Uj ∩ L'ᶜ) ∩ L'') := by
          ext i
          constructor <;> intro hi <;>
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl] at hi ⊢ <;> tauto
        have hdisj : Disjoint (Uj ∩ L') ((Uj ∩ L'ᶜ) ∩ L'') := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Finset.mem_inter, Finset.mem_compl] at hi1 hi2
          exact hi2.1.2 hi1.2
        rw [hsplit, Finset.sum_union hdisj] at htot_neg
        linarith
    · have hmono := hV.weightedSum_monotone (y := y) (S := Uj ∩ L') (fun i _ ↦ hw i) hrr'.le
      exact lt_of_le_of_lt hmono (hneg L' hL')
  have hW_neg : ∀ (n : ℕ) (L₀ : Finset ι), (W ∩ L₀).card = n →
      IsInducedLowerSet x L₀ → (W ∩ L₀).Nonempty →
      ∑ i ∈ W ∩ L₀, w i * V r (y i) < 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro L₀ hcard hL₀ hne
      obtain ⟨a, ha⟩ := hne
      have haW : a ∈ W := (Finset.mem_inter.mp ha).1
      have haL : a ∈ L₀ := (Finset.mem_inter.mp ha).2
      obtain ⟨Ua, hUa_cont, hUa_subW, hUa_neg⟩ := hW_sub a haW
      have h1 : ∑ i ∈ Ua ∩ L₀, w i * V r (y i) < 0 :=
        hUa_neg L₀ (mem_lowerSetsContaining_iff.mpr ⟨mem_inducedLowerSets_iff.mpr hL₀, haL⟩)
      set L' := L₀ ∩ Uaᶜ
      have hL'_low : IsInducedLowerSet x L' := by
        rw [← mem_inducedLowerSets_iff] at hL₀ ⊢
        refine inter_mem_inducedLowerSets hL₀ ?_
        rw [mem_inducedLowerSets_iff_compl_mem_inducedUpperSets, compl_compl]
        exact (mem_upperSetsContaining_iff.mp hUa_cont).1
      have hsplit : W ∩ L₀ = (Ua ∩ L₀) ∪ (W ∩ L') := by
        ext k; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl, L']
        exact ⟨fun ⟨hkW, hkL⟩ ↦ by by_cases hkUa : k ∈ Ua <;> tauto,
          fun h ↦ by
            rcases h with ⟨hkUa, hkL⟩ | ⟨hkW, hkL, _⟩
            · exact ⟨hUa_subW hkUa, hkL⟩
            · exact ⟨hkW, hkL⟩⟩
      have hdisj : Disjoint (Ua ∩ L₀) (W ∩ L') := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_inter, Finset.mem_compl, L'] at hk1 hk2
        exact hk2.2.2 hk1.1
      rw [hsplit, Finset.sum_union hdisj]
      have h2 : ∑ i ∈ W ∩ L', w i * V r (y i) ≤ 0 := by
        by_cases hne' : (W ∩ L').Nonempty
        · have hlt_card : (W ∩ L').card < n := by
            rw [← hcard, hsplit, Finset.card_union_of_disjoint hdisj]
            have hpos_card : 0 < (Ua ∩ L₀).card := Finset.card_pos.mpr
              ⟨a, Finset.mem_inter.mpr ⟨(mem_upperSetsContaining_iff.mp hUa_cont).2, haL⟩⟩
            omega
          exact (ih (W ∩ L').card hlt_card L' rfl hL'_low hne').le
        · rw [Finset.not_nonempty_iff_eq_empty] at hne'; simp [hne']
      linarith
  by_cases hne : (W ∩ L).Nonempty
  · exact (hW_neg (W ∩ L).card L rfl hL hne).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

private lemma geFinset_mem_inducedUpperSets {ι X : Type*} [LE X] [Fintype ι]
    {x : ι → X} {g : ι → ℝ} (hg : g ∈ isotoneCone x) (η : ℝ) :
    geFinset g η ∈ inducedUpperSets x := by
  rw [mem_inducedUpperSets_iff, isInducedUpperSet_iff]
  intro i j hi hij
  rw [mem_geFinset_iff] at hi ⊢
  exact hi.trans (hg hij)

private lemma geFinset_isotoneIdLower_isMin {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ} (hV : IsIdentificationFun V)
    {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (η : ℝ) (U : Finset ι) (hU : U ∈ inducedUpperSets x) :
    ∑ i ∈ geFinset (isotoneIdLower x V w y) η, w i * V η (y i) ≤
      ∑ i ∈ U, w i * V η (y i) := by
  set G := geFinset (isotoneIdLower x V w y) η
  have hG_up : G ∈ inducedUpperSets x :=
    geFinset_mem_inducedUpperSets (isotoneIdLower_mem_isotoneCone hV hw hbracket) η
  have hseq : ∃ N : ℕ, ∀ k ≥ N,
      gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) = G := by
    have hfin : ∀ j : ι, ∃ Nj : ℕ, ∀ k ≥ Nj,
        (j ∈ gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) ↔ j ∈ G) := by
      intro j
      refine ⟨?_, ?_⟩
      · by_cases hj : η ≤ isotoneIdLower x V w y j
        · exact 0
        · exact Nat.find (exists_nat_gt (1 / (η - isotoneIdLower x V w y j)))
      · intro k hk
        change j ∈ gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) ↔
          j ∈ geFinset (isotoneIdLower x V w y) η
        rw [mem_gtFinset_iff, mem_geFinset_iff]
        by_cases hj : η ≤ isotoneIdLower x V w y j
        · simp only [hj, ↓reduceDIte] at hk
          refine ⟨fun _ ↦ hj, fun _ ↦ ?_⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        · simp only [hj, ↓reduceDIte] at hk
          have hN := Nat.find_spec (exists_nat_gt (1 / (η - isotoneIdLower x V w y j)))
          have hj_lt : isotoneIdLower x V w y j < η := not_le.mp hj
          refine ⟨fun hlt ↦ absurd ?_ hj, fun hge ↦ absurd hge hj⟩
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hdiff_pos : 0 < η - isotoneIdLower x V w y j := sub_pos.mpr hj_lt
          have h1 : 1 / (η - isotoneIdLower x V w y j) < (k : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_add_right_of_le hk)
          rw [div_lt_iff₀ hdiff_pos] at h1
          have h2 : 1 / ((k : ℝ) + 1) < η - isotoneIdLower x V w y j := by
            rw [div_lt_iff₀ hk_pos]; linarith
          linarith
    choose Nj hNj using hfin
    refine ⟨Finset.univ.sup Nj, fun k hk ↦ ?_⟩
    ext j
    exact hNj j k (le_trans (Finset.le_sup (Finset.mem_univ j)) hk)
  obtain ⟨N, hN⟩ := hseq
  have hlim_arg : Filter.Tendsto (fun k : ℕ ↦ η - 1 / ((k : ℝ) + 1))
      Filter.atTop (nhdsWithin η (Iic η)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k ↦ ?_⟩
    · have hsub := Filter.Tendsto.sub (tendsto_const_nhds (x := η))
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero] using hsub
    · rw [Set.mem_Iic]
      have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hG_nonpos_lower : ∀ L : Finset ι, IsInducedLowerSet x L →
      ∑ i ∈ G ∩ L, w i * V η (y i) ≤ 0 := by
    intro L hL
    have htend_GL : Filter.Tendsto
        (fun k : ℕ ↦ ∑ i ∈ gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) ∩ L,
          w i * V (η - 1 / ((k : ℝ) + 1)) (y i))
        Filter.atTop (nhds (∑ i ∈ G ∩ L, w i * V η (y i))) := by
      have h_eventually :
          (fun k : ℕ ↦ ∑ i ∈ gtFinset (isotoneIdLower x V w y) (η - 1 / ((k : ℝ) + 1)) ∩ L,
            w i * V (η - 1 / ((k : ℝ) + 1)) (y i)) =ᶠ[Filter.atTop]
          (fun k : ℕ ↦ ∑ i ∈ G ∩ L, w i * V (η - 1 / ((k : ℝ) + 1)) (y i)) := by
        simp only [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [hN k hk]
      rw [Filter.tendsto_congr' h_eventually]
      exact (hV.weightedSum_leftContinuous w y (G ∩ L) η).tendsto.comp hlim_arg
    exact le_of_tendsto' htend_GL fun k ↦
      gtFinset_isotoneIdLower_nonpos_lower hV hw hbracket (η - 1 / ((k : ℝ) + 1)) L hL
  have hG_le_inter : ∑ i ∈ G, w i * V η (y i) ≤ ∑ i ∈ U ∩ G, w i * V η (y i) := by
    have hpart :
        (∑ i ∈ G ∩ U, w i * V η (y i)) + (∑ i ∈ G ∩ Uᶜ, w i * V η (y i)) =
          ∑ i ∈ G, w i * V η (y i) := by
      rw [← Finset.sum_union_inter]
      have hun : (G ∩ U) ∪ (G ∩ Uᶜ) = G := by
        ext k; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hin : (G ∩ U) ∩ (G ∩ Uᶜ) = ∅ := by
        ext k; simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty]; tauto
      rw [hun, hin, Finset.sum_empty, add_zero]
    have hUc_low : IsInducedLowerSet x Uᶜ := by
      rw [← mem_inducedLowerSets_iff, mem_inducedLowerSets_iff_compl_mem_inducedUpperSets,
        compl_compl]
      exact hU
    have h2 := hG_nonpos_lower Uᶜ hUc_low
    rw [Finset.inter_comm U G]
    linarith
  have hG_le_union : ∑ i ∈ G, w i * V η (y i) ≤ ∑ i ∈ U ∪ G, w i * V η (y i) := by
    have hstep : ∀ (n : ℕ) (U₁ : Finset ι), (U₁ \ G).card = n →
        U₁ ∈ inducedUpperSets x → G ⊆ U₁ →
        ∑ i ∈ G, w i * V η (y i) ≤ ∑ i ∈ U₁, w i * V η (y i) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro U₁ hcard hU₁ hGU₁
        by_cases hdiff_ne : (U₁ \ G).Nonempty
        · obtain ⟨a, ha⟩ := hdiff_ne
          have haU₁ : a ∈ U₁ := (Finset.mem_sdiff.mp ha).1
          have haG : a ∉ G := (Finset.mem_sdiff.mp ha).2
          have ha_lt : isotoneIdLower x V w y a < η := by
            rw [mem_geFinset_iff] at haG; exact not_le.mp haG
          have hU₁_cont : U₁ ∈ upperSetsContaining x a :=
            mem_upperSetsContaining_iff.mpr ⟨hU₁, haU₁⟩
          have hinf_lt :
              ((lowerSetsContaining x a).inf' (lowerSetsContaining_nonempty x a) fun L ↦
                idFunctionalLower V w y (U₁ ∩ L)) < η := by
            refine lt_of_le_of_lt ?_ ha_lt
            rw [isotoneIdLower_def]
            exact Finset.le_sup'
              (fun U ↦ (lowerSetsContaining x a).inf' (lowerSetsContaining_nonempty x a) fun L ↦
                idFunctionalLower V w y (U ∩ L)) hU₁_cont
          rw [Finset.inf'_lt_iff] at hinf_lt
          obtain ⟨La, hLa_cont, hLa_id_lt⟩ := hinf_lt
          have hLa_mem := mem_lowerSetsContaining_iff.mp hLa_cont
          have hLa_low : IsInducedLowerSet x La := mem_inducedLowerSets_iff.mp hLa_mem.1
          have hLac_up : Laᶜ ∈ inducedUpperSets x :=
            mem_inducedLowerSets_iff_compl_mem_inducedUpperSets.mp hLa_mem.1
          have hne : (U₁ ∩ La).Nonempty :=
            inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU₁_cont hLa_cont
          obtain ⟨_, hpos⟩ := hbracket (U₁ ∩ La) hne
          have hLa_nonneg : 0 ≤ ∑ i ∈ U₁ ∩ La, w i * V η (y i) := by
            by_contra hneg_sum; push Not at hneg_sum
            exact not_le.mpr hLa_id_lt
              (le_idFunctionalLower_of_weightedSum_lt_zero hV (fun i _ ↦ hw i) hpos hneg_sum)
          set U₂ := U₁ ∩ (G ∪ Laᶜ)
          have hU₂_up : U₂ ∈ inducedUpperSets x :=
            inter_mem_inducedUpperSets hU₁ (union_mem_inducedUpperSets hG_up hLac_up)
          have hGU₂ : G ⊆ U₂ := fun k hk ↦
            Finset.mem_inter.mpr ⟨hGU₁ hk, Finset.mem_union_left _ hk⟩
          have hU₂_sub_U₁ : U₂ ⊆ U₁ := Finset.inter_subset_left
          have hsdiff_eq : U₁ \ U₂ = (U₁ ∩ La) \ (G ∩ La) := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_compl, U₂]
            tauto
          have hblock_nonneg : 0 ≤ ∑ i ∈ U₁ \ U₂, w i * V η (y i) := by
            rw [hsdiff_eq, Finset.sum_sdiff_eq_sub (Finset.inter_subset_inter_right hGU₁)]
            linarith [hG_nonpos_lower La hLa_low]
          have hU₂_le_U₁ : ∑ i ∈ U₂, w i * V η (y i) ≤ ∑ i ∈ U₁, w i * V η (y i) := by
            have hsub := Finset.sum_sdiff_eq_sub hU₂_sub_U₁ (f := fun i ↦ w i * V η (y i))
            linarith
          have hlt_card : (U₂ \ G).card < n := by
            rw [← hcard]
            refine Finset.card_lt_card
              ⟨Finset.sdiff_subset_sdiff hU₂_sub_U₁ (Finset.Subset.refl G), ?_⟩
            intro hsub
            have ha_in := hsub ha
            rcases Finset.mem_union.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha_in).1).2 with
              ha_inG | ha_inLac
            · exact haG ha_inG
            · exact (Finset.mem_compl.mp ha_inLac) hLa_mem.2
          exact le_trans (ih (U₂ \ G).card hlt_card U₂ rfl hU₂_up hGU₂) hU₂_le_U₁
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff_ne
          have heq : U₁ = G := Finset.Subset.antisymm hdiff_ne hGU₁
          rw [heq]
    exact hstep ((U ∪ G) \ G).card (U ∪ G) rfl
      (union_mem_inducedUpperSets hU hG_up) Finset.subset_union_right
  have hmod := sum_union_add_sum_inter (fun i ↦ w i * V η (y i)) U G
  linarith

theorem lt_isotoneIdUpper_iff_exists_mem_largest_minimizer {ι X : Type*} [LE X] [Fintype ι]
    [DecidableEq ι] {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (η : ℝ) (j : ι) :
    η < isotoneIdUpper x V w y j ↔
      ∃ r > η, ∃ Umax ∈ inducedUpperSets x,
        (∀ U ∈ inducedUpperSets x,
          ∑ i ∈ Umax, w i * V r (y i) ≤ ∑ i ∈ U, w i * V r (y i)) ∧
        (∀ U ∈ inducedUpperSets x,
          (∀ U' ∈ inducedUpperSets x, ∑ i ∈ U, w i * V r (y i) ≤ ∑ i ∈ U', w i * V r (y i)) →
          U ⊆ Umax) ∧ j ∈ Umax := by
  refine ⟨fun hη ↦ ?_, ?_⟩
  · set r := (η + isotoneIdUpper x V w y j) / 2
    have hr_def : r = (η + isotoneIdUpper x V w y j) / 2 := rfl
    have hηr : η < r := by linarith
    have hr_lt : r < isotoneIdUpper x V w y j := by linarith
    obtain ⟨Umax, hUmax_up, hUmax_min, hUmax_max⟩ :=
      exists_largest_upperSet_minimizer x (fun i ↦ w i * V r (y i))
    refine ⟨r, hηr, Umax, hUmax_up, hUmax_min, hUmax_max, ?_⟩
    by_contra hj
    have hL₀ : Umaxᶜ ∈ lowerSetsContaining x j := by
      rw [mem_lowerSetsContaining_iff, mem_inducedLowerSets_iff_compl_mem_inducedUpperSets,
        compl_compl]
      exact ⟨hUmax_up, Finset.mem_compl.mpr hj⟩
    have hle : isotoneIdUpper x V w y j ≤ r := by
      rw [isotoneIdUpper_def, Finset.sup'_le_iff]
      intro U hU
      refine le_trans (Finset.inf'_le _ hL₀) ?_
      have hne : (U ∩ Umaxᶜ).Nonempty :=
        inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU hL₀
      obtain ⟨hneg, hpos⟩ := hbracket (U ∩ Umaxᶜ) hne
      have hU_up : U ∈ inducedUpperSets x := (mem_upperSetsContaining_iff.mp hU).1
      have hU_mem : j ∈ U := (mem_upperSetsContaining_iff.mp hU).2
      have hnot_sub : ¬ (U ∪ Umax ⊆ Umax) := fun hsub ↦ hj (hsub (Finset.mem_union_left _ hU_mem))
      have hstrict : ∑ i ∈ Umax, w i * V r (y i) < ∑ i ∈ U ∪ Umax, w i * V r (y i) := by
        rcases lt_or_eq_of_le
            (hUmax_min (U ∪ Umax) (union_mem_inducedUpperSets hU_up hUmax_up)) with
          hlt' | heq'
        · exact hlt'
        · exfalso
          exact hnot_sub (hUmax_max (U ∪ Umax) (union_mem_inducedUpperSets hU_up hUmax_up)
            fun U' hU' ↦ heq' ▸ hUmax_min U' hU')
      have hsdiff : (U ∪ Umax) \ Umax = U ∩ Umaxᶜ := by ext k; simp
      have hsum_pos : 0 < ∑ i ∈ U ∩ Umaxᶜ, w i * V r (y i) := by
        rw [← hsdiff, Finset.sum_sdiff_eq_sub Finset.subset_union_right]; linarith
      exact ((idFunctionalUpper_lt_iff hV (fun i _ ↦ hw i) hneg hpos r).mpr hsum_pos).le
    exact not_le.mpr hr_lt hle
  · rintro ⟨r, hηr, Umax, hUmax_up, hUmax_min, _, hjU⟩
    have hUmax_cont : Umax ∈ upperSetsContaining x j :=
      mem_upperSetsContaining_iff.mpr ⟨hUmax_up, hjU⟩
    refine lt_of_lt_of_le hηr ?_
    rw [isotoneIdUpper_def]
    refine le_trans (Finset.le_inf' (lowerSetsContaining_nonempty x j) _ fun L hL ↦ ?_)
      (Finset.le_sup'
        (fun U ↦ (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
          idFunctionalUpper V w y (U ∩ L)) hUmax_cont)
    have hne : (Umax ∩ L).Nonempty :=
      inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hUmax_cont hL
    obtain ⟨hneg, hpos⟩ := hbracket (Umax ∩ L) hne
    have hLc_up : Lᶜ ∈ inducedUpperSets x :=
      mem_inducedLowerSets_iff_compl_mem_inducedUpperSets.mp (mem_lowerSetsContaining_iff.mp hL).1
    have hU₀_up : Umax ∩ Lᶜ ∈ inducedUpperSets x := inter_mem_inducedUpperSets hUmax_up hLc_up
    have hle_split := hUmax_min (Umax ∩ Lᶜ) hU₀_up
    have hpart :
        (∑ i ∈ Umax ∩ L, w i * V r (y i)) + (∑ i ∈ Umax ∩ Lᶜ, w i * V r (y i)) =
          ∑ i ∈ Umax, w i * V r (y i) := by
      rw [← Finset.sum_union_inter]
      have hun : (Umax ∩ L) ∪ (Umax ∩ Lᶜ) = Umax := by
        ext k
        constructor <;> intro hk <;>
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl] at hk ⊢ <;> tauto
      have hin : (Umax ∩ L) ∩ (Umax ∩ Lᶜ) = ∅ := by
        ext k; simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty]; tauto
      rw [hun, hin, Finset.sum_empty, add_zero]
    have hsum_nonpos : ∑ i ∈ Umax ∩ L, w i * V r (y i) ≤ 0 := by linarith
    by_contra hlt; push Not at hlt
    have hsum_pos : 0 < ∑ i ∈ Umax ∩ L, w i * V r (y i) :=
      (idFunctionalUpper_lt_iff hV (fun i _ ↦ hw i) hneg hpos r).mp hlt
    linarith

theorem isotoneIdUpper_mem_isotoneCone {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i))) :
    isotoneIdUpper x V w y ∈ isotoneCone x := by
  intro i j hij
  refine le_of_forall_lt fun η hη ↦ ?_
  obtain ⟨r, hηr, Umax, hUmax_up, hUmax_min, hUmax_max, hiU⟩ :=
    (lt_isotoneIdUpper_iff_exists_mem_largest_minimizer hV hw hbracket η i).mp hη
  have hjU : j ∈ Umax := (mem_inducedUpperSets_iff.mp hUmax_up) hiU hij
  exact (lt_isotoneIdUpper_iff_exists_mem_largest_minimizer hV hw hbracket η j).mpr
    ⟨r, hηr, Umax, hUmax_up, hUmax_min, hUmax_max, hjU⟩

/-- Saddle-point `max`--`min` = `min`--`max` duality for `isotoneIdLower`. -/
theorem isotoneIdLower_eq_inf'_sup' {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (j : ι) :
    isotoneIdLower x V w y j =
      (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
        (upperSetsContaining x j).sup' (upperSetsContaining_nonempty x j) fun U ↦
          idFunctionalLower V w y (U ∩ L) := by
  refine le_antisymm ?_ ?_
  · rw [isotoneIdLower_def, Finset.sup'_le_iff]
    intro U hU
    refine Finset.le_inf' _ _ fun L hL ↦ ?_
    exact le_trans (Finset.inf'_le _ hL)
      (Finset.le_sup' (fun U ↦ idFunctionalLower V w y (U ∩ L)) hU)
  · set η := isotoneIdLower x V w y j
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set G := geFinset (isotoneIdLower x V w y) (η + ε)
    have hG_up : G ∈ inducedUpperSets x :=
      geFinset_mem_inducedUpperSets (isotoneIdLower_mem_isotoneCone hV hw hbracket) (η + ε)
    have hG_min := geFinset_isotoneIdLower_isMin (x := x) hV hw hbracket (η + ε)
    have hjG : j ∉ G := by
      rw [mem_geFinset_iff]; linarith
    have hL₀ : Gᶜ ∈ lowerSetsContaining x j := by
      rw [mem_lowerSetsContaining_iff, mem_inducedLowerSets_iff_compl_mem_inducedUpperSets,
        compl_compl]
      exact ⟨hG_up, Finset.mem_compl.mpr hjG⟩
    refine le_trans (Finset.inf'_le _ hL₀) (Finset.sup'_le _ _ fun U hU ↦ ?_)
    have hne : (U ∩ Gᶜ).Nonempty :=
      inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining hU hL₀
    obtain ⟨hneg, hpos⟩ := hbracket (U ∩ Gᶜ) hne
    have hU_up : U ∈ inducedUpperSets x := (mem_upperSetsContaining_iff.mp hU).1
    have hU_union : U ∪ G ∈ inducedUpperSets x := union_mem_inducedUpperSets hU_up hG_up
    have hmin_le := hG_min (U ∪ G) hU_union
    have hsdiff : (U ∪ G) \ G = U ∩ Gᶜ := by ext k; simp
    have hsum_nonneg : 0 ≤ ∑ i ∈ U ∩ Gᶜ, w i * V (η + ε) (y i) := by
      have hsub := Finset.sum_sdiff_eq_sub (Finset.subset_union_right (s₁ := U) (s₂ := G))
        (f := fun i ↦ w i * V (η + ε) (y i))
      rw [hsdiff] at hsub
      linarith
    by_contra hgt; push Not at hgt
    have hsum_neg : ∑ i ∈ U ∩ Gᶜ, w i * V (η + ε) (y i) < 0 :=
      weightedSum_lt_zero_of_lt_idFunctionalLower hV (fun i _ ↦ hw i) hneg hgt
    linarith

/-- Any `g₁ ∈ isotoneCone x` whose weak superlevel sets `{j | η ≤ g₁ j}` minimize
`U ↦ ∑ i ∈ U, w i * V η (y i)` over `inducedUpperSets x` for every `η : ℝ` minimizes the
weighted mixture loss `∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)` over `isotoneCone x`. -/
theorem isMinOn_sum_mul_mixtureIdLoss_of_superlevel_min {ι X : Type*} [LE X] [Fintype ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    {w y g₁ : ι → ℝ}
    (hsuper : ∀ η : ℝ, ∀ U ∈ inducedUpperSets x,
      ∑ i ∈ geFinset g₁ η, w i * V η (y i) ≤ ∑ i ∈ U, w i * V η (y i)) :
    IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone x) g₁ := by
  intro g hg
  change (∑ j, w j * mixtureIdLoss V H₁ (g₁ j) (y j)) ≤
    ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)
  rw [← sub_nonpos, ← Finset.sum_sub_distrib,
    sum_mul_mixtureIdLoss_sub hV.monotone H₁ Finset.univ w y g₁ g]
  refine integral_nonpos_of_ae (ae_of_all _ fun η ↦ ?_)
  change (∑ i, w i * (((if η ≤ g₁ i then (1 : ℝ) else 0) - (if η ≤ g i then (1 : ℝ) else 0)) *
    V η (y i))) ≤ 0
  have heq :
      (∑ i, w i * (((if η ≤ g₁ i then (1 : ℝ) else 0) - (if η ≤ g i then (1 : ℝ) else 0)) *
        V η (y i))) =
      (∑ i ∈ geFinset g₁ η, w i * V η (y i)) - ∑ i ∈ geFinset g η, w i * V η (y i) := by
    simp only [geFinset_def, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [heq]
  linarith [hsuper η (geFinset g η) (geFinset_mem_inducedUpperSets hg η)]

/-- The lower isotonic estimator `isotoneIdLower x V w y` minimizes the weighted mixture loss
over `isotoneCone x`. -/
theorem sum_mul_mixtureIdLoss_isotoneIdLower_le {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    {w y : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    {g : ι → ℝ} (hg : g ∈ isotoneCone x) :
    ∑ j, w j * mixtureIdLoss V H₁ (isotoneIdLower x V w y j) (y j) ≤
      ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j) :=
  isMinOn_sum_mul_mixtureIdLoss_of_superlevel_min hV
    (geFinset_isotoneIdLower_isMin hV hw hbracket) hg

/-- Every minimizer `g₁ ∈ isotoneCone x` of a strictly-open-interval mixture loss satisfies
`isotoneIdLower x V w y j ≤ g₁ j` for all `j : ι`. -/
theorem isotoneIdLower_le_of_isMinOn {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {w y g₁ : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hg₁ : g₁ ∈ isotoneCone x)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone x) g₁)
    (j : ι) :
    isotoneIdLower x V w y j ≤ g₁ j := by
  by_contra hlt; push Not at hlt
  set m := isotoneIdLower x V w y
  have hm_min := sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV hw hbracket hg₁
  have hg₁_min := hmin (isotoneIdLower_mem_isotoneCone hV hw hbracket)
  have heq_sum :
      (∑ k, w k * mixtureIdLoss V H₁ (m k) (y k)) =
        ∑ k, w k * mixtureIdLoss V H₁ (g₁ k) (y k) := le_antisymm hm_min hg₁_min
  set diff : ℝ → ℝ := fun η ↦
    (∑ k ∈ geFinset m η, w k * V η (y k)) - ∑ k ∈ geFinset g₁ η, w k * V η (y k)
  have hdiff_int : Integrable diff H₁ := by
    have hint := integrable_finset_sum' Finset.univ
      (fun k η ↦ w k * (elemIdScore V η (m k) (y k) - elemIdScore V η (g₁ k) (y k))) H₁ fun k _ ↦
      ((integrable_elemIdScore hV.monotone H₁ (m k) (y k)).sub
        (integrable_elemIdScore hV.monotone H₁ (g₁ k) (y k))).const_mul (w k)
    refine hint.congr (ae_of_all _ fun η ↦ ?_)
    simp only [diff, geFinset_def, Finset.sum_filter, elemIdScore_sub_elemIdScore]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have h_int_eq : ∫ η, diff η ∂H₁ = 0 := by
    have hsum :
        (∑ k, (w k * mixtureIdLoss V H₁ (m k) (y k) - w k * mixtureIdLoss V H₁ (g₁ k) (y k))) =
          ∫ η, diff η ∂H₁ := by
      rw [sum_mul_mixtureIdLoss_sub hV.monotone H₁ Finset.univ w y m g₁]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      simp only [diff, geFinset_def, Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [← hsum, Finset.sum_sub_distrib, heq_sum, sub_self]
  have hdiff_nonpos : ∀ η, diff η ≤ 0 := fun η ↦ by
    dsimp only [diff]
    linarith [geFinset_isotoneIdLower_isMin hV hw hbracket η (geFinset g₁ η)
      (geFinset_mem_inducedUpperSets hg₁ η)]
  have hneg_on : ∀ η ∈ Ioo (g₁ j) (m j), diff η < 0 := by
    intro η hη
    obtain ⟨r, hηr, Uj, hUj, hneg⟩ :=
      (lt_isotoneIdLower_iff_exists_strict hV hw hbracket η j).mp hη.2
    set U := geFinset g₁ η
    have hU_up : U ∈ inducedUpperSets x := geFinset_mem_inducedUpperSets hg₁ η
    have hj_not : j ∉ U := by
      rw [mem_geFinset_iff]; exact not_le.mpr hη.1
    have hUc_low : Uᶜ ∈ inducedLowerSets x := by
      rw [mem_inducedLowerSets_iff_compl_mem_inducedUpperSets, compl_compl]
      exact hU_up
    have hUc_cont : Uᶜ ∈ lowerSetsContaining x j :=
      mem_lowerSetsContaining_iff.mpr ⟨hUc_low, Finset.mem_compl.mpr hj_not⟩
    have hmono := hV.weightedSum_monotone (y := y) (S := Uj ∩ Uᶜ) (fun i _ ↦ hw i) hηr.le
    have hlt0 : ∑ k ∈ Uj ∩ Uᶜ, w k * V η (y k) < 0 :=
      lt_of_le_of_lt hmono (hneg Uᶜ hUc_cont)
    have hsdiff : (U ∪ Uj) \ U = Uj ∩ Uᶜ := by ext k; simp
    have hsub := Finset.sum_sdiff_eq_sub (Finset.subset_union_left (s₁ := U) (s₂ := Uj))
      (f := fun k ↦ w k * V η (y k))
    rw [hsdiff] at hsub
    have hge_le := geFinset_isotoneIdLower_isMin hV hw hbracket η (U ∪ Uj)
      (union_mem_inducedUpperSets hU_up (mem_upperSetsContaining_iff.mp hUj).1)
    dsimp only [diff]; linarith
  have hlt0 := integral_lt_zero_of_nonpos_of_Ioo hdiff_int hdiff_nonpos
    (hH₁ (g₁ j) (m j) hlt) hneg_on
  linarith

/-- Every minimizer `g₁ ∈ isotoneCone x` of a strictly-open-interval mixture loss satisfies
`g₁ j ≤ isotoneIdUpper x V w y j` for all `j : ι`. -/
theorem le_isotoneIdUpper_of_isMinOn {ι X : Type*} [LE X] [Fintype ι] [DecidableEq ι]
    {x : ι → X} {V : ℝ → ℝ → ℝ}
    (hV : IsIdentificationFun V) {H₁ : Measure ℝ} [IsLocallyFiniteMeasure H₁]
    (hH₁ : ∀ a b : ℝ, a < b → 0 < H₁ (Ioo a b)) {w y g₁ : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hbracket : ∀ S : Finset ι, S.Nonempty →
      (∃ a, ∑ i ∈ S, w i * V a (y i) < 0) ∧ (∃ b, 0 < ∑ i ∈ S, w i * V b (y i)))
    (hg₁ : g₁ ∈ isotoneCone x)
    (hmin : IsMinOn (fun g ↦ ∑ j, w j * mixtureIdLoss V H₁ (g j) (y j)) (isotoneCone x) g₁)
    (j : ι) :
    g₁ j ≤ isotoneIdUpper x V w y j := by
  by_contra hlt; push Not at hlt
  set m := isotoneIdLower x V w y
  have hm_min := sum_mul_mixtureIdLoss_isotoneIdLower_le (H₁ := H₁) hV hw hbracket hg₁
  have hg₁_min := hmin (isotoneIdLower_mem_isotoneCone hV hw hbracket)
  have heq_sum :
      (∑ k, w k * mixtureIdLoss V H₁ (m k) (y k)) =
        ∑ k, w k * mixtureIdLoss V H₁ (g₁ k) (y k) := le_antisymm hm_min hg₁_min
  set diff : ℝ → ℝ := fun η ↦
    (∑ k ∈ geFinset m η, w k * V η (y k)) - ∑ k ∈ geFinset g₁ η, w k * V η (y k)
  have hdiff_int : Integrable diff H₁ := by
    have hint := integrable_finset_sum' Finset.univ
      (fun k η ↦ w k * (elemIdScore V η (m k) (y k) - elemIdScore V η (g₁ k) (y k))) H₁ fun k _ ↦
      ((integrable_elemIdScore hV.monotone H₁ (m k) (y k)).sub
        (integrable_elemIdScore hV.monotone H₁ (g₁ k) (y k))).const_mul (w k)
    refine hint.congr (ae_of_all _ fun η ↦ ?_)
    simp only [diff, geFinset_def, Finset.sum_filter, elemIdScore_sub_elemIdScore]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have h_int_eq : ∫ η, diff η ∂H₁ = 0 := by
    have hsum :
        (∑ k, (w k * mixtureIdLoss V H₁ (m k) (y k) - w k * mixtureIdLoss V H₁ (g₁ k) (y k))) =
          ∫ η, diff η ∂H₁ := by
      rw [sum_mul_mixtureIdLoss_sub hV.monotone H₁ Finset.univ w y m g₁]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      simp only [diff, geFinset_def, Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [← hsum, Finset.sum_sub_distrib, heq_sum, sub_self]
  have hdiff_nonpos : ∀ η, diff η ≤ 0 := fun η ↦ by
    dsimp only [diff]
    linarith [geFinset_isotoneIdLower_isMin hV hw hbracket η (geFinset g₁ η)
      (geFinset_mem_inducedUpperSets hg₁ η)]
  have hneg_on : ∀ η ∈ Ioo (isotoneIdUpper x V w y j) (g₁ j), diff η < 0 := by
    intro η hη
    obtain ⟨Umax, hUmax_up, hUmax_min, hUmax_max⟩ :=
      exists_largest_upperSet_minimizer x (fun i ↦ w i * V η (y i))
    have hj_not_max : j ∉ Umax := fun hj_in ↦
      lt_irrefl (isotoneIdUpper x V w y j)
        ((lt_isotoneIdUpper_iff_exists_mem_largest_minimizer hV hw hbracket
          (isotoneIdUpper x V w y j) j).mpr ⟨η, hη.1, Umax, hUmax_up, hUmax_min, hUmax_max, hj_in⟩)
    have hj_in_g₁ : j ∈ geFinset g₁ η := mem_geFinset_iff.mpr hη.2.le
    have hnot_sub : ¬ (geFinset g₁ η ⊆ Umax) := fun hsub ↦ hj_not_max (hsub hj_in_g₁)
    have hstrict : ∑ k ∈ Umax, w k * V η (y k) < ∑ k ∈ geFinset g₁ η, w k * V η (y k) := by
      rcases lt_or_eq_of_le (hUmax_min (geFinset g₁ η) (geFinset_mem_inducedUpperSets hg₁ η)) with
        hlt' | heq'
      · exact hlt'
      · exfalso
        exact hnot_sub (hUmax_max (geFinset g₁ η) (geFinset_mem_inducedUpperSets hg₁ η)
          fun U' hU' ↦ heq' ▸ hUmax_min U' hU')
    have hGle := geFinset_isotoneIdLower_isMin hV hw hbracket η Umax hUmax_up
    dsimp only [diff]; linarith
  have hlt0 := integral_lt_zero_of_nonpos_of_Ioo hdiff_int hdiff_nonpos
    (hH₁ (isotoneIdUpper x V w y j) (g₁ j) hlt) hneg_on
  linarith

end IsotoneIdEstimators

/-! ### Generalized Bregman elicitation of functional--Bayes-risk pairs -/

section BregmanBayesElicitation

/-- Generalized Bregman Bayes-risk score
`L'(x₁, y) + ∫_0^{x₂} h(t) dt + h(x₂)(L(x₁, y) - x₂)`. -/
@[expose] noncomputable def bregmanBayesScore (L' L : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (x₁ x₂ y : ℝ) : ℝ :=
  L' x₁ y + (∫ t in (0 : ℝ)..x₂, h t) + h x₂ * (L x₁ y - x₂)

theorem bregmanBayesScore_def (L' L : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (x₁ x₂ y : ℝ) :
    bregmanBayesScore L' L h x₁ x₂ y =
      L' x₁ y + (∫ t in (0 : ℝ)..x₂, h t) + h x₂ * (L x₁ y - x₂) := rfl

@[simp, grind =] theorem bregmanBayesScore_apply (L' L : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (x₁ x₂ y : ℝ) :
    bregmanBayesScore L' L h x₁ x₂ y =
      L' x₁ y + (∫ t in (0 : ℝ)..x₂, h t) + h x₂ * (L x₁ y - x₂) := rfl

private lemma bregman_interval_nonneg {h : ℝ → ℝ} (hh : Antitone h) (b x₂ : ℝ) :
    0 ≤ (∫ t in (0 : ℝ)..x₂, h t) - (∫ t in (0 : ℝ)..b, h t) - h x₂ * (x₂ - b) := by
  have hint2 : IntervalIntegrable h volume 0 b := hh.intervalIntegrable
  have hint3 : IntervalIntegrable h volume b x₂ := hh.intervalIntegrable
  have hsub : (∫ t in (0 : ℝ)..x₂, h t) - (∫ t in (0 : ℝ)..b, h t) = ∫ t in b..x₂, h t :=
    sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hint2 hint3).symm
  rw [hsub]
  rcases le_or_gt b x₂ with hbx | hxb
  · have hconst : ∫ _ in b..x₂, h x₂ = h x₂ * (x₂ - b) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst, ← intervalIntegral.integral_sub hint3 intervalIntegrable_const]
    refine intervalIntegral.integral_nonneg hbx fun t ht ↦ ?_
    exact sub_nonneg.mpr (hh ht.2)
  · rw [intervalIntegral.integral_symm x₂ b]
    have hconst : ∫ _ in x₂..b, h x₂ = h x₂ * (b - x₂) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hpos : 0 ≤ ∫ t in x₂..b, (h x₂ - h t) := by
      refine intervalIntegral.integral_nonneg hxb.le fun t ht ↦ ?_
      exact sub_nonneg.mpr (hh ht.1)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint3.symm, hconst] at hpos
    linarith

private lemma bregman_interval_pos {h : ℝ → ℝ} (hh : StrictAnti h) {b x₂ : ℝ} (hne : x₂ ≠ b) :
    0 < (∫ t in (0 : ℝ)..x₂, h t) - (∫ t in (0 : ℝ)..b, h t) - h x₂ * (x₂ - b) := by
  have hint2 : IntervalIntegrable h volume 0 b := hh.antitone.intervalIntegrable
  have hint3 : IntervalIntegrable h volume b x₂ := hh.antitone.intervalIntegrable
  have hsub : (∫ t in (0 : ℝ)..x₂, h t) - (∫ t in (0 : ℝ)..b, h t) = ∫ t in b..x₂, h t :=
    sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hint2 hint3).symm
  rw [hsub]
  rcases lt_or_gt_of_ne hne.symm with hbx | hxb
  · set m := (b + x₂) / 2 with hm_def
    have hbm : b < m := by linarith [hm_def]
    have hmx : m < x₂ := by linarith [hm_def]
    have h1 : IntervalIntegrable h volume b m := hh.antitone.intervalIntegrable
    have h2 : IntervalIntegrable h volume m x₂ := hh.antitone.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h1_ge : (h m) * (m - b) ≤ ∫ t in b..m, h t := by
      have hc : ∫ _ in b..m, h m = h m * (m - b) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hbm.le intervalIntegrable_const h1
        fun t ht ↦ hh.antitone ht.2
    have h2_ge : (h x₂) * (x₂ - m) ≤ ∫ t in m..x₂, h t := by
      have hc : ∫ _ in m..x₂, h x₂ = h x₂ * (x₂ - m) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hmx.le intervalIntegrable_const h2
        fun t ht ↦ hh.antitone ht.2
    have hhm : h x₂ < h m := hh hmx
    have hpos : 0 < (h m - h x₂) * (m - b) := mul_pos (sub_pos.mpr hhm) (sub_pos.mpr hbm)
    linarith
  · set m := (x₂ + b) / 2 with hm_def
    have hxm : x₂ < m := by linarith [hm_def]
    have hmb : m < b := by linarith [hm_def]
    rw [intervalIntegral.integral_symm x₂ b]
    have h1 : IntervalIntegrable h volume x₂ m := hh.antitone.intervalIntegrable
    have h2 : IntervalIntegrable h volume m b := hh.antitone.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h1_le : ∫ t in x₂..m, h t ≤ h x₂ * (m - x₂) := by
      have hc : ∫ _ in x₂..m, h x₂ = h x₂ * (m - x₂) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hxm.le h1 intervalIntegrable_const
        fun t ht ↦ hh.antitone ht.1
    have h2_le : ∫ t in m..b, h t ≤ h m * (b - m) := by
      have hc : ∫ _ in m..b, h m = h m * (b - m) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hmb.le h2 intervalIntegrable_const
        fun t ht ↦ hh.antitone ht.1
    have hhm : h m < h x₂ := hh hxm
    have hpos : 0 < (h x₂ - h m) * (b - m) := mul_pos (sub_pos.mpr hhm) (sub_pos.mpr hmb)
    linarith

private lemma integral_bregmanBayesScore_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    {L' L : ℝ → ℝ → ℝ} {h : ℝ → ℝ} (x₁ x₂ : ℝ)
    (hintL' : Integrable (fun y ↦ L' x₁ y) P)
    (hintL : Integrable (fun y ↦ L x₁ y) P) :
    ∫ y, bregmanBayesScore L' L h x₁ x₂ y ∂P =
      (∫ y, L' x₁ y ∂P) + (∫ t in (0 : ℝ)..x₂, h t) +
        h x₂ * ((∫ y, L x₁ y ∂P) - x₂) := by
  have heq : (fun y ↦ bregmanBayesScore L' L h x₁ x₂ y) =
      fun y ↦ (L' x₁ y + ∫ t in (0 : ℝ)..x₂, h t) + h x₂ * (L x₁ y - x₂) := by
    ext y; exact bregmanBayesScore_apply L' L h x₁ x₂ y
  have h1 : Integrable (fun y ↦ L' x₁ y + ∫ t in (0 : ℝ)..x₂, h t) P :=
    hintL'.add (integrable_const _)
  have h2 : Integrable (fun y ↦ h x₂ * (L x₁ y - x₂)) P :=
    (hintL.sub (integrable_const _)).const_mul _
  rw [heq, integral_add h1 h2, integral_add hintL' (integrable_const _), integral_const_mul,
    integral_sub hintL (integrable_const _), integral_const, integral_const]
  simp [Measure.real]

/-- Consistency of `bregmanBayesScore` for a functional--Bayes-risk pair `(t, b)` when `h` is
nonnegative and monotone nonincreasing (Frongillo and Kash, 2020, Theorem 1). -/
theorem bregmanBayesScore_consistent {P : Measure ℝ} [IsProbabilityMeasure P]
    {L' L : ℝ → ℝ → ℝ} {h : ℝ → ℝ} (hh_nonneg : ∀ r, 0 ≤ h r) (hh_anti : Antitone h)
    {t b : ℝ}
    (hintL' : ∀ x₁, Integrable (fun y ↦ L' x₁ y) P)
    (hintL : ∀ x₁, Integrable (fun y ↦ L x₁ y) P)
    (hL'_cons : ∀ x₁, ∫ y, L' t y ∂P ≤ ∫ y, L' x₁ y ∂P)
    (hb_eq : b = ∫ y, L t y ∂P)
    (hL_cons : ∀ x₁, ∫ y, L t y ∂P ≤ ∫ y, L x₁ y ∂P)
    (x₁ x₂ : ℝ) :
    ∫ y, bregmanBayesScore L' L h t b y ∂P ≤ ∫ y, bregmanBayesScore L' L h x₁ x₂ y ∂P := by
  rw [integral_bregmanBayesScore_eq t b (hintL' t) (hintL t),
    integral_bregmanBayesScore_eq x₁ x₂ (hintL' x₁) (hintL x₁)]
  have h1 : 0 ≤ (∫ y, L' x₁ y ∂P) - ∫ y, L' t y ∂P := sub_nonneg.mpr (hL'_cons x₁)
  have h2 : 0 ≤ h x₂ * ((∫ y, L x₁ y ∂P) - ∫ y, L t y ∂P) :=
    mul_nonneg (hh_nonneg x₂) (sub_nonneg.mpr (hL_cons x₁))
  have h3 := bregman_interval_nonneg hh_anti b x₂
  have hcancel : (h x₂ - h b) * ((∫ y, L t y ∂P) - b) = 0 := by rw [← hb_eq, sub_self, mul_zero]
  have hid :
      ((∫ y, L' x₁ y ∂P) + (∫ t in (0 : ℝ)..x₂, h t) + h x₂ * ((∫ y, L x₁ y ∂P) - x₂)) -
        ((∫ y, L' t y ∂P) + (∫ t in (0 : ℝ)..b, h t) + h b * ((∫ y, L t y ∂P) - b)) =
      ((∫ y, L' x₁ y ∂P) - ∫ y, L' t y ∂P) +
        h x₂ * ((∫ y, L x₁ y ∂P) - ∫ y, L t y ∂P) +
        ((∫ t in (0 : ℝ)..x₂, h t) - (∫ t in (0 : ℝ)..b, h t) - h x₂ * (x₂ - b)) +
        (h x₂ - h b) * ((∫ y, L t y ∂P) - b) := by ring
  linarith

/-- Strict consistency of `bregmanBayesScore` when `h` is strictly positive and strictly
decreasing and `L` is strictly consistent for `T` (Frongillo and Kash, 2020, Theorem 1). -/
theorem bregmanBayesScore_strictlyConsistent {P : Measure ℝ} [IsProbabilityMeasure P]
    {L' L : ℝ → ℝ → ℝ} {h : ℝ → ℝ} (hh_pos : ∀ r, 0 < h r) (hh_strict : StrictAnti h)
    {T : Set ℝ} {t b : ℝ}
    (hintL' : ∀ x₁, Integrable (fun y ↦ L' x₁ y) P)
    (hintL : ∀ x₁, Integrable (fun y ↦ L x₁ y) P)
    (hL'_cons : ∀ x₁, ∫ y, L' t y ∂P ≤ ∫ y, L' x₁ y ∂P)
    (hb_eq : b = ∫ y, L t y ∂P)
    (hL_cons : ∀ x₁, ∫ y, L t y ∂P ≤ ∫ y, L x₁ y ∂P)
    (hL_strict : ∀ x₁ ∉ T, ∫ y, L t y ∂P < ∫ y, L x₁ y ∂P)
    {x₁ x₂ : ℝ} (hne : x₁ ∉ T ∨ x₂ ≠ b) :
    ∫ y, bregmanBayesScore L' L h t b y ∂P < ∫ y, bregmanBayesScore L' L h x₁ x₂ y ∂P := by
  rw [integral_bregmanBayesScore_eq t b (hintL' t) (hintL t),
    integral_bregmanBayesScore_eq x₁ x₂ (hintL' x₁) (hintL x₁)]
  have h1 : 0 ≤ (∫ y, L' x₁ y ∂P) - ∫ y, L' t y ∂P := sub_nonneg.mpr (hL'_cons x₁)
  have h2 : 0 ≤ h x₂ * ((∫ y, L x₁ y ∂P) - ∫ y, L t y ∂P) :=
    mul_nonneg (hh_pos x₂).le (sub_nonneg.mpr (hL_cons x₁))
  have h3 := bregman_interval_nonneg hh_strict.antitone b x₂
  have hcancel : (h x₂ - h b) * ((∫ y, L t y ∂P) - b) = 0 := by rw [← hb_eq, sub_self, mul_zero]
  have hid :
      ((∫ y, L' x₁ y ∂P) + (∫ t in (0 : ℝ)..x₂, h t) + h x₂ * ((∫ y, L x₁ y ∂P) - x₂)) -
        ((∫ y, L' t y ∂P) + (∫ t in (0 : ℝ)..b, h t) + h b * ((∫ y, L t y ∂P) - b)) =
      ((∫ y, L' x₁ y ∂P) - ∫ y, L' t y ∂P) +
        h x₂ * ((∫ y, L x₁ y ∂P) - ∫ y, L t y ∂P) +
        ((∫ t in (0 : ℝ)..x₂, h t) - (∫ t in (0 : ℝ)..b, h t) - h x₂ * (x₂ - b)) +
        (h x₂ - h b) * ((∫ y, L t y ∂P) - b) := by ring
  rcases hne with hx1 | hx2
  · have h2pos : 0 < h x₂ * ((∫ y, L x₁ y ∂P) - ∫ y, L t y ∂P) :=
      mul_pos (hh_pos x₂) (sub_pos.mpr (hL_strict x₁ hx1))
    linarith
  · have h3pos := bregman_interval_pos hh_strict hx2
    linarith

end BregmanBayesElicitation

end ProbabilityTheory
