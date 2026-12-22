module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.Data.EReal.Lattice
import TauCeti.Data.EReal.Operations

/-!
# The Fundamental Risk Quadrangle and Expectation-Shift Bijections

Formalizes the Rockafellar–Uryasev–Zabarankin fundamental risk quadrangle functionals on
`MeasureTheory.Lp ℝ 2 P` over a probability space `(Ω, P)` under standard Lean axioms, together
with infimal projection operators and the horizontal expectation-shift bijections between risk and
deviation and between regret and error.

## Main declarations

* `ProbabilityTheory.l2Expectation`, `ProbabilityTheory.IsRegularRiskMeasure`,
  `ProbabilityTheory.IsRegularDeviationMeasure`, `ProbabilityTheory.IsRegularRegretMeasure`,
  `ProbabilityTheory.IsRegularErrorMeasure`, `ProbabilityTheory.IsPosHomogeneousLp`,
  `ProbabilityTheory.IsMonotoneLp`: expectation and regular quadrangle functionals on `Lp ℝ 2 P`.
* `ProbabilityTheory.quadrangleRiskOfRegret`, `ProbabilityTheory.quadrangleDeviationOfError`,
  `ProbabilityTheory.quadrangleStatistic`, `ProbabilityTheory.quadrangleRegretStatistic`,
  `ProbabilityTheory.IsRegularRiskQuadrangle`: infimal projections, statistic correspondences, and
  the complete quadrangle relationship bundle.
* `ProbabilityTheory.isRegularDeviationMeasure_sub_l2Expectation_iff`,
  `ProbabilityTheory.isRegularRiskMeasure_add_l2Expectation_iff`,
  `ProbabilityTheory.isRegularErrorMeasure_sub_l2Expectation_iff`,
  `ProbabilityTheory.isRegularRegretMeasure_add_l2Expectation_iff`,
  `ProbabilityTheory.IsRegularRiskMeasure.monotone_iff_deviation_le_essSup_sub`,
  `ProbabilityTheory.IsRegularRegretMeasure.monotone_iff_error_le_abs_l2Expectation`: Parts (a) and
  (b) of the Rockafellar–Uryasev Quadrangle Theorem.

## References

* Anton Malandii, Stan Uryasev, *Support Vector Regression: Risk Quadrangle Framework*,
  arXiv:2212.09178 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section L2ExpectationAndLSC
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Expectation functional `X ↦ ∫ ω, X ω ∂P` on `Lp ℝ 2 P`. -/
noncomputable def l2Expectation (X : Lp ℝ 2 P) : ℝ := ∫ ω, X ω ∂P

theorem l2Expectation_def : l2Expectation P = fun X : Lp ℝ 2 P ↦ ∫ ω, X ω ∂P := by rfl

@[simp, grind =]
theorem l2Expectation_apply (X : Lp ℝ 2 P) : l2Expectation P X = ∫ ω, X ω ∂P := by rfl

/-- Nonpositive `Lp ℝ 2 P` elements have nonpositive expectation. -/
theorem l2Expectation_nonpos_of_nonpos {X : Lp ℝ 2 P} (hX : X ≤ 0) : l2Expectation P X ≤ 0 := by
  rw [l2Expectation_apply]; refine integral_nonpos_of_ae ?_
  filter_upwards [(Lp.coeFn_le X 0).mpr hX, Lp.coeFn_zero ℝ 2 P] with ω h1 h0 using h1.trans_eq h0

variable [IsProbabilityMeasure P]

private lemma norm_const_lp_two (c : ℝ) : ‖Lp.const 2 P c‖ = |c| := by
  have h := Lp.norm_const (p := (2 : ℝ≥0∞)) (μ := P) (c := c) (by norm_num)
  rwa [probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs] at h

/-- On `Lp ℝ 2 P`, expectation coincides with the `L²` inner product against `Lp.const 2 P 1`. -/
theorem l2Expectation_eq_inner_const_one (X : Lp ℝ 2 P) :
    l2Expectation P X = ⟪Lp.const 2 P (1 : ℝ), X⟫ := by
  rw [l2Expectation_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω hω; rw [hω]; simp

/-- Expectation of `0 : Lp ℝ 2 P` is `0`. -/
theorem l2Expectation_zero : l2Expectation P 0 = 0 := by
  rw [l2Expectation_eq_inner_const_one, inner_zero_right]

/-- Expectation of `Lp.const 2 P c` equals `c`. -/
theorem l2Expectation_const (c : ℝ) : l2Expectation P (Lp.const 2 P c) = c := by
  rw [l2Expectation_apply, integral_congr_ae (Lp.coeFn_const 2 P c)]
  simp only [Function.const_apply, integral_const, probReal_univ, one_smul]

/-- Additivity of `l2Expectation P`. -/
theorem l2Expectation_add (X Y : Lp ℝ 2 P) :
    l2Expectation P (X + Y) = l2Expectation P X + l2Expectation P Y := by
  simp only [l2Expectation_eq_inner_const_one, inner_add_right]

/-- Subtraction linearity of `l2Expectation P`. -/
theorem l2Expectation_sub (X Y : Lp ℝ 2 P) :
    l2Expectation P (X - Y) = l2Expectation P X - l2Expectation P Y := by
  simp only [l2Expectation_eq_inner_const_one, inner_sub_right]

/-- Negation linearity of `l2Expectation P`. -/
theorem l2Expectation_neg (X : Lp ℝ 2 P) : l2Expectation P (-X) = -l2Expectation P X := by
  simp only [l2Expectation_eq_inner_const_one, inner_neg_right]

/-- Scalar homogeneity of `l2Expectation P`. -/
theorem l2Expectation_smul (t : ℝ) (X : Lp ℝ 2 P) :
    l2Expectation P (t • X) = t * l2Expectation P X := by
  simp only [l2Expectation_eq_inner_const_one, inner_smul_right]

/-- Cauchy–Schwarz bound `|∫ ω, X ω ∂P| ≤ ‖X‖` on a probability space. -/
theorem abs_l2Expectation_le_norm (X : Lp ℝ 2 P) : |l2Expectation P X| ≤ ‖X‖ := by
  rw [l2Expectation_eq_inner_const_one]
  calc
    |⟪Lp.const 2 P (1 : ℝ), X⟫| ≤ ‖Lp.const 2 P (1 : ℝ)‖ * ‖X‖ := abs_real_inner_le_norm _ _
    _ = ‖X‖ := by rw [norm_const_lp_two P 1, abs_one, one_mul]

/-- Continuity of `l2Expectation P : Lp ℝ 2 P → ℝ`. -/
theorem continuous_l2Expectation : Continuous (l2Expectation P) := by
  rw [funext (l2Expectation_eq_inner_const_one P)]; exact continuous_const.inner continuous_id

/-- An `EReal`-valued functional avoiding `⊥` is lower semicontinuous iff all real sublevel sets
are closed. -/
theorem lowerSemicontinuous_iff_isClosed_sublevel_ereal {α : Type*} [TopologicalSpace α]
    {F : α → EReal} (hbot : ∀ x, F x ≠ ⊥) :
    LowerSemicontinuous F ↔ ∀ c : ℝ, IsClosed {x : α | F x ≤ (c : EReal)} := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  refine ⟨fun h c ↦ h (c : EReal), fun h y ↦ ?_⟩
  induction y using EReal.rec with
  | bot => rw [show F ⁻¹' Iic (⊥ : EReal) = ∅ by ext x; simp [hbot x]]; exact isClosed_empty
  | coe c => exact h c
  | top => rw [show F ⁻¹' Iic (⊤ : EReal) = univ by ext x; simp]; exact isClosed_univ

private lemma lowerSemicontinuous_add_coe_of_continuous {α : Type*} [TopologicalSpace α]
    {F : α → EReal} {g : α → ℝ} (hF : LowerSemicontinuous F) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ F x + (g x : EReal)) := by
  rw [lowerSemicontinuous_iff_le_liminf]; intro x
  have hlim := ((EReal.continuous_coe_iff.mpr hg).tendsto x).liminf_eq
  calc
    F x + (g x : EReal) ≤ liminf F (𝓝 x) + liminf (fun y ↦ (g y : EReal)) (𝓝 x) := by
      rw [hlim]; gcongr; exact hF.le_liminf x
    _ ≤ liminf (fun y ↦ F y + (g y : EReal)) (𝓝 x) := EReal.le_liminf_add

/-- Adding `(l2Expectation P X : EReal)` preserves closedness of real sublevel sets. -/
theorem isClosed_sublevel_add_l2Expectation_iff {F : Lp ℝ 2 P → EReal} (hbot : ∀ X, F X ≠ ⊥) :
    (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | (l2Expectation P X : EReal) + F X ≤ (c : EReal)}) ↔
      ∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | F X ≤ (c : EReal)} := by
  have hbot' : ∀ X, (l2Expectation P X : EReal) + F X ≠ ⊥ := fun X ↦
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hbot X⟩
  rw [← lowerSemicontinuous_iff_isClosed_sublevel_ereal hbot',
    ← lowerSemicontinuous_iff_isClosed_sublevel_ereal hbot]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert lowerSemicontinuous_add_coe_of_continuous h (continuous_l2Expectation P).neg using 1
    ext X; change F X = ((l2Expectation P X : EReal) + F X) + ((-l2Expectation P X : ℝ) : EReal)
    rw [EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_left]
  · convert lowerSemicontinuous_add_coe_of_continuous h (continuous_l2Expectation P) using 1
    ext X; exact add_comm _ _

/-- Subtracting `(l2Expectation P X : EReal)` preserves closedness of real sublevel sets. -/
theorem isClosed_sublevel_sub_l2Expectation_iff {F : Lp ℝ 2 P → EReal} (hbot : ∀ X, F X ≠ ⊥) :
    (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | F X - (l2Expectation P X : EReal) ≤ (c : EReal)}) ↔
      ∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | F X ≤ (c : EReal)} := by
  have hbot' : ∀ X, F X - (l2Expectation P X : EReal) ≠ ⊥ := fun X ↦ by
    rw [sub_eq_add_neg]; exact EReal.add_ne_bot_iff.mpr ⟨hbot X, by simp⟩
  rw [← isClosed_sublevel_add_l2Expectation_iff P hbot']
  simp_rw [add_comm (l2Expectation P _ : EReal), EReal.sub_add_cancel]

end L2ExpectationAndLSC

section RegularDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Regular risk measure `R : Lp ℝ 2 P → EReal` in the Rockafellar–Uryasev sense. -/
def IsRegularRiskMeasure (P : Measure Ω) [IsProbabilityMeasure P] (R : Lp ℝ 2 P → EReal) : Prop :=
  (∀ c : ℝ, R (Lp.const 2 P c) = (c : EReal)) ∧
    (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      R (t • X + (1 - t) • Y) ≤ (t : EReal) * R X + ((1 - t : ℝ) : EReal) * R Y) ∧
    (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | R X ≤ (c : EReal)}) ∧
    (∀ X : Lp ℝ 2 P, (∀ c : ℝ, X ≠ Lp.const 2 P c) → (l2Expectation P X : EReal) < R X)

theorem isRegularRiskMeasure_def (P : Measure Ω) [IsProbabilityMeasure P] (R : Lp ℝ 2 P → EReal) :
    IsRegularRiskMeasure P R = ((∀ c : ℝ, R (Lp.const 2 P c) = (c : EReal)) ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        R (t • X + (1 - t) • Y) ≤ (t : EReal) * R X + ((1 - t : ℝ) : EReal) * R Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | R X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, (∀ c : ℝ, X ≠ Lp.const 2 P c) → (l2Expectation P X : EReal) < R X)) := by
  rfl

@[simp, grind =]
theorem isRegularRiskMeasure_iff {P : Measure Ω} [IsProbabilityMeasure P] {R : Lp ℝ 2 P → EReal} :
    IsRegularRiskMeasure P R ↔ (∀ c : ℝ, R (Lp.const 2 P c) = (c : EReal)) ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        R (t • X + (1 - t) • Y) ≤ (t : EReal) * R X + ((1 - t : ℝ) : EReal) * R Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | R X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, (∀ c : ℝ, X ≠ Lp.const 2 P c) → (l2Expectation P X : EReal) < R X) := by
  rfl

/-- Regular deviation measure `D : Lp ℝ 2 P → EReal`. -/
def IsRegularDeviationMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Lp ℝ 2 P → EReal) : Prop :=
  (∀ c : ℝ, D (Lp.const 2 P c) = 0) ∧
    (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      D (t • X + (1 - t) • Y) ≤ (t : EReal) * D X + ((1 - t : ℝ) : EReal) * D Y) ∧
    (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | D X ≤ (c : EReal)}) ∧
    (∀ X : Lp ℝ 2 P, (∀ c : ℝ, X ≠ Lp.const 2 P c) → 0 < D X)

theorem isRegularDeviationMeasure_def (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Lp ℝ 2 P → EReal) :
    IsRegularDeviationMeasure P D = ((∀ c : ℝ, D (Lp.const 2 P c) = 0) ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        D (t • X + (1 - t) • Y) ≤ (t : EReal) * D X + ((1 - t : ℝ) : EReal) * D Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | D X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, (∀ c : ℝ, X ≠ Lp.const 2 P c) → 0 < D X)) := by rfl

@[simp, grind =]
theorem isRegularDeviationMeasure_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Lp ℝ 2 P → EReal} :
    IsRegularDeviationMeasure P D ↔ (∀ c : ℝ, D (Lp.const 2 P c) = 0) ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        D (t • X + (1 - t) • Y) ≤ (t : EReal) * D X + ((1 - t : ℝ) : EReal) * D Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | D X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, (∀ c : ℝ, X ≠ Lp.const 2 P c) → 0 < D X) := by rfl

/-- Regular regret measure `V : Lp ℝ 2 P → EReal`. -/
def IsRegularRegretMeasure (P : Measure Ω) (V : Lp ℝ 2 P → EReal) : Prop :=
  V 0 = 0 ∧
    (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      V (t • X + (1 - t) • Y) ≤ (t : EReal) * V X + ((1 - t : ℝ) : EReal) * V Y) ∧
    (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | V X ≤ (c : EReal)}) ∧
    (∀ X : Lp ℝ 2 P, X ≠ 0 → (l2Expectation P X : EReal) < V X)

theorem isRegularRegretMeasure_def (P : Measure Ω) (V : Lp ℝ 2 P → EReal) :
    IsRegularRegretMeasure P V = (V 0 = 0 ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        V (t • X + (1 - t) • Y) ≤ (t : EReal) * V X + ((1 - t : ℝ) : EReal) * V Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | V X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, X ≠ 0 → (l2Expectation P X : EReal) < V X)) := by rfl

@[simp, grind =]
theorem isRegularRegretMeasure_iff {P : Measure Ω} {V : Lp ℝ 2 P → EReal} :
    IsRegularRegretMeasure P V ↔ V 0 = 0 ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        V (t • X + (1 - t) • Y) ≤ (t : EReal) * V X + ((1 - t : ℝ) : EReal) * V Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | V X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, X ≠ 0 → (l2Expectation P X : EReal) < V X) := by rfl

/-- Regular error measure `E : Lp ℝ 2 P → EReal`. -/
def IsRegularErrorMeasure (P : Measure Ω) (E : Lp ℝ 2 P → EReal) : Prop :=
  E 0 = 0 ∧
    (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      E (t • X + (1 - t) • Y) ≤ (t : EReal) * E X + ((1 - t : ℝ) : EReal) * E Y) ∧
    (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | E X ≤ (c : EReal)}) ∧
    (∀ X : Lp ℝ 2 P, X ≠ 0 → 0 < E X)

theorem isRegularErrorMeasure_def (P : Measure Ω) (E : Lp ℝ 2 P → EReal) :
    IsRegularErrorMeasure P E = (E 0 = 0 ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        E (t • X + (1 - t) • Y) ≤ (t : EReal) * E X + ((1 - t : ℝ) : EReal) * E Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | E X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, X ≠ 0 → 0 < E X)) := by rfl

@[simp, grind =]
theorem isRegularErrorMeasure_iff {P : Measure Ω} {E : Lp ℝ 2 P → EReal} :
    IsRegularErrorMeasure P E ↔ E 0 = 0 ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        E (t • X + (1 - t) • Y) ≤ (t : EReal) * E X + ((1 - t : ℝ) : EReal) * E Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | E X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, X ≠ 0 → 0 < E X) := by rfl

/-- Positive homogeneity `F(t • X) = t * F(X)` for `t > 0` on `Lp ℝ 2 P → EReal`. -/
def IsPosHomogeneousLp {P : Measure Ω} (F : Lp ℝ 2 P → EReal) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ X : Lp ℝ 2 P, F (t • X) = (t : EReal) * F X

theorem isPosHomogeneousLp_def {P : Measure Ω} (F : Lp ℝ 2 P → EReal) :
    IsPosHomogeneousLp F =
      (∀ ⦃t : ℝ⦄, 0 < t → ∀ X : Lp ℝ 2 P, F (t • X) = (t : EReal) * F X) := by rfl

@[simp, grind =]
theorem isPosHomogeneousLp_iff {P : Measure Ω} {F : Lp ℝ 2 P → EReal} :
    IsPosHomogeneousLp F ↔ ∀ ⦃t : ℝ⦄, 0 < t → ∀ X : Lp ℝ 2 P, F (t • X) = (t : EReal) * F X := by
  rfl

/-- When `F 0 = 0`, positive homogeneity extends to all `t ≥ 0`. -/
theorem IsPosHomogeneousLp.apply_nonneg_of_map_zero {P : Measure Ω} {F : Lp ℝ 2 P → EReal}
    (hF : IsPosHomogeneousLp F) (h0 : F 0 = 0) {t : ℝ} (ht : 0 ≤ t) (X : Lp ℝ 2 P) :
    F (t • X) = (t : EReal) * F X := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [h0]
  · exact hF ht_pos X

/-- Almost-everywhere monotonicity on `Lp ℝ 2 P → EReal`, equivalent to `Monotone F`. -/
def IsMonotoneLp (P : Measure Ω) (F : Lp ℝ 2 P → EReal) : Prop :=
  ∀ ⦃X Y : Lp ℝ 2 P⦄, (X : Ω → ℝ) ≤ᵐ[P] (Y : Ω → ℝ) → F X ≤ F Y

theorem isMonotoneLp_def (P : Measure Ω) (F : Lp ℝ 2 P → EReal) :
    IsMonotoneLp P F = (∀ ⦃X Y : Lp ℝ 2 P⦄, (X : Ω → ℝ) ≤ᵐ[P] (Y : Ω → ℝ) → F X ≤ F Y) := by rfl

theorem isMonotoneLp_iff {P : Measure Ω} {F : Lp ℝ 2 P → EReal} :
    IsMonotoneLp P F ↔ ∀ ⦃X Y : Lp ℝ 2 P⦄, (X : Ω → ℝ) ≤ᵐ[P] (Y : Ω → ℝ) → F X ≤ F Y := by rfl

/-- Order monotonicity `Monotone F` on `Lp ℝ 2 P` coincides with a.e. monotonicity. -/
theorem monotone_lp_iff_ae {P : Measure Ω} {F : Lp ℝ 2 P → EReal} :
    Monotone F ↔ ∀ ⦃X Y : Lp ℝ 2 P⦄, (X : Ω → ℝ) ≤ᵐ[P] (Y : Ω → ℝ) → F X ≤ F Y :=
  ⟨fun hF X Y hXY ↦ hF ((Lp.coeFn_le X Y).mp hXY),
   fun hF X Y hXY ↦ hF ((Lp.coeFn_le X Y).mpr hXY)⟩

@[simp, grind =]
theorem isMonotoneLp_iff_monotone {P : Measure Ω} {F : Lp ℝ 2 P → EReal} :
    IsMonotoneLp P F ↔ Monotone F := monotone_lp_iff_ae.symm

end RegularDefs

section RegularProperties
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma lp_smul_nonpos {P : Measure Ω} {s : ℝ} (hs : 0 ≤ s) {Z : Lp ℝ 2 P} (hZ : Z ≤ 0) :
    s • Z ≤ 0 := by
  rw [← Lp.coeFn_le]
  filter_upwards [Lp.coeFn_smul s Z, (Lp.coeFn_le Z 0).mpr hZ, Lp.coeFn_zero ℝ 2 P] with ω h1 h2 h0
  rw [h1, Pi.smul_apply, smul_eq_mul, h0]; rw [h0] at h2
  exact mul_nonpos_of_nonneg_of_nonpos hs h2

private lemma le_of_convex_closed_recession {P : Measure Ω} {F : Lp ℝ 2 P → EReal}
    (hbot : ∀ X, F X ≠ ⊥)
    (hconv : ∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      F (t • X + (1 - t) • Y) ≤ (t : EReal) * F X + ((1 - t : ℝ) : EReal) * F Y)
    (hcl : ∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | F X ≤ (c : EReal)})
    (Y U : Lp ℝ 2 P) (hU : ∀ s : ℝ, 0 < s → F (s • U) ≤ 0) :
    F (Y + U) ≤ F Y := by
  by_cases htop : F Y = ⊤
  · rw [htop]; exact le_top
  lift F Y to ℝ using ⟨htop, hbot Y⟩ with r hr
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  have hrz : r < z := EReal.coe_lt_coe_iff.mp hz
  let t : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1t : Tendsto (fun n ↦ 1 - t n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub ht_lim
  have hseq : Tendsto (fun n ↦ (1 - t n) • (Y + U)) atTop (𝓝 (Y + U)) := by
    simpa [one_smul] using h1t.smul_const (Y + U)
  have hval : Tendsto (fun n ↦ (1 - t n) * r) atTop (𝓝 r) := by
    simpa [one_mul] using h1t.mul_const r
  refine (hcl z).mem_of_tendsto hseq ?_
  filter_upwards [hval.eventually (gt_mem_nhds hrz)] with n hn
  have htn_pos : 0 < t n := by positivity
  have htn_lt : t n < 1 := by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    dsimp [t]; linarith
  have hident : (1 - t n) • (Y + U) =
      (1 - t n) • Y + (1 - (1 - t n)) • (((1 - t n) / t n) • U) := by
    have hmul : (1 - (1 - t n)) * ((1 - t n) / t n) = 1 - t n := by
      have hne : t n ≠ 0 := htn_pos.ne'; ring_nf; field_simp [hne]
    rw [smul_smul, hmul, ← smul_add]
  change F ((1 - t n) • (Y + U)) ≤ (z : EReal)
  rw [hident]
  have hterm2 : ((1 - (1 - t n) : ℝ) : EReal) * F (((1 - t n) / t n) • U) ≤ 0 :=
    EReal.mul_nonpos_iff.mpr (.inl ⟨by simp [htn_pos.le], hU _ (div_pos (by linarith) htn_pos)⟩)
  calc
    F ((1 - t n) • Y + (1 - (1 - t n)) • (((1 - t n) / t n) • U))
        ≤ ((1 - t n : ℝ) : EReal) * F Y +
          ((1 - (1 - t n) : ℝ) : EReal) * F (((1 - t n) / t n) • U) :=
      hconv Y _ ⟨by linarith, by linarith⟩
    _ ≤ ((1 - t n : ℝ) : EReal) * (r : EReal) + 0 := by rw [← hr]; gcongr
    _ = (((1 - t n) * r : ℝ) : EReal) := by rw [add_zero, ← EReal.coe_mul]
    _ ≤ (z : EReal) := EReal.coe_le_coe_iff.mpr hn.le

variable {P : Measure Ω} [IsProbabilityMeasure P]

private lemma lp_const_smul (t c : ℝ) : t • Lp.const 2 P c = Lp.const 2 P (t * c) :=
  (Lp.constₗ 2 P ℝ).map_smul t c

private lemma lp_const_add (c₁ c₂ : ℝ) :
    Lp.const 2 P c₁ + Lp.const 2 P c₂ = Lp.const 2 P (c₁ + c₂) :=
  ((Lp.const 2 P).map_add c₁ c₂).symm

private lemma lp_const_sub (c₁ c₂ : ℝ) :
    Lp.const 2 P c₁ - Lp.const 2 P c₂ = Lp.const 2 P (c₁ - c₂) :=
  ((Lp.const 2 P).map_sub c₁ c₂).symm

private lemma lp_const_zero : Lp.const 2 P (0 : ℝ) = 0 := (Lp.const 2 P).map_zero

/-- Every regular risk measure dominates expectation everywhere on `Lp ℝ 2 P`. -/
theorem IsRegularRiskMeasure.l2Expectation_le {R : Lp ℝ 2 P → EReal}
    (hR : IsRegularRiskMeasure P R) (X : Lp ℝ 2 P) : (l2Expectation P X : EReal) ≤ R X := by
  by_cases hX : ∃ c : ℝ, X = Lp.const 2 P c
  · rcases hX with ⟨c, rfl⟩; rw [l2Expectation_const, hR.1 c]
  · push Not at hX; exact (hR.2.2.2 X hX).le

/-- Regular risk measures never take the value `⊥`. -/
theorem IsRegularRiskMeasure.ne_bot {R : Lp ℝ 2 P → EReal}
    (hR : IsRegularRiskMeasure P R) (X : Lp ℝ 2 P) : R X ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hR.l2Expectation_le X)

/-- Every regular risk measure is lower semicontinuous on `Lp ℝ 2 P`. -/
theorem IsRegularRiskMeasure.lowerSemicontinuous {R : Lp ℝ 2 P → EReal}
    (hR : IsRegularRiskMeasure P R) : LowerSemicontinuous R :=
  (lowerSemicontinuous_iff_isClosed_sublevel_ereal hR.ne_bot).mpr hR.2.2.1

/-- Every regular deviation measure is nonnegative everywhere on `Lp ℝ 2 P`. -/
theorem IsRegularDeviationMeasure.nonneg {D : Lp ℝ 2 P → EReal}
    (hD : IsRegularDeviationMeasure P D) (X : Lp ℝ 2 P) : 0 ≤ D X := by
  by_cases hX : ∃ c : ℝ, X = Lp.const 2 P c
  · rcases hX with ⟨c, rfl⟩; rw [hD.1 c]
  · push Not at hX; exact (hD.2.2.2 X hX).le

/-- Regular deviation measures never take the value `⊥`. -/
theorem IsRegularDeviationMeasure.ne_bot {D : Lp ℝ 2 P → EReal}
    (hD : IsRegularDeviationMeasure P D) (X : Lp ℝ 2 P) : D X ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (hD.nonneg X)

/-- Every regular deviation measure is lower semicontinuous on `Lp ℝ 2 P`. -/
theorem IsRegularDeviationMeasure.lowerSemicontinuous {D : Lp ℝ 2 P → EReal}
    (hD : IsRegularDeviationMeasure P D) : LowerSemicontinuous D :=
  (lowerSemicontinuous_iff_isClosed_sublevel_ereal hD.ne_bot).mpr hD.2.2.1

/-- Every regular regret measure dominates expectation everywhere on `Lp ℝ 2 P`. -/
theorem IsRegularRegretMeasure.l2Expectation_le {V : Lp ℝ 2 P → EReal}
    (hV : IsRegularRegretMeasure P V) (X : Lp ℝ 2 P) : (l2Expectation P X : EReal) ≤ V X := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [l2Expectation_zero, EReal.coe_zero, hV.1]
  · exact (hV.2.2.2 X hX).le

/-- Regular regret measures never take the value `⊥`. -/
theorem IsRegularRegretMeasure.ne_bot {V : Lp ℝ 2 P → EReal}
    (hV : IsRegularRegretMeasure P V) (X : Lp ℝ 2 P) : V X ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hV.l2Expectation_le X)

/-- Every regular regret measure is lower semicontinuous on `Lp ℝ 2 P`. -/
theorem IsRegularRegretMeasure.lowerSemicontinuous {V : Lp ℝ 2 P → EReal}
    (hV : IsRegularRegretMeasure P V) : LowerSemicontinuous V :=
  (lowerSemicontinuous_iff_isClosed_sublevel_ereal hV.ne_bot).mpr hV.2.2.1

section
omit [IsProbabilityMeasure P]

/-- Every regular error measure is nonnegative everywhere on `Lp ℝ 2 P`. -/
theorem IsRegularErrorMeasure.nonneg {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) (X : Lp ℝ 2 P) : 0 ≤ E X := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [hE.1]
  · exact (hE.2.2.2 X hX).le

/-- Regular error measures never take the value `⊥`. -/
theorem IsRegularErrorMeasure.ne_bot {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) (X : Lp ℝ 2 P) : E X ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (hE.nonneg X)

/-- Every regular error measure is lower semicontinuous on `Lp ℝ 2 P`. -/
theorem IsRegularErrorMeasure.lowerSemicontinuous {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) : LowerSemicontinuous E :=
  (lowerSemicontinuous_iff_isClosed_sublevel_ereal hE.ne_bot).mpr hE.2.2.1

end

/-- Every regular deviation measure is invariant under adding constants `Lp.const 2 P c`. -/
theorem IsRegularDeviationMeasure.add_const {D : Lp ℝ 2 P → EReal}
    (hD : IsRegularDeviationMeasure P D) (X : Lp ℝ 2 P) (c : ℝ) :
    D (X + Lp.const 2 P c) = D X := by
  have hle : ∀ (W : Lp ℝ 2 P) (d : ℝ), D (W + Lp.const 2 P d) ≤ D W := fun W d ↦
    le_of_convex_closed_recession hD.ne_bot hD.2.1 hD.2.2.1 W (Lp.const 2 P d) fun s _ ↦ by
      rw [lp_const_smul, hD.1]
  refine le_antisymm (hle X c) ?_
  calc
    D X = D ((X + Lp.const 2 P c) + Lp.const 2 P (-c)) := by
      rw [add_assoc, lp_const_add, add_neg_cancel, lp_const_zero, add_zero]
    _ ≤ D (X + Lp.const 2 P c) := hle (X + Lp.const 2 P c) (-c)

end RegularProperties

section QuadrangleDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Infimal risk projection `R(X) = ⨅ c : ℝ, (c + V(X - c))` generated from a regret measure `V`. -/
noncomputable def quadrangleRiskOfRegret (P : Measure Ω) [IsFiniteMeasure P]
    (V : Lp ℝ 2 P → EReal) (X : Lp ℝ 2 P) : EReal :=
  ⨅ c : ℝ, ((c : EReal) + V (X - Lp.const 2 P c))

theorem quadrangleRiskOfRegret_def (P : Measure Ω) [IsFiniteMeasure P] (V : Lp ℝ 2 P → EReal) :
    quadrangleRiskOfRegret P V = fun X ↦ ⨅ c : ℝ, ((c : EReal) + V (X - Lp.const 2 P c)) := by
  rfl

@[simp, grind =]
theorem quadrangleRiskOfRegret_apply (P : Measure Ω) [IsFiniteMeasure P] (V : Lp ℝ 2 P → EReal)
    (X : Lp ℝ 2 P) :
    quadrangleRiskOfRegret P V X = ⨅ c : ℝ, ((c : EReal) + V (X - Lp.const 2 P c)) := by rfl

/-- Infimal deviation projection `D(X) = ⨅ c : ℝ, E(X - c)` generated from an error measure `E`. -/
noncomputable def quadrangleDeviationOfError (P : Measure Ω) [IsFiniteMeasure P]
    (E : Lp ℝ 2 P → EReal) (X : Lp ℝ 2 P) : EReal :=
  ⨅ c : ℝ, E (X - Lp.const 2 P c)

theorem quadrangleDeviationOfError_def (P : Measure Ω) [IsFiniteMeasure P]
    (E : Lp ℝ 2 P → EReal) :
    quadrangleDeviationOfError P E = fun X ↦ ⨅ c : ℝ, E (X - Lp.const 2 P c) := by rfl

@[simp, grind =]
theorem quadrangleDeviationOfError_apply (P : Measure Ω) [IsFiniteMeasure P]
    (E : Lp ℝ 2 P → EReal) (X : Lp ℝ 2 P) :
    quadrangleDeviationOfError P E X = ⨅ c : ℝ, E (X - Lp.const 2 P c) := by rfl

/-- Statistic correspondence `S(X) = argmin_c E(X - c)` associated with an error measure `E`. -/
def quadrangleStatistic (P : Measure Ω) [IsFiniteMeasure P] (E : Lp ℝ 2 P → EReal)
    (X : Lp ℝ 2 P) : Set ℝ :=
  {c : ℝ | E (X - Lp.const 2 P c) = quadrangleDeviationOfError P E X}

theorem quadrangleStatistic_def (P : Measure Ω) [IsFiniteMeasure P] (E : Lp ℝ 2 P → EReal)
    (X : Lp ℝ 2 P) :
    quadrangleStatistic P E X =
      {c : ℝ | E (X - Lp.const 2 P c) = quadrangleDeviationOfError P E X} := by rfl

@[simp, grind =]
theorem mem_quadrangleStatistic_iff {P : Measure Ω} [IsFiniteMeasure P] {E : Lp ℝ 2 P → EReal}
    {X : Lp ℝ 2 P} {c : ℝ} :
    c ∈ quadrangleStatistic P E X ↔
      E (X - Lp.const 2 P c) = quadrangleDeviationOfError P E X := by rfl

/-- Regret-side statistic correspondence `S(X) = argmin_c (c + V(X - c))` associated with `V`. -/
def quadrangleRegretStatistic (P : Measure Ω) [IsFiniteMeasure P] (V : Lp ℝ 2 P → EReal)
    (X : Lp ℝ 2 P) : Set ℝ :=
  {c : ℝ | (c : EReal) + V (X - Lp.const 2 P c) = quadrangleRiskOfRegret P V X}

theorem quadrangleRegretStatistic_def (P : Measure Ω) [IsFiniteMeasure P] (V : Lp ℝ 2 P → EReal)
    (X : Lp ℝ 2 P) :
    quadrangleRegretStatistic P V X =
      {c : ℝ | (c : EReal) + V (X - Lp.const 2 P c) = quadrangleRiskOfRegret P V X} := by rfl

@[simp, grind =]
theorem mem_quadrangleRegretStatistic_iff {P : Measure Ω} [IsFiniteMeasure P]
    {V : Lp ℝ 2 P → EReal} {X : Lp ℝ 2 P} {c : ℝ} :
    c ∈ quadrangleRegretStatistic P V X ↔
      (c : EReal) + V (X - Lp.const 2 P c) = quadrangleRiskOfRegret P V X := by rfl

/-- Complete regular risk quadrangle `(R, D, V, E, S)` on `Lp ℝ 2 P`. -/
def IsRegularRiskQuadrangle (P : Measure Ω) [IsProbabilityMeasure P]
    (R D V E : Lp ℝ 2 P → EReal) (S : Lp ℝ 2 P → Set ℝ) : Prop :=
  IsRegularRiskMeasure P R ∧ IsRegularDeviationMeasure P D ∧
    IsRegularRegretMeasure P V ∧ IsRegularErrorMeasure P E ∧
    (∀ X, D X = quadrangleDeviationOfError P E X) ∧
    (∀ X, D X = R (X - Lp.const 2 P (l2Expectation P X))) ∧
    (∀ X, R X = quadrangleRiskOfRegret P V X) ∧
    (∀ X, R X = (l2Expectation P X : EReal) + D X) ∧
    (∀ X, E X = V X - (l2Expectation P X : EReal)) ∧
    (∀ X, V X = (l2Expectation P X : EReal) + E X) ∧
    (∀ X, S X = quadrangleStatistic P E X ∧ S X = quadrangleRegretStatistic P V X)

theorem isRegularRiskQuadrangle_def (P : Measure Ω) [IsProbabilityMeasure P]
    (R D V E : Lp ℝ 2 P → EReal) (S : Lp ℝ 2 P → Set ℝ) :
    IsRegularRiskQuadrangle P R D V E S =
      (IsRegularRiskMeasure P R ∧ IsRegularDeviationMeasure P D ∧
        IsRegularRegretMeasure P V ∧ IsRegularErrorMeasure P E ∧
        (∀ X, D X = quadrangleDeviationOfError P E X) ∧
        (∀ X, D X = R (X - Lp.const 2 P (l2Expectation P X))) ∧
        (∀ X, R X = quadrangleRiskOfRegret P V X) ∧
        (∀ X, R X = (l2Expectation P X : EReal) + D X) ∧
        (∀ X, E X = V X - (l2Expectation P X : EReal)) ∧
        (∀ X, V X = (l2Expectation P X : EReal) + E X) ∧
        (∀ X, S X = quadrangleStatistic P E X ∧ S X = quadrangleRegretStatistic P V X)) := by rfl

@[simp, grind =]
theorem isRegularRiskQuadrangle_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {R D V E : Lp ℝ 2 P → EReal} {S : Lp ℝ 2 P → Set ℝ} :
    IsRegularRiskQuadrangle P R D V E S ↔
      IsRegularRiskMeasure P R ∧ IsRegularDeviationMeasure P D ∧
        IsRegularRegretMeasure P V ∧ IsRegularErrorMeasure P E ∧
        (∀ X, D X = quadrangleDeviationOfError P E X) ∧
        (∀ X, D X = R (X - Lp.const 2 P (l2Expectation P X))) ∧
        (∀ X, R X = quadrangleRiskOfRegret P V X) ∧
        (∀ X, R X = (l2Expectation P X : EReal) + D X) ∧
        (∀ X, E X = V X - (l2Expectation P X : EReal)) ∧
        (∀ X, V X = (l2Expectation P X : EReal) + E X) ∧
        (∀ X, S X = quadrangleStatistic P E X ∧ S X = quadrangleRegretStatistic P V X) := by rfl

end QuadrangleDefs

section PartsAAndB
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private lemma ereal_add_sub_coe_add {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (x y : ℝ) :
    (a + b) - ((x + y : ℝ) : EReal) = (a - (x : EReal)) + (b - (y : EReal)) := by
  induction a using EReal.rec with
  | bot => exact absurd rfl ha
  | top =>
    have hb' : b - (y : EReal) ≠ ⊥ := by
      rw [sub_eq_add_neg, ← EReal.coe_neg]; exact EReal.add_ne_bot_iff.mpr ⟨hb, EReal.coe_ne_bot _⟩
    rw [EReal.top_add_of_ne_bot hb, sub_eq_add_neg (⊤ : EReal), ← EReal.coe_neg, EReal.top_add_coe,
      sub_eq_add_neg (⊤ : EReal), ← EReal.coe_neg, EReal.top_add_coe, EReal.top_add_of_ne_bot hb']
  | coe u =>
    induction b using EReal.rec with
    | bot => exact absurd rfl hb
    | top =>
      rw [EReal.coe_add_top, sub_eq_add_neg (⊤ : EReal), ← EReal.coe_neg, EReal.top_add_coe,
        sub_eq_add_neg (⊤ : EReal), ← EReal.coe_neg, EReal.top_add_coe, ← EReal.coe_sub,
        EReal.coe_add_top]
    | coe v => norm_cast; ring

private lemma convex_sub_l2Expectation (F : Lp ℝ 2 P → EReal) (hbot : ∀ X, F X ≠ ⊥)
    (hconv : ∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      F (t • X + (1 - t) • Y) ≤ (t : EReal) * F X + ((1 - t : ℝ) : EReal) * F Y)
    (X Y : Lp ℝ 2 P) {t : ℝ} (ht : t ∈ Icc 0 1) :
    F (t • X + (1 - t) • Y) - (l2Expectation P (t • X + (1 - t) • Y) : EReal) ≤
      (t : EReal) * (F X - (l2Expectation P X : EReal)) +
        ((1 - t : ℝ) : EReal) * (F Y - (l2Expectation P Y : EReal)) := by
  have ht0 : (0 : EReal) ≤ (t : EReal) := EReal.coe_nonneg.mpr ht.1
  have ht1 : (0 : EReal) ≤ ((1 - t : ℝ) : EReal) := EReal.coe_nonneg.mpr (sub_nonneg.mpr ht.2)
  rw [EReal.mul_sub_of_nonneg_of_ne_top ht0 (EReal.coe_ne_top _),
    EReal.mul_sub_of_nonneg_of_ne_top ht1 (EReal.coe_ne_top _),
    l2Expectation_add, l2Expectation_smul, l2Expectation_smul]
  have h1 : (t : EReal) * F X ≠ ⊥ :=
    (EReal.mul_ne_bot _ _).mpr ⟨.inl (EReal.coe_ne_bot _), .inr (hbot X),
      .inl (EReal.coe_ne_top _), .inl ht0⟩
  have h2 : ((1 - t : ℝ) : EReal) * F Y ≠ ⊥ :=
    (EReal.mul_ne_bot _ _).mpr ⟨.inl (EReal.coe_ne_bot _), .inr (hbot Y),
      .inl (EReal.coe_ne_top _), .inl ht1⟩
  calc
    F (t • X + (1 - t) • Y) - ((t * l2Expectation P X + (1 - t) * l2Expectation P Y : ℝ) : EReal)
        ≤ ((t : EReal) * F X + ((1 - t : ℝ) : EReal) * F Y) -
          ((t * l2Expectation P X + (1 - t) * l2Expectation P Y : ℝ) : EReal) :=
      (EReal.subRightCoeOrderIso _).monotone (hconv X Y ht)
    _ = ((t : EReal) * F X - (t : EReal) * (l2Expectation P X : EReal)) +
        (((1 - t : ℝ) : EReal) * F Y - ((1 - t : ℝ) : EReal) * (l2Expectation P Y : EReal)) := by
      rw [← EReal.coe_mul, ← EReal.coe_mul (1 - t), ereal_add_sub_coe_add h1 h2]

private lemma convex_add_l2Expectation (F : Lp ℝ 2 P → EReal)
    (hconv : ∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      F (t • X + (1 - t) • Y) ≤ (t : EReal) * F X + ((1 - t : ℝ) : EReal) * F Y)
    (X Y : Lp ℝ 2 P) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (l2Expectation P (t • X + (1 - t) • Y) : EReal) + F (t • X + (1 - t) • Y) ≤
      (t : EReal) * ((l2Expectation P X : EReal) + F X) +
        ((1 - t : ℝ) : EReal) * ((l2Expectation P Y : EReal) + F Y) := by
  have ht0 : (0 : EReal) ≤ (t : EReal) := EReal.coe_nonneg.mpr ht.1
  have ht1 : (0 : EReal) ≤ ((1 - t : ℝ) : EReal) := EReal.coe_nonneg.mpr (sub_nonneg.mpr ht.2)
  rw [EReal.left_distrib_of_nonneg_of_ne_top ht0 (EReal.coe_ne_top _),
    EReal.left_distrib_of_nonneg_of_ne_top ht1 (EReal.coe_ne_top _),
    l2Expectation_add, l2Expectation_smul, l2Expectation_smul]
  have hexp : ((t * l2Expectation P X + (1 - t) * l2Expectation P Y : ℝ) : EReal) =
      (t : EReal) * (l2Expectation P X : EReal) +
        ((1 - t : ℝ) : EReal) * (l2Expectation P Y : EReal) := by norm_cast
  calc
    ((t * l2Expectation P X + (1 - t) * l2Expectation P Y : ℝ) : EReal) + F (t • X + (1 - t) • Y)
        ≤ ((t * l2Expectation P X + (1 - t) * l2Expectation P Y : ℝ) : EReal) +
          ((t : EReal) * F X + ((1 - t : ℝ) : EReal) * F Y) :=
      (EReal.addLeftCoeOrderIso _).monotone (hconv X Y ht)
    _ = ((t : EReal) * (l2Expectation P X : EReal) + (t : EReal) * F X) +
        (((1 - t : ℝ) : EReal) * (l2Expectation P Y : EReal) +
          ((1 - t : ℝ) : EReal) * F Y) := by rw [hexp]; ac_rfl

omit [IsProbabilityMeasure P] in
private lemma monotone_of_convex_closed_nonpos {F : Lp ℝ 2 P → EReal} (hbot : ∀ X, F X ≠ ⊥)
    (hconv : ∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      F (t • X + (1 - t) • Y) ≤ (t : EReal) * F X + ((1 - t : ℝ) : EReal) * F Y)
    (hcl : ∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | F X ≤ (c : EReal)})
    (hneg : ∀ Z : Lp ℝ 2 P, Z ≤ 0 → F Z ≤ 0) : Monotone F := by
  intro X Y hXY
  have h := le_of_convex_closed_recession hbot hconv hcl Y (X - Y) fun s hs ↦
    hneg _ (lp_smul_nonpos hs.le (sub_nonpos.mpr hXY))
  rwa [add_sub_cancel] at h

/-- Quadrangle Theorem, Part (a) (deviation from risk): `D(X) = R(X) - E[X]` is a regular
deviation measure if and only if `R` is a regular risk measure. -/
theorem isRegularDeviationMeasure_sub_l2Expectation_iff {R : Lp ℝ 2 P → EReal} :
    IsRegularDeviationMeasure P (fun X ↦ R X - (l2Expectation P X : EReal)) ↔
      IsRegularRiskMeasure P R := by
  constructor
  · intro hD
    let D : Lp ℝ 2 P → EReal := fun X ↦ R X - (l2Expectation P X : EReal)
    have hD' : IsRegularDeviationMeasure P D := hD
    have hrec : ∀ X, R X = (l2Expectation P X : EReal) + D X := fun X ↦ by
      dsimp [D]; rw [add_comm, EReal.sub_add_cancel]
    refine ⟨fun c ↦ ?_, fun X Y t ht ↦ ?_, fun c ↦ ?_, fun X hX ↦ ?_⟩
    · rw [hrec, hD'.1 c, l2Expectation_const, add_zero]
    · rw [hrec (t • X + (1 - t) • Y), hrec X, hrec Y]
      exact convex_add_l2Expectation P D hD'.2.1 X Y ht
    · convert (isClosed_sublevel_add_l2Expectation_iff P hD'.ne_bot).mpr hD'.2.2.1 c using 1
      ext X; change R X ≤ (c : EReal) ↔ (l2Expectation P X : EReal) + D X ≤ (c : EReal)
      rw [hrec X]
    · rw [hrec X]
      exact (EReal.add_lt_add_left_coe (hD'.2.2.2 X hX) (l2Expectation P X)).trans_le'
        (by rw [add_zero])
  · intro hR
    refine ⟨fun c ↦ ?_, fun X Y t ht ↦ convex_sub_l2Expectation P R hR.ne_bot hR.2.1 X Y ht,
      (isClosed_sublevel_sub_l2Expectation_iff P hR.ne_bot).mpr hR.2.2.1, fun X hX ↦ ?_⟩
    · dsimp only
      rw [hR.1 c, l2Expectation_const, EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
    · dsimp only
      have hlt := EReal.add_lt_add_right_coe (hR.2.2.2 X hX) (-l2Expectation P X)
      rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero, EReal.coe_neg, ← sub_eq_add_neg] at hlt

/-- Quadrangle Theorem, Part (a) (risk from deviation): `R(X) = E[X] + D(X)` is a regular risk
measure if and only if `D` is a regular deviation measure. -/
theorem isRegularRiskMeasure_add_l2Expectation_iff {D : Lp ℝ 2 P → EReal} :
    IsRegularRiskMeasure P (fun X ↦ (l2Expectation P X : EReal) + D X) ↔
      IsRegularDeviationMeasure P D := by
  rw [← isRegularDeviationMeasure_sub_l2Expectation_iff P]; simp_rw [EReal.add_sub_cancel_left]

/-- Every regular risk measure is translation-equivariant: `R(X + c) = R(X) + c`. -/
theorem IsRegularRiskMeasure.add_const {R : Lp ℝ 2 P → EReal}
    (hR : IsRegularRiskMeasure P R) (X : Lp ℝ 2 P) (c : ℝ) :
    R (X + Lp.const 2 P c) = R X + (c : EReal) := by
  have hD := ((isRegularDeviationMeasure_sub_l2Expectation_iff P).mpr hR).add_const X c
  calc
    R (X + Lp.const 2 P c) =
        (R (X + Lp.const 2 P c) - (l2Expectation P (X + Lp.const 2 P c) : EReal)) +
          (l2Expectation P (X + Lp.const 2 P c) : EReal) := EReal.sub_add_cancel.symm
    _ = (R X - (l2Expectation P X : EReal)) + ((l2Expectation P X : EReal) + (c : EReal)) := by
      rw [hD, l2Expectation_add, l2Expectation_const, EReal.coe_add]
    _ = R X + (c : EReal) := by rw [← add_assoc, EReal.sub_add_cancel]

/-- Shifting by `l2Expectation P` preserves positive homogeneity. -/
theorem isPosHomogeneousLp_sub_l2Expectation_iff {F : Lp ℝ 2 P → EReal} :
    IsPosHomogeneousLp (fun X ↦ F X - (l2Expectation P X : EReal)) ↔ IsPosHomogeneousLp F := by
  constructor
  · intro h t ht X
    have h1 := h ht X; dsimp only at h1
    rw [EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht.le) (EReal.coe_ne_top _),
      l2Expectation_smul] at h1
    calc
      F (t • X) = (F (t • X) - ((t * l2Expectation P X : ℝ) : EReal)) +
          ((t * l2Expectation P X : ℝ) : EReal) := EReal.sub_add_cancel.symm
      _ = (t : EReal) * F X := by rw [h1, ← EReal.coe_mul, EReal.sub_add_cancel]
  · intro h t ht X; dsimp only
    rw [h ht X, l2Expectation_smul,
      EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht.le) (EReal.coe_ne_top _),
      EReal.coe_mul]

/-- Adding `(l2Expectation P X : EReal)` preserves positive homogeneity. -/
theorem isPosHomogeneousLp_add_l2Expectation_iff {F : Lp ℝ 2 P → EReal} :
    IsPosHomogeneousLp (fun X ↦ (l2Expectation P X : EReal) + F X) ↔ IsPosHomogeneousLp F := by
  rw [← isPosHomogeneousLp_sub_l2Expectation_iff P]; simp_rw [EReal.add_sub_cancel_left]

private lemma essSup_coe_ne_bot (X : Lp ℝ 2 P) :
    essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P ≠ ⊥ := by
  intro hbot
  have hae : ∀ᵐ ω ∂P, ((X : Ω → ℝ) ω : EReal) ≤ ⊥ := by
    filter_upwards [ae_le_essSup (f := fun ω ↦ ((X : Ω → ℝ) ω : EReal)) (μ := P)] with ω hω
    rwa [hbot] at hω
  rcases hae.exists with ⟨ω, hω⟩
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hω)

private lemma le_essSup_const_of_eq_coe {X : Lp ℝ 2 P} {c : ℝ}
    (hs : essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P = (c : EReal)) :
    X ≤ Lp.const 2 P c := by
  rw [← Lp.coeFn_le]
  filter_upwards [ae_le_essSup (f := fun ω ↦ ((X : Ω → ℝ) ω : EReal)) (μ := P),
    Lp.coeFn_const 2 P c] with ω hω hc
  rw [hs, EReal.coe_le_coe_iff] at hω; simpa [hc] using hω

/-- Quadrangle Theorem, Part (a) (monotonicity): a regular risk measure `R` is monotone iff
`R(X) - E[X] ≤ essSup X - E[X]` for all `X : Lp ℝ 2 P`. -/
theorem IsRegularRiskMeasure.monotone_iff_deviation_le_essSup_sub {R : Lp ℝ 2 P → EReal}
    (hR : IsRegularRiskMeasure P R) :
    Monotone R ↔ ∀ X : Lp ℝ 2 P, R X - (l2Expectation P X : EReal) ≤
      essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P - (l2Expectation P X : EReal) := by
  constructor
  · intro hmono X
    generalize hs : essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P = s
    induction s using EReal.rec with
    | bot => exact absurd hs (essSup_coe_ne_bot P X)
    | top => rw [sub_eq_add_neg (⊤ : EReal), ← EReal.coe_neg, EReal.top_add_coe]; exact le_top
    | coe c =>
      exact (EReal.subRightCoeOrderIso _).monotone
        ((hmono (le_essSup_const_of_eq_coe P hs)).trans_eq (hR.1 c))
  · intro hbound
    refine monotone_of_convex_closed_nonpos P hR.ne_bot hR.2.1 hR.2.2.1 fun Z hZ ↦ ?_
    have hRZ : R Z ≤ essSup (fun ω ↦ ((Z : Ω → ℝ) ω : EReal)) P :=
      (EReal.subRightCoeOrderIso (l2Expectation P Z)).le_iff_le.mp (hbound Z)
    refine hRZ.trans (essSup_le_of_ae_le 0 ?_)
    filter_upwards [(Lp.coeFn_le Z 0).mpr hZ, Lp.coeFn_zero ℝ 2 P] with ω hω h0
    rw [h0] at hω; exact EReal.coe_nonpos.mpr hω

/-- Quadrangle Theorem, Part (b) (error from regret): `E(X) = V(X) - E[X]` is a regular error
measure if and only if `V` is a regular regret measure. -/
theorem isRegularErrorMeasure_sub_l2Expectation_iff {V : Lp ℝ 2 P → EReal} :
    IsRegularErrorMeasure P (fun X ↦ V X - (l2Expectation P X : EReal)) ↔
      IsRegularRegretMeasure P V := by
  constructor
  · intro hE
    let E : Lp ℝ 2 P → EReal := fun X ↦ V X - (l2Expectation P X : EReal)
    have hE' : IsRegularErrorMeasure P E := hE
    have hrec : ∀ X, V X = (l2Expectation P X : EReal) + E X := fun X ↦ by
      dsimp [E]; rw [add_comm, EReal.sub_add_cancel]
    refine ⟨?_, fun X Y t ht ↦ ?_, fun c ↦ ?_, fun X hX ↦ ?_⟩
    · rw [hrec 0, hE'.1, l2Expectation_zero, EReal.coe_zero, add_zero]
    · rw [hrec (t • X + (1 - t) • Y), hrec X, hrec Y]
      exact convex_add_l2Expectation P E hE'.2.1 X Y ht
    · convert (isClosed_sublevel_add_l2Expectation_iff P hE'.ne_bot).mpr hE'.2.2.1 c using 1
      ext X; change V X ≤ (c : EReal) ↔ (l2Expectation P X : EReal) + E X ≤ (c : EReal)
      rw [hrec X]
    · rw [hrec X]
      exact (EReal.add_lt_add_left_coe (hE'.2.2.2 X hX) (l2Expectation P X)).trans_le'
        (by rw [add_zero])
  · intro hV
    refine ⟨?_, fun X Y t ht ↦ convex_sub_l2Expectation P V hV.ne_bot hV.2.1 X Y ht,
      (isClosed_sublevel_sub_l2Expectation_iff P hV.ne_bot).mpr hV.2.2.1, fun X hX ↦ ?_⟩
    · dsimp only; rw [hV.1, l2Expectation_zero, EReal.coe_zero, sub_zero]
    · dsimp only
      have hlt := EReal.add_lt_add_right_coe (hV.2.2.2 X hX) (-l2Expectation P X)
      rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero, EReal.coe_neg, ← sub_eq_add_neg] at hlt

/-- Quadrangle Theorem, Part (b) (regret from error): `V(X) = E[X] + E(X)` is a regular regret
measure if and only if `E` is a regular error measure. -/
theorem isRegularRegretMeasure_add_l2Expectation_iff {E : Lp ℝ 2 P → EReal} :
    IsRegularRegretMeasure P (fun X ↦ (l2Expectation P X : EReal) + E X) ↔
      IsRegularErrorMeasure P E := by
  rw [← isRegularErrorMeasure_sub_l2Expectation_iff P]; simp_rw [EReal.add_sub_cancel_left]

/-- Quadrangle Theorem, Part (b) (monotonicity): a regular regret measure `V` is monotone iff
`V(X) - E[X] ≤ |E[X]|` for every `X ≤ 0` in `Lp ℝ 2 P`. -/
theorem IsRegularRegretMeasure.monotone_iff_error_le_abs_l2Expectation {V : Lp ℝ 2 P → EReal}
    (hV : IsRegularRegretMeasure P V) :
    Monotone V ↔ ∀ X : Lp ℝ 2 P, X ≤ 0 →
      V X - (l2Expectation P X : EReal) ≤ ((|l2Expectation P X| : ℝ) : EReal) := by
  constructor
  · intro hmono X hX
    rw [abs_of_nonpos (l2Expectation_nonpos_of_nonpos P hX), EReal.coe_neg, ← zero_sub]
    exact (EReal.subRightCoeOrderIso _).monotone ((hmono hX).trans_eq hV.1)
  · intro hbound
    refine monotone_of_convex_closed_nonpos P hV.ne_bot hV.2.1 hV.2.2.1 fun Z hZ ↦ ?_
    have hb := hbound Z hZ
    rw [abs_of_nonpos (l2Expectation_nonpos_of_nonpos P hZ), EReal.coe_neg, ← zero_sub] at hb
    exact (EReal.subRightCoeOrderIso (l2Expectation P Z)).le_iff_le.mp hb

end PartsAAndB

end ProbabilityTheory
