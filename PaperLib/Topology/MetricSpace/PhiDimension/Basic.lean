module

public import PaperLib.Topology.MetricSpace.AlmostHomogeneous
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Assouad-like $\Phi$-Dimensions: Foundations

This module formalizes the `ℝ≥0`-indexed open-ball covering number adapter
(`Metric.openBallCoveringNumber`, factored onto `Metric.openCoveringNumber`), dimension functions
(`Metric.IsDimFunction`, `Metric.IsLargeDimFunction`, `Metric.IsSmallDimFunction`), upper and
lower $\Phi$-dimensions of sets (`Metric.upperPhiDimSet`, `Metric.lowerPhiDimSet`) and measures
(`Metric.upperPhiDimMeasure`, `Metric.lowerPhiDimMeasure`), support doubling
(`Metric.IsSupportDoubling`), and the associated quasi-Assouad and Assouad-type dimensions
(`Metric.quasiLowerDimSet`, `Metric.quasiAssouadDimMeasure`, `Metric.quasiLowerDimMeasure`,
`Metric.upperAssouadDimMeasure`, `Metric.lowerAssouadDimMeasure`).

## Main declarations

- `Metric.openBallCoveringNumber`, `Metric.openBallCoveringNumber_eq_openCoveringNumber`:
  `ℝ≥0`-indexed wrapper around `Metric.openCoveringNumber`, together with comparison inequalities to
  `Metric.externalCoveringNumber` and finite/union API.
- `Metric.IsDimFunction`, `Metric.IsLargeDimFunction`, `Metric.IsSmallDimFunction`: dimension
  functions and the large/small threshold dichotomy, with scale-factor characterizations
  `Metric.isLargeDimFunction_iff_exists_scale`, `Metric.isSmallDimFunction_iff_exists_scale` and
  concrete examples `Metric.isSmallDimFunction_zero`, `Metric.isLargeDimFunction_const`, and
  `Metric.isDimFunction_of_monotoneOn_bddAbove`.
- `Metric.HasUpperPhiDimSet`, `Metric.upperPhiDimSet`, `Metric.HasLowerPhiDimSet`,
  `Metric.lowerPhiDimSet`: upper and lower $\Phi$-dimensions of subsets in $[0, \infty]$.
- `Metric.HasUpperPhiDimMeasure`, `Metric.upperPhiDimMeasure`, `Metric.HasLowerPhiDimMeasure`,
  `Metric.lowerPhiDimMeasure`, `Metric.IsSupportDoubling`,
  `Metric.isSupportDoubling_of_isUnifLocDoublingMeasure`: upper and lower $\Phi$-dimensions of
  measures and local doubling on the measure support.
- `Metric.quasiLowerDimSet`, `Metric.quasiAssouadDimMeasure`, `Metric.quasiLowerDimMeasure`,
  `Metric.upperAssouadDimMeasure`, `Metric.lowerAssouadDimMeasure`: quasi-Assouad, quasi-lower,
  and Assouad-type measure dimensions.

## References

* Kathryn E. Hare, Franklin Mendivil, *The attainable almost sure large dimensions*,
  arXiv:2604.09899 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Open-Ball Covering Numbers -/

section OpenBallCoveringNumber

variable {X : Type*} [PseudoMetricSpace X]

/-- The open-ball $r$-covering number $\mathcal{N}_r(S) \in \mathbb{N} \cup \{\infty\}$ of a
subset $S \subseteq X$, factored onto `Metric.openCoveringNumber`. -/
@[expose]
noncomputable def openBallCoveringNumber (r : ℝ≥0) (S : Set X) : ℕ∞ :=
  openCoveringNumber S r

/-- Bridge relating `Metric.openBallCoveringNumber` to `Metric.openCoveringNumber`. -/
theorem openBallCoveringNumber_eq_openCoveringNumber (r : ℝ≥0) (S : Set X) :
    openBallCoveringNumber r S = openCoveringNumber S r :=
  rfl

/-- Definitional unfolding of `Metric.openBallCoveringNumber`. -/
theorem openBallCoveringNumber_def (r : ℝ≥0) (S : Set X) :
    openBallCoveringNumber r S = ⨅ (D : Set X) (_ : S ⊆ ⋃ x ∈ D, ball x r), D.encard :=
  openCoveringNumber_eq_iInf_encard S r

/-- Any open-ball $r$-cover $D$ of $S$ bounds `Metric.openBallCoveringNumber r S` by `D.encard`. -/
theorem openBallCoveringNumber_le_encard {r : ℝ≥0} {S D : Set X}
    (hD : S ⊆ ⋃ x ∈ D, ball x r) : openBallCoveringNumber r S ≤ D.encard :=
  openCoveringNumber_le_encard hD

/-- Since open balls are contained in closed balls of the same radius, the external covering number
is at most the open-ball covering number. -/
theorem externalCoveringNumber_le_openBallCoveringNumber (r : ℝ≥0) (S : Set X) :
    externalCoveringNumber r S ≤ openBallCoveringNumber r S := by
  rw [openBallCoveringNumber_def]
  refine le_iInf₂ fun D hD ↦ ?_
  have hcov : IsCover r S D := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro x hx
    rcases mem_iUnion₂.mp (hD hx) with ⟨y, hyD, hxy⟩
    exact mem_iUnion₂.mpr ⟨y, hyD, ball_subset_closedBall hxy⟩
  exact hcov.externalCoveringNumber_le_encard

/-- For $r > 0$, closed balls of radius $r / 2$ lie inside open balls of radius $r$, so
`openBallCoveringNumber r S ≤ externalCoveringNumber (r / 2) S`. -/
theorem openBallCoveringNumber_le_externalCoveringNumber_half {r : ℝ≥0} (hr : 0 < r) (S : Set X) :
    openBallCoveringNumber r S ≤ externalCoveringNumber (r / 2) S := by
  refine le_iInf₂ fun D hD ↦ ?_
  rw [isCover_iff_subset_iUnion_closedBall] at hD
  have hsub : S ⊆ ⋃ x ∈ D, ball x r := by
    intro z hz
    rcases mem_iUnion₂.mp (hD hz) with ⟨y, hyD, hzy⟩
    refine mem_iUnion₂.mpr ⟨y, hyD, ?_⟩
    exact closedBall_subset_ball (half_lt_self (NNReal.coe_pos.mpr hr)) hzy
  exact openBallCoveringNumber_le_encard hsub

/-- Subset monotonicity of `Metric.openBallCoveringNumber`. -/
@[gcongr]
theorem openBallCoveringNumber_mono_set {r : ℝ≥0} {A B : Set X} (hAB : A ⊆ B) :
    openBallCoveringNumber r A ≤ openBallCoveringNumber r B :=
  openCoveringNumber_mono_set hAB

/-- Antitonicity of `Metric.openBallCoveringNumber` in the radius. -/
theorem openBallCoveringNumber_anti {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂) (S : Set X) :
    openBallCoveringNumber r₂ S ≤ openBallCoveringNumber r₁ S :=
  openCoveringNumber_anti_radius (NNReal.coe_le_coe.mpr hr)

/-- The empty set has open-ball covering number $0$. -/
@[simp]
theorem openBallCoveringNumber_empty (r : ℝ≥0) :
    openBallCoveringNumber r (∅ : Set X) = 0 :=
  openCoveringNumber_empty r

/-- The open-ball covering number of $S$ is positive if and only if $S$ is nonempty. -/
theorem openBallCoveringNumber_pos_iff {r : ℝ≥0} {S : Set X} :
    0 < openBallCoveringNumber r S ↔ S.Nonempty :=
  openCoveringNumber_pos_iff

/-- For $r > 0$, `openBallCoveringNumber r S = 0` if and only if $S = \emptyset$. -/
theorem openBallCoveringNumber_eq_zero {r : ℝ≥0} {S : Set X} :
    openBallCoveringNumber r S = 0 ↔ S = ∅ :=
  openCoveringNumber_eq_zero

/-- For $r > 0$, covering $S$ by open $r$-balls centered at its own points gives
`openBallCoveringNumber r S ≤ S.encard`. -/
theorem openBallCoveringNumber_le_encard_self {r : ℝ≥0} (hr : 0 < r) (S : Set X) :
    openBallCoveringNumber r S ≤ S.encard :=
  openCoveringNumber_le_encard_self (NNReal.coe_pos.mpr hr) S

/-- For a finite set $S$ and $r > 0$, `openBallCoveringNumber r S` is at most the cardinality of
$S$. -/
theorem openBallCoveringNumber_le_card_of_finite {r : ℝ≥0} (hr : 0 < r) {S : Set X}
    (hS : S.Finite) : openBallCoveringNumber r S ≤ hS.toFinset.card :=
  openCoveringNumber_le_card_of_finite (NNReal.coe_pos.mpr hr) hS

/-- If `openBallCoveringNumber r S ≠ ⊤`, there exists a finite open-ball $r$-cover of $S$ achieving
the exact infimum. -/
theorem exists_set_encard_eq_openBallCoveringNumber {r : ℝ≥0} {S : Set X}
    (h : openBallCoveringNumber r S ≠ ⊤) :
    ∃ D : Set X, D.Finite ∧ (S ⊆ ⋃ x ∈ D, ball x r) ∧ D.encard = openBallCoveringNumber r S :=
  exists_set_encard_eq_openCoveringNumber h

/-- Finite subadditivity of `Metric.openBallCoveringNumber` under binary union. -/
theorem openBallCoveringNumber_union_le (r : ℝ≥0) (A B : Set X) :
    openBallCoveringNumber r (A ∪ B) ≤
      openBallCoveringNumber r A + openBallCoveringNumber r B :=
  openCoveringNumber_union_le A B r

/-- Finite subadditivity of `Metric.openBallCoveringNumber` over a `Finset`. -/
theorem openBallCoveringNumber_biUnion_le {ι : Type*} (r : ℝ≥0) (F : Finset ι)
    (S : ι → Set X) :
    openBallCoveringNumber r (⋃ i ∈ F, S i) ≤ ∑ i ∈ F, openBallCoveringNumber r (S i) :=
  openCoveringNumber_biUnion_le F S r

end OpenBallCoveringNumber

/-! ### Dimension Functions -/

section DimensionFunctions

/-- A map $\Phi : \mathbb{R} \to \mathbb{R}$ is a **dimension function** if it is nonnegative on
$(0, 1)$, the scale function $t \mapsto t^{1 + \Phi(t)}$ is monotone nondecreasing on $(0, 1)$ and
tends to $0$ as $t \to 0^+$, and $t \mapsto t^{1 + \Phi(t)}$ is doubling near $0$. -/
@[expose]
def IsDimFunction (Φ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Φ t) ∧
    MonotoneOn (fun t ↦ t ^ (1 + Φ t)) (Ioo 0 1) ∧
    Tendsto (fun t ↦ t ^ (1 + Φ t)) (𝓝[>] 0) (𝓝 0) ∧
    ∃ T > 0, ∃ C > 0, ∀ t, 0 < t → t < T → 2 * t < 1 →
      (2 * t) ^ (1 + Φ (2 * t)) ≤ C * t ^ (1 + Φ t)

/-- Definitional unfolding of `Metric.IsDimFunction`. -/
theorem isDimFunction_def (Φ : ℝ → ℝ) :
    IsDimFunction Φ =
      ((∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Φ t) ∧
        MonotoneOn (fun t ↦ t ^ (1 + Φ t)) (Ioo 0 1) ∧
        Tendsto (fun t ↦ t ^ (1 + Φ t)) (𝓝[>] 0) (𝓝 0) ∧
        ∃ T > 0, ∃ C > 0, ∀ t, 0 < t → t < T → 2 * t < 1 →
          (2 * t) ^ (1 + Φ (2 * t)) ≤ C * t ^ (1 + Φ t)) :=
  rfl

/-- Logical characterization of `Metric.IsDimFunction`. -/
@[simp, grind =]
theorem isDimFunction_iff (Φ : ℝ → ℝ) :
    IsDimFunction Φ ↔
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Φ t) ∧
        MonotoneOn (fun t ↦ t ^ (1 + Φ t)) (Ioo 0 1) ∧
        Tendsto (fun t ↦ t ^ (1 + Φ t)) (𝓝[>] 0) (𝓝 0) ∧
        ∃ T > 0, ∃ C > 0, ∀ t, 0 < t → t < T → 2 * t < 1 →
          (2 * t) ^ (1 + Φ (2 * t)) ≤ C * t ^ (1 + Φ t) :=
  Iff.rfl

/-- A dimension function is nonnegative on $(0, 1)$. -/
theorem IsDimFunction.nonneg {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ Φ t :=
  hΦ.1 t ht

/-- For a dimension function $\Phi$, $t \mapsto t^{1 + \Phi(t)}$ is monotone on $(0, 1)$. -/
theorem IsDimFunction.monotoneOn {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) :
    MonotoneOn (fun t ↦ t ^ (1 + Φ t)) (Ioo 0 1) :=
  hΦ.2.1

/-- For a dimension function $\Phi$, $t^{1 + \Phi(t)} \to 0$ as $t \to 0^+$. -/
theorem IsDimFunction.tendsto_zero {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) :
    Tendsto (fun t ↦ t ^ (1 + Φ t)) (𝓝[>] 0) (𝓝 0) :=
  hΦ.2.2.1

/-- For a dimension function $\Phi$, $t \mapsto t^{1 + \Phi(t)}$ is doubling near $0$. -/
theorem IsDimFunction.exists_doubling {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) :
    ∃ T > 0, ∃ C > 0, ∀ t, 0 < t → t < T → 2 * t < 1 →
      (2 * t) ^ (1 + Φ (2 * t)) ≤ C * t ^ (1 + Φ t) :=
  hΦ.2.2.2

/-- For a dimension function $\Phi$ and $t \in (0, 1)$, $t^{1 + \Phi(t)} \le t$. -/
theorem IsDimFunction.rpow_le_self {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : t ^ (1 + Φ t) ≤ t :=
  (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
    (le_add_of_nonneg_right (hΦ.nonneg ht))).trans_eq (Real.rpow_one t)

/-- A dimension function $\Phi$ is **large** if
$\Phi(t) \cdot |\log t| / \log |\log t| \to \infty$ as $t \to 0^+$. -/
@[expose]
def IsLargeDimFunction (Φ : ℝ → ℝ) : Prop :=
  IsDimFunction Φ ∧
    Tendsto (fun t ↦ Φ t * |Real.log t| / Real.log |Real.log t|) (𝓝[>] 0) atTop

/-- Definitional unfolding of `Metric.IsLargeDimFunction`. -/
theorem isLargeDimFunction_def (Φ : ℝ → ℝ) :
    IsLargeDimFunction Φ =
      (IsDimFunction Φ ∧
        Tendsto (fun t ↦ Φ t * |Real.log t| / Real.log |Real.log t|) (𝓝[>] 0) atTop) :=
  rfl

/-- Logical characterization of `Metric.IsLargeDimFunction`. -/
@[simp, grind =]
theorem isLargeDimFunction_iff (Φ : ℝ → ℝ) :
    IsLargeDimFunction Φ ↔
      IsDimFunction Φ ∧
        Tendsto (fun t ↦ Φ t * |Real.log t| / Real.log |Real.log t|) (𝓝[>] 0) atTop :=
  Iff.rfl

/-- A dimension function $\Phi$ is **small** if
$\Phi(t) \cdot |\log t| / \log |\log t| \to 0$ as $t \to 0^+$. -/
@[expose]
def IsSmallDimFunction (Φ : ℝ → ℝ) : Prop :=
  IsDimFunction Φ ∧
    Tendsto (fun t ↦ Φ t * |Real.log t| / Real.log |Real.log t|) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `Metric.IsSmallDimFunction`. -/
theorem isSmallDimFunction_def (Φ : ℝ → ℝ) :
    IsSmallDimFunction Φ =
      (IsDimFunction Φ ∧
        Tendsto (fun t ↦ Φ t * |Real.log t| / Real.log |Real.log t|) (𝓝[>] 0) (𝓝 0)) :=
  rfl

/-- Logical characterization of `Metric.IsSmallDimFunction`. -/
@[simp, grind =]
theorem isSmallDimFunction_iff (Φ : ℝ → ℝ) :
    IsSmallDimFunction Φ ↔
      IsDimFunction Φ ∧
        Tendsto (fun t ↦ Φ t * |Real.log t| / Real.log |Real.log t|) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- As $t \to 0^+$, $|\log t| \to \infty$. -/
private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ |Real.log t|) (𝓝[>] 0) atTop := by
  have hneg : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [abs_of_neg (Real.log_neg ht.1 ht.2)]

/-- Eventually as $t \to 0^+$, both $|\log t| > 0$ and $\log |\log t| > 0$. -/
private lemma eventually_abs_log_and_log_abs_log_pos :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < |Real.log t| ∧ 0 < Real.log |Real.log t| := by
  filter_upwards [tendsto_abs_log_nhdsGT_zero.eventually (eventually_gt_atTop (1 : ℝ))] with t ht
  exact ⟨zero_lt_one.trans ht, Real.log_pos ht⟩

/-- Scale-factor characterization of large dimension functions: $\Phi$ is a large dimension
function if and only if $\Phi$ is a dimension function and eventually near $0^+$ admits the form
$\Phi(t) = H(t) \cdot \log |\log t| / |\log t|$ with $H(t) \to \infty$. -/
theorem isLargeDimFunction_iff_exists_scale {Φ : ℝ → ℝ} :
    IsLargeDimFunction Φ ↔
      IsDimFunction Φ ∧
        ∃ H : ℝ → ℝ, Tendsto H (𝓝[>] 0) atTop ∧
          ∀ᶠ t in 𝓝[>] (0 : ℝ), Φ t = H t * (Real.log |Real.log t| / |Real.log t|) := by
  constructor
  · rintro ⟨hΦ, hlim⟩
    refine ⟨hΦ, fun t ↦ Φ t * |Real.log t| / Real.log |Real.log t|, hlim, ?_⟩
    filter_upwards [eventually_abs_log_and_log_abs_log_pos] with t ⟨h1, h2⟩
    field_simp [h1.ne', h2.ne']
  · rintro ⟨hΦ, H, hH, heq⟩
    refine ⟨hΦ, hH.congr' ?_⟩
    filter_upwards [eventually_abs_log_and_log_abs_log_pos, heq] with t ⟨h1, h2⟩ ht
    rw [ht]
    field_simp [h1.ne', h2.ne']

/-- Scale-factor characterization of small dimension functions: $\Phi$ is a small dimension
function if and only if $\Phi$ is a dimension function and eventually near $0^+$ admits the form
$\Phi(t) = H(t) \cdot \log |\log t| / |\log t|$ with $H(t) \to 0$. -/
theorem isSmallDimFunction_iff_exists_scale {Φ : ℝ → ℝ} :
    IsSmallDimFunction Φ ↔
      IsDimFunction Φ ∧
        ∃ H : ℝ → ℝ, Tendsto H (𝓝[>] 0) (𝓝 0) ∧
          ∀ᶠ t in 𝓝[>] (0 : ℝ), Φ t = H t * (Real.log |Real.log t| / |Real.log t|) := by
  constructor
  · rintro ⟨hΦ, hlim⟩
    refine ⟨hΦ, fun t ↦ Φ t * |Real.log t| / Real.log |Real.log t|, hlim, ?_⟩
    filter_upwards [eventually_abs_log_and_log_abs_log_pos] with t ⟨h1, h2⟩
    field_simp [h1.ne', h2.ne']
  · rintro ⟨hΦ, H, hH, heq⟩
    refine ⟨hΦ, hH.congr' ?_⟩
    filter_upwards [eventually_abs_log_and_log_abs_log_pos, heq] with t ⟨h1, h2⟩ ht
    rw [ht]
    field_simp [h1.ne', h2.ne']

/-- Any map $\Phi : \mathbb{R} \to \mathbb{R}$ that is nonnegative on $(0, 1)$ satisfies
$t^{1 + \Phi(t)} \to 0$ as $t \to 0^+$. -/
theorem tendsto_rpow_one_add_zero {Φ : ℝ → ℝ} (hΦ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Φ t) :
    Tendsto (fun t ↦ t ^ (1 + Φ t)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Real.rpow_pos_of_pos ht _).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
      (le_add_of_nonneg_right (hΦ t ht))).trans_eq (Real.rpow_one t)

/-- If $\Phi$ is nonnegative, monotone nondecreasing, and bounded above on $(0, 1)$, and
$t \mapsto t^{1 + \Phi(t)}$ is monotone nondecreasing on $(0, 1)$, then $\Phi$ is a dimension
function. -/
theorem isDimFunction_of_monotoneOn_bddAbove {Φ : ℝ → ℝ}
    (hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Φ t)
    (hpow : MonotoneOn (fun t ↦ t ^ (1 + Φ t)) (Ioo 0 1))
    (hmono : MonotoneOn Φ (Ioo 0 1))
    (hbdd : BddAbove (Φ '' Ioo 0 1)) : IsDimFunction Φ := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨hnonneg, hpow, tendsto_rpow_one_add_zero hnonneg, 1 / 2, by norm_num,
    (2 : ℝ) ^ (1 + max M 0), Real.rpow_pos_of_pos zero_lt_two _, fun t ht0 _ h2t1 ↦ ?_⟩
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, by linarith⟩
  have h2t_mem : 2 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, h2t1⟩
  have hΦ_le : Φ t ≤ Φ (2 * t) := hmono ht_mem h2t_mem (by linarith)
  have hΦ_M : Φ (2 * t) ≤ max M 0 := (hM (mem_image_of_mem Φ h2t_mem)).trans (le_max_left M 0)
  calc
    (2 * t) ^ (1 + Φ (2 * t))
        = (2 : ℝ) ^ (1 + Φ (2 * t)) * t ^ (1 + Φ (2 * t)) :=
          Real.mul_rpow zero_le_two ht0.le
    _ ≤ (2 : ℝ) ^ (1 + max M 0) * t ^ (1 + Φ t) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
            (Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) (by linarith))
            (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg zero_le_two _)

/-- The identically zero function $\Phi \equiv 0$ is a small dimension function. -/
theorem isSmallDimFunction_zero : IsSmallDimFunction (fun _ ↦ 0) := by
  refine ⟨⟨fun _ _ ↦ le_rfl, ?_, ?_, 1, zero_lt_one, 2, zero_lt_two, fun t ht0 _ _ ↦ ?_⟩, ?_⟩
  · intro a _ b _ hab
    simpa only [add_zero, Real.rpow_one] using hab
  · exact tendsto_rpow_one_add_zero fun _ _ ↦ le_rfl
  · simp only [add_zero, Real.rpow_one, le_refl]
  · simp

/-- Every positive constant function $\Phi \equiv c$ ($c > 0$) is a large dimension function. -/
theorem isLargeDimFunction_const {c : ℝ} (hc : 0 < c) : IsLargeDimFunction (fun _ ↦ c) := by
  have h1c : 0 < 1 + c := by linarith
  refine ⟨⟨fun _ _ ↦ hc.le, ?_, ?_, 1, zero_lt_one, (2 : ℝ) ^ (1 + c),
    Real.rpow_pos_of_pos zero_lt_two _, fun t ht0 _ _ ↦ ?_⟩, ?_⟩
  · intro a ha b _ hab
    exact Real.rpow_le_rpow ha.1.le hab h1c.le
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 + c)) 0 :=
      (Real.continuous_rpow_const h1c.le).continuousAt
    simpa only [Real.zero_rpow h1c.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · rw [Real.mul_rpow zero_le_two ht0.le]
  · have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        exact div_pos (Real.log_pos hu) (zero_lt_one.trans hu)
    have hdiv_log : Tendsto (fun u : ℝ ↦ u / Real.log u) atTop atTop := by
      refine (tendsto_inv_nhdsGT_zero.comp hlog_div).congr fun u ↦ ?_
      simp [inv_div]
    have hcomp : Tendsto (fun t : ℝ ↦ |Real.log t| / Real.log |Real.log t|) (𝓝[>] 0) atTop :=
      hdiv_log.comp tendsto_abs_log_nhdsGT_zero
    exact (Tendsto.const_mul_atTop hc hcomp).congr fun t ↦ by ring

end DimensionFunctions

/-! ### Upper and Lower $\Phi$-Dimensions of Sets -/

section SetPhiDimension

variable {X : Type*} [PseudoMetricSpace X]

/-- Upper $\Phi$-dimension exponent predicate for a subset $E \subseteq X$: there exist
$C_1, C_2 > 0$ such that for all $z \in E$ and all $r, R > 0$ with $r \le R^{1 + \Phi(R)}$ and
$R < \min(C_1, 1)$, $\mathcal{N}_r(E \cap B(z, R)) \le C_2 (R / r)^d$ in $[0, \infty]$. -/
@[expose]
def HasUpperPhiDimSet (Φ : ℝ → ℝ) (d : ℝ≥0) (E : Set X) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃z : X⦄, z ∈ E → ∀ ⦃r R : ℝ≥0⦄,
    0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
      (openBallCoveringNumber r (E ∩ ball z R) : ℝ≥0∞) ≤
        ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ)

/-- The upper $\Phi$-dimension $\overline{\dim}_{\Phi}(E) \in [0, \infty]$ of a subset
$E \subseteq X$. -/
@[expose]
noncomputable def upperPhiDimSet (Φ : ℝ → ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : HasUpperPhiDimSet Φ d E), (d : ℝ≥0∞)

/-- Lower $\Phi$-dimension exponent predicate for a subset $E \subseteq X$: $E$ is nonempty and
there exist $C_1, C_2 > 0$ such that for all $z \in E$ and all $r, R > 0$ with
$r \le R^{1 + \Phi(R)}$ and $R < \min(C_1, 1)$,
$C_2 (R / r)^d \le \mathcal{N}_r(E \cap B(z, R))$ in $[0, \infty]$. -/
@[expose]
def HasLowerPhiDimSet (Φ : ℝ → ℝ) (d : ℝ≥0) (E : Set X) : Prop :=
  E.Nonempty ∧ ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃z : X⦄, z ∈ E → ∀ ⦃r R : ℝ≥0⦄,
    0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
      ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) ≤
        (openBallCoveringNumber r (E ∩ ball z R) : ℝ≥0∞)

/-- The lower $\Phi$-dimension $\underline{\dim}_{\Phi}(E) \in [0, \infty]$ of a subset
$E \subseteq X$. -/
@[expose]
noncomputable def lowerPhiDimSet (Φ : ℝ → ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨆ (d : ℝ≥0) (_ : HasLowerPhiDimSet Φ d E), (d : ℝ≥0∞)

/-- The quasi-lower dimension $\dim_{\mathrm{qL}}(E) = \inf_{\theta \in (0, 1)}
\underline{\dim}_{1/\theta - 1}(E)$ of a subset $E \subseteq X$. -/
@[expose]
noncomputable def quasiLowerDimSet (E : Set X) : ℝ≥0∞ :=
  ⨅ θ ∈ Ioo (0 : ℝ) 1, lowerPhiDimSet (fun _ ↦ 1 / θ - 1) E

section SetBasicAPI

variable {Φ : ℝ → ℝ} {d : ℝ≥0} {E F : Set X}

/-- Definitional unfolding of `Metric.HasUpperPhiDimSet`. -/
theorem hasUpperPhiDimSet_def :
    HasUpperPhiDimSet Φ d E =
      (∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃z : X⦄, z ∈ E → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
          (openBallCoveringNumber r (E ∩ ball z R) : ℝ≥0∞) ≤
            ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ)) :=
  rfl

/-- Logical characterization of `Metric.HasUpperPhiDimSet`. -/
@[simp, grind =]
theorem hasUpperPhiDimSet_iff :
    HasUpperPhiDimSet Φ d E ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃z : X⦄, z ∈ E → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
          (openBallCoveringNumber r (E ∩ ball z R) : ℝ≥0∞) ≤
            ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.upperPhiDimSet`. -/
theorem upperPhiDimSet_def (Φ : ℝ → ℝ) (E : Set X) :
    upperPhiDimSet Φ E = ⨅ (d : ℝ≥0) (_ : HasUpperPhiDimSet Φ d E), (d : ℝ≥0∞) :=
  rfl

/-- If `HasUpperPhiDimSet Φ d E`, then `upperPhiDimSet Φ E ≤ d`. -/
theorem upperPhiDimSet_le_of_hasUpperPhiDimSet (h : HasUpperPhiDimSet Φ d E) :
    upperPhiDimSet Φ E ≤ d :=
  iInf₂_le d h

/-- Characterization of lower bounds on `Metric.upperPhiDimSet`. -/
theorem le_upperPhiDimSet_iff {t : ℝ≥0∞} :
    t ≤ upperPhiDimSet Φ E ↔ ∀ d : ℝ≥0, HasUpperPhiDimSet Φ d E → t ≤ d :=
  le_iInf₂_iff

/-- If `upperPhiDimSet Φ E < t`, there exists `d : ℝ≥0` with `d < t` satisfying
`HasUpperPhiDimSet Φ d E`. -/
theorem exists_hasUpperPhiDimSet_of_upperPhiDimSet_lt {t : ℝ≥0∞}
    (ht : upperPhiDimSet Φ E < t) :
    ∃ d : ℝ≥0, (d : ℝ≥0∞) < t ∧ HasUpperPhiDimSet Φ d E := by
  simp only [upperPhiDimSet, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨d, hd, hdt⟩
  exact ⟨d, hdt, hd⟩

/-- Subset monotonicity of `Metric.HasUpperPhiDimSet`. -/
theorem HasUpperPhiDimSet.mono_set (h : HasUpperPhiDimSet Φ d F) (hEF : E ⊆ F) :
    HasUpperPhiDimSet Φ d E := by
  rcases h with ⟨C₁, hC₁, C₂, hC₂, h⟩
  exact ⟨C₁, hC₁, C₂, hC₂, fun z hz r R hr hR hrR hRC ↦
    (ENat.toENNReal_mono (openBallCoveringNumber_mono_set (inter_subset_inter_left _ hEF))).trans
      (h (hEF hz) hr hR hrR hRC)⟩

/-- Subset monotonicity of `Metric.upperPhiDimSet`. -/
@[gcongr]
theorem upperPhiDimSet_mono (Φ : ℝ → ℝ) (hEF : E ⊆ F) :
    upperPhiDimSet Φ E ≤ upperPhiDimSet Φ F :=
  le_iInf₂ fun _ hd ↦ upperPhiDimSet_le_of_hasUpperPhiDimSet (hd.mono_set hEF)

/-- Every finite subset has upper $\Phi$-dimension $0$. -/
theorem upperPhiDimSet_eq_zero_of_finite (hE : E.Finite) (Φ : ℝ → ℝ) :
    upperPhiDimSet Φ E = 0 := by
  refine le_antisymm ?_ zero_le
  suffices h0 : HasUpperPhiDimSet Φ 0 E by
    simpa only [ENNReal.coe_zero] using upperPhiDimSet_le_of_hasUpperPhiDimSet h0
  refine ⟨1, zero_lt_one, (hE.toFinset.card : ℝ) + 1, by positivity,
    fun z _ r R hr _ _ _ ↦ ?_⟩
  have hcov : openBallCoveringNumber r (E ∩ ball z R) ≤ hE.toFinset.card :=
    (openBallCoveringNumber_mono_set inter_subset_left).trans
      (openBallCoveringNumber_le_card_of_finite hr hE)
  have h1 : (openBallCoveringNumber r (E ∩ ball z R) : ℝ≥0∞) ≤ (hE.toFinset.card : ℝ≥0∞) := by
    simpa using ENat.toENNReal_mono hcov
  have h2 : (hE.toFinset.card : ℝ≥0∞) ≤ ENNReal.ofReal ((hE.toFinset.card : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  simpa only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one] using h1.trans h2

/-- The empty set has upper $\Phi$-dimension $0$. -/
@[simp]
theorem upperPhiDimSet_empty (Φ : ℝ → ℝ) : upperPhiDimSet Φ (∅ : Set X) = 0 :=
  upperPhiDimSet_eq_zero_of_finite finite_empty Φ

/-- Every singleton has upper $\Phi$-dimension $0$. -/
@[simp]
theorem upperPhiDimSet_singleton (Φ : ℝ → ℝ) (x : X) : upperPhiDimSet Φ ({x} : Set X) = 0 :=
  upperPhiDimSet_eq_zero_of_finite (finite_singleton x) Φ

/-- Definitional unfolding of `Metric.HasLowerPhiDimSet`. -/
theorem hasLowerPhiDimSet_def :
    HasLowerPhiDimSet Φ d E =
      (E.Nonempty ∧ ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃z : X⦄, z ∈ E → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
          ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) ≤
            (openBallCoveringNumber r (E ∩ ball z R) : ℝ≥0∞)) :=
  rfl

/-- Logical characterization of `Metric.HasLowerPhiDimSet`. -/
@[simp, grind =]
theorem hasLowerPhiDimSet_iff :
    HasLowerPhiDimSet Φ d E ↔
      E.Nonempty ∧ ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃z : X⦄, z ∈ E → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
          ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) ≤
            (openBallCoveringNumber r (E ∩ ball z R) : ℝ≥0∞) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.lowerPhiDimSet`. -/
theorem lowerPhiDimSet_def (Φ : ℝ → ℝ) (E : Set X) :
    lowerPhiDimSet Φ E = ⨆ (d : ℝ≥0) (_ : HasLowerPhiDimSet Φ d E), (d : ℝ≥0∞) :=
  rfl

/-- If `HasLowerPhiDimSet Φ d E`, then `d ≤ lowerPhiDimSet Φ E`. -/
theorem le_lowerPhiDimSet_of_hasLowerPhiDimSet (h : HasLowerPhiDimSet Φ d E) :
    (d : ℝ≥0∞) ≤ lowerPhiDimSet Φ E :=
  le_iSup₂ (f := fun (d : ℝ≥0) (_ : HasLowerPhiDimSet Φ d E) ↦ (d : ℝ≥0∞)) d h

/-- Characterization of upper bounds on `Metric.lowerPhiDimSet`. -/
theorem lowerPhiDimSet_le_iff {t : ℝ≥0∞} :
    lowerPhiDimSet Φ E ≤ t ↔ ∀ d : ℝ≥0, HasLowerPhiDimSet Φ d E → (d : ℝ≥0∞) ≤ t :=
  iSup₂_le_iff

/-- If `t < lowerPhiDimSet Φ E`, there exists `d : ℝ≥0` with `t < d` satisfying
`HasLowerPhiDimSet Φ d E`. -/
theorem exists_hasLowerPhiDimSet_of_lt_lowerPhiDimSet {t : ℝ≥0∞}
    (ht : t < lowerPhiDimSet Φ E) :
    ∃ d : ℝ≥0, t < (d : ℝ≥0∞) ∧ HasLowerPhiDimSet Φ d E := by
  simp only [lowerPhiDimSet, lt_iSup_iff, exists_prop] at ht
  rcases ht with ⟨d, hd, htd⟩
  exact ⟨d, htd, hd⟩

/-- The empty set has lower $\Phi$-dimension $0$. -/
@[simp]
theorem lowerPhiDimSet_empty (Φ : ℝ → ℝ) : lowerPhiDimSet Φ (∅ : Set X) = 0 := by
  simp [lowerPhiDimSet, HasLowerPhiDimSet]

/-- Definitional unfolding of `Metric.quasiLowerDimSet`. -/
theorem quasiLowerDimSet_def (E : Set X) :
    quasiLowerDimSet E = ⨅ θ ∈ Ioo (0 : ℝ) 1, lowerPhiDimSet (fun _ ↦ 1 / θ - 1) E :=
  rfl

/-- For every $\theta \in (0, 1)$,
$\dim_{\mathrm{qL}}(E) \le \underline{\dim}_{1/\theta - 1}(E)$. -/
theorem quasiLowerDimSet_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (E : Set X) :
    quasiLowerDimSet E ≤ lowerPhiDimSet (fun _ ↦ 1 / θ - 1) E :=
  iInf₂_le θ hθ

/-- Characterization of lower bounds on `Metric.quasiLowerDimSet`. -/
theorem le_quasiLowerDimSet_iff {t : ℝ≥0∞} :
    t ≤ quasiLowerDimSet E ↔ ∀ θ ∈ Ioo (0 : ℝ) 1, t ≤ lowerPhiDimSet (fun _ ↦ 1 / θ - 1) E :=
  le_iInf₂_iff

end SetBasicAPI

end SetPhiDimension

/-! ### Upper and Lower $\Phi$-Dimensions of Measures -/

section MeasurePhiDimension

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Upper $\Phi$-dimension exponent predicate for a measure $\mu$: there exist $C_1, C_2 > 0$ such
that for all $x \in \mathrm{supp} \mu$ and all $r, R > 0$ with $r \le R^{1 + \Phi(R)}$ and
$R < \min(C_1, 1)$, $\mu(B(x, R)) \le C_2 (R / r)^d \mu(B(x, r))$. -/
@[expose]
def HasUpperPhiDimMeasure (Φ : ℝ → ℝ) (d : ℝ≥0) (μ : Measure X) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r R : ℝ≥0⦄,
    0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
      μ (ball x R) ≤ ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) * μ (ball x r)

/-- The upper $\Phi$-dimension $\overline{\dim}_{\Phi}(\mu) \in [0, \infty]$ of a measure $\mu$. -/
@[expose]
noncomputable def upperPhiDimMeasure (Φ : ℝ → ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : HasUpperPhiDimMeasure Φ d μ), (d : ℝ≥0∞)

/-- Lower $\Phi$-dimension exponent predicate for a measure $\mu$: $\mathrm{supp} \mu$ is
nonempty and there exist $C_1, C_2 > 0$ such that for all $x \in \mathrm{supp} \mu$ and all
$r, R > 0$ with $r \le R^{1 + \Phi(R)}$ and $R < \min(C_1, 1)$,
$C_2 (R / r)^d \mu(B(x, r)) \le \mu(B(x, R))$. -/
@[expose]
def HasLowerPhiDimMeasure (Φ : ℝ → ℝ) (d : ℝ≥0) (μ : Measure X) : Prop :=
  μ.support.Nonempty ∧ ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r R : ℝ≥0⦄,
    0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
      ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) * μ (ball x r) ≤ μ (ball x R)

/-- The lower $\Phi$-dimension $\underline{\dim}_{\Phi}(\mu) \in [0, \infty]$ of a measure $\mu$. -/
@[expose]
noncomputable def lowerPhiDimMeasure (Φ : ℝ → ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (d : ℝ≥0) (_ : HasLowerPhiDimMeasure Φ d μ), (d : ℝ≥0∞)

/-- A measure $\mu$ is locally doubling on its support if there exist $D > 0$ and $r_0 > 0$ such
that $\mu(B(x, 2 r)) \le D \cdot \mu(B(x, r))$ for all $x \in \mathrm{supp} \mu$ and all
$r \in (0, r_0)$. -/
@[expose]
def IsSupportDoubling (μ : Measure X) : Prop :=
  ∃ D > 0, ∃ r₀ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ →
    μ (ball x (2 * r)) ≤ ENNReal.ofReal D * μ (ball x r)

/-- The quasi-Assouad dimension $\dim_{\mathrm{qA}}(\mu) = \sup_{\theta \in (0, 1)}
\overline{\dim}_{1/\theta - 1}(\mu)$ of a measure $\mu$. -/
@[expose]
noncomputable def quasiAssouadDimMeasure (μ : Measure X) : ℝ≥0∞ :=
  ⨆ θ ∈ Ioo (0 : ℝ) 1, upperPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ

/-- The quasi-lower dimension $\dim_{\mathrm{qL}}(\mu) = \inf_{\theta \in (0, 1)}
\underline{\dim}_{1/\theta - 1}(\mu)$ of a measure $\mu$. -/
@[expose]
noncomputable def quasiLowerDimMeasure (μ : Measure X) : ℝ≥0∞ :=
  ⨅ θ ∈ Ioo (0 : ℝ) 1, lowerPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ

/-- The upper Assouad (upper regularity) dimension $\dim_{\mathrm{A}}(\mu) =
\overline{\dim}_0(\mu)$ of a measure $\mu$. -/
@[expose]
noncomputable def upperAssouadDimMeasure (μ : Measure X) : ℝ≥0∞ :=
  upperPhiDimMeasure (fun _ ↦ 0) μ

/-- The lower Assouad (lower regularity) dimension $\dim_{\mathrm{L}}(\mu) =
\underline{\dim}_0(\mu)$ of a measure $\mu$. -/
@[expose]
noncomputable def lowerAssouadDimMeasure (μ : Measure X) : ℝ≥0∞ :=
  lowerPhiDimMeasure (fun _ ↦ 0) μ

section MeasureBasicAPI

variable {Φ : ℝ → ℝ} {d : ℝ≥0} {μ : Measure X}

/-- Definitional unfolding of `Metric.HasUpperPhiDimMeasure`. -/
theorem hasUpperPhiDimMeasure_def :
    HasUpperPhiDimMeasure Φ d μ =
      (∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
          μ (ball x R) ≤ ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) * μ (ball x r)) :=
  rfl

/-- Logical characterization of `Metric.HasUpperPhiDimMeasure`. -/
@[simp, grind =]
theorem hasUpperPhiDimMeasure_iff :
    HasUpperPhiDimMeasure Φ d μ ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
          μ (ball x R) ≤ ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) * μ (ball x r) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.upperPhiDimMeasure`. -/
theorem upperPhiDimMeasure_def (Φ : ℝ → ℝ) (μ : Measure X) :
    upperPhiDimMeasure Φ μ = ⨅ (d : ℝ≥0) (_ : HasUpperPhiDimMeasure Φ d μ), (d : ℝ≥0∞) :=
  rfl

/-- If `HasUpperPhiDimMeasure Φ d μ`, then `upperPhiDimMeasure Φ μ ≤ d`. -/
theorem upperPhiDimMeasure_le_of_hasUpperPhiDimMeasure (h : HasUpperPhiDimMeasure Φ d μ) :
    upperPhiDimMeasure Φ μ ≤ d :=
  iInf₂_le d h

/-- Characterization of lower bounds on `Metric.upperPhiDimMeasure`. -/
theorem le_upperPhiDimMeasure_iff {t : ℝ≥0∞} :
    t ≤ upperPhiDimMeasure Φ μ ↔ ∀ d : ℝ≥0, HasUpperPhiDimMeasure Φ d μ → t ≤ d :=
  le_iInf₂_iff

/-- If `upperPhiDimMeasure Φ μ < t`, there exists `d : ℝ≥0` with `d < t` satisfying
`HasUpperPhiDimMeasure Φ d μ`. -/
theorem exists_hasUpperPhiDimMeasure_of_upperPhiDimMeasure_lt {t : ℝ≥0∞}
    (ht : upperPhiDimMeasure Φ μ < t) :
    ∃ d : ℝ≥0, (d : ℝ≥0∞) < t ∧ HasUpperPhiDimMeasure Φ d μ := by
  simp only [upperPhiDimMeasure, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨d, hd, hdt⟩
  exact ⟨d, hdt, hd⟩

/-- Definitional unfolding of `Metric.HasLowerPhiDimMeasure`. -/
theorem hasLowerPhiDimMeasure_def :
    HasLowerPhiDimMeasure Φ d μ =
      (μ.support.Nonempty ∧ ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
          ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) * μ (ball x r) ≤ μ (ball x R)) :=
  rfl

/-- Logical characterization of `Metric.HasLowerPhiDimMeasure`. -/
@[simp, grind =]
theorem hasLowerPhiDimMeasure_iff :
    HasLowerPhiDimMeasure Φ d μ ↔
      μ.support.Nonempty ∧ ∃ C₁ > 0, ∃ C₂ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r R : ℝ≥0⦄,
        0 < r → 0 < R → (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) → (R : ℝ) < min C₁ 1 →
          ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) * μ (ball x r) ≤ μ (ball x R) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.lowerPhiDimMeasure`. -/
theorem lowerPhiDimMeasure_def (Φ : ℝ → ℝ) (μ : Measure X) :
    lowerPhiDimMeasure Φ μ = ⨆ (d : ℝ≥0) (_ : HasLowerPhiDimMeasure Φ d μ), (d : ℝ≥0∞) :=
  rfl

/-- If `HasLowerPhiDimMeasure Φ d μ`, then `d ≤ lowerPhiDimMeasure Φ μ`. -/
theorem le_lowerPhiDimMeasure_of_hasLowerPhiDimMeasure (h : HasLowerPhiDimMeasure Φ d μ) :
    (d : ℝ≥0∞) ≤ lowerPhiDimMeasure Φ μ :=
  le_iSup₂ (f := fun (d : ℝ≥0) (_ : HasLowerPhiDimMeasure Φ d μ) ↦ (d : ℝ≥0∞)) d h

/-- Characterization of upper bounds on `Metric.lowerPhiDimMeasure`. -/
theorem lowerPhiDimMeasure_le_iff {t : ℝ≥0∞} :
    lowerPhiDimMeasure Φ μ ≤ t ↔ ∀ d : ℝ≥0, HasLowerPhiDimMeasure Φ d μ → (d : ℝ≥0∞) ≤ t :=
  iSup₂_le_iff

/-- If `t < lowerPhiDimMeasure Φ μ`, there exists `d : ℝ≥0` with `t < d` satisfying
`HasLowerPhiDimMeasure Φ d μ`. -/
theorem exists_hasLowerPhiDimMeasure_of_lt_lowerPhiDimMeasure {t : ℝ≥0∞}
    (ht : t < lowerPhiDimMeasure Φ μ) :
    ∃ d : ℝ≥0, t < (d : ℝ≥0∞) ∧ HasLowerPhiDimMeasure Φ d μ := by
  simp only [lowerPhiDimMeasure, lt_iSup_iff, exists_prop] at ht
  rcases ht with ⟨d, hd, htd⟩
  exact ⟨d, htd, hd⟩

/-- Definitional unfolding of `Metric.IsSupportDoubling`. -/
theorem isSupportDoubling_def (μ : Measure X) :
    IsSupportDoubling μ =
      (∃ D > 0, ∃ r₀ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ →
        μ (ball x (2 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :=
  rfl

/-- Logical characterization of `Metric.IsSupportDoubling`. -/
@[simp, grind =]
theorem isSupportDoubling_iff (μ : Measure X) :
    IsSupportDoubling μ ↔
      ∃ D > 0, ∃ r₀ > 0, ∀ ⦃x : X⦄, x ∈ μ.support → ∀ ⦃r : ℝ⦄, 0 < r → r < r₀ →
        μ (ball x (2 * r)) ≤ ENNReal.ofReal D * μ (ball x r) :=
  Iff.rfl

/-- Every uniformly locally doubling measure is locally doubling on its support. -/
theorem isSupportDoubling_of_isUnifLocDoublingMeasure (μ : Measure X)
    [IsUnifLocDoublingMeasure μ] : IsSupportDoubling μ := by
  refine ⟨(IsUnifLocDoublingMeasure.scalingConstantOf μ 4 : ℝ),
    zero_lt_one.trans_le (by exact_mod_cast IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ 4),
    IsUnifLocDoublingMeasure.scalingScaleOf μ 4,
    IsUnifLocDoublingMeasure.scalingScaleOf_pos μ 4,
    fun x _ r hr0 hrr₀ ↦ ?_⟩
  have h1 : μ (ball x (2 * r)) ≤ μ (closedBall x (4 * (r / 2))) :=
    measure_mono <| by
      simpa only [show (4 : ℝ) * (r / 2) = 2 * r by ring] using ball_subset_closedBall
  have h2 : μ (closedBall x (4 * (r / 2))) ≤
      (IsUnifLocDoublingMeasure.scalingConstantOf μ 4 : ℝ≥0∞) * μ (closedBall x (r / 2)) :=
    IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul μ
      ⟨by norm_num, le_rfl⟩ (by linarith)
  have h3 : μ (closedBall x (r / 2)) ≤ μ (ball x r) :=
    measure_mono (closedBall_subset_ball (half_lt_self hr0))
  rw [ENNReal.ofReal_coe_nnreal]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 zero_le))

/-- Definitional unfolding of `Metric.quasiAssouadDimMeasure`. -/
theorem quasiAssouadDimMeasure_def (μ : Measure X) :
    quasiAssouadDimMeasure μ = ⨆ θ ∈ Ioo (0 : ℝ) 1, upperPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ :=
  rfl

/-- For every $\theta \in (0, 1)$, $\overline{\dim}_{1/\theta - 1}(\mu) \le
\dim_{\mathrm{qA}}(\mu)$. -/
theorem le_quasiAssouadDimMeasure {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (μ : Measure X) :
    upperPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ ≤ quasiAssouadDimMeasure μ :=
  le_iSup₂ (f := fun (θ : ℝ) (_ : θ ∈ Ioo (0 : ℝ) 1) ↦ upperPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ)
    θ hθ

/-- Characterization of upper bounds on `Metric.quasiAssouadDimMeasure`. -/
theorem quasiAssouadDimMeasure_le_iff {t : ℝ≥0∞} :
    quasiAssouadDimMeasure μ ≤ t ↔
      ∀ θ ∈ Ioo (0 : ℝ) 1, upperPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ ≤ t :=
  iSup₂_le_iff

/-- Definitional unfolding of `Metric.quasiLowerDimMeasure`. -/
theorem quasiLowerDimMeasure_def (μ : Measure X) :
    quasiLowerDimMeasure μ = ⨅ θ ∈ Ioo (0 : ℝ) 1, lowerPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ :=
  rfl

/-- For every $\theta \in (0, 1)$, $\dim_{\mathrm{qL}}(\mu) \le
\underline{\dim}_{1/\theta - 1}(\mu)$. -/
theorem quasiLowerDimMeasure_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (μ : Measure X) :
    quasiLowerDimMeasure μ ≤ lowerPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ :=
  iInf₂_le θ hθ

/-- Characterization of lower bounds on `Metric.quasiLowerDimMeasure`. -/
theorem le_quasiLowerDimMeasure_iff {t : ℝ≥0∞} :
    t ≤ quasiLowerDimMeasure μ ↔
      ∀ θ ∈ Ioo (0 : ℝ) 1, t ≤ lowerPhiDimMeasure (fun _ ↦ 1 / θ - 1) μ :=
  le_iInf₂_iff

/-- Definitional unfolding of `Metric.upperAssouadDimMeasure`. -/
theorem upperAssouadDimMeasure_def (μ : Measure X) :
    upperAssouadDimMeasure μ = upperPhiDimMeasure (fun _ ↦ 0) μ :=
  rfl

/-- Definitional unfolding of `Metric.lowerAssouadDimMeasure`. -/
theorem lowerAssouadDimMeasure_def (μ : Measure X) :
    lowerAssouadDimMeasure μ = lowerPhiDimMeasure (fun _ ↦ 0) μ :=
  rfl

end MeasureBasicAPI

end MeasurePhiDimension

end Metric
