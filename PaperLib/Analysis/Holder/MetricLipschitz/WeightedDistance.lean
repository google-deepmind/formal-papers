module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ConstantSpeed

/-!
# Weighted Distances, Curve Integrals, and Local Lipschitz Integration

Continuous positive weights, rectifiable curve integrals via natural arclength parameterization,
the induced weighted path distance on metric spaces, the fundamental upper-gradient integration
theorem for `TauCeti.localLipschitzConstant`, and the Fréchet derivative norm identity for
`TauCeti.localLipschitzConstant`.

All results in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Metric.IsWeight`: continuous strictly positive weight predicates on topological spaces.
- `PaperLib.Metric.IsRectifiableCurveJoining`: continuous curves on $[0, 1]$ with bounded total
  variation joining two points.
- `PaperLib.Metric.curveWeightIntegral`: weighted curve integral $\int_\gamma w\,ds$ along the
  natural arclength parameterization on $[0, 1]$.
- `PaperLib.Metric.weightedDist`: weighted path distance $d_w(x, y)$ infimizing
  `PaperLib.Metric.curveWeightIntegral` over rectifiable joining curves.

## Main results

- `PaperLib.Metric.isWeight_boundaryDist_subtype`: boundary-distance weight on open proper subsets.
- `PaperLib.Metric.IsRectifiableCurveJoining.const`,
  `PaperLib.Metric.IsRectifiableCurveJoining.symm`,
  `PaperLib.Metric.IsRectifiableCurveJoining.trans`,
  `PaperLib.Metric.isRectifiableCurveJoining_subtype_iff`: rectifiable joining curve constructors
  and subtype characterization.
- `PaperLib.Metric.curveWeightIntegral_nonneg`, `PaperLib.Metric.curveWeightIntegral_const_mul`,
  `PaperLib.Metric.curveWeightIntegral_mono`, `PaperLib.Metric.curveWeightIntegral_one`,
  `PaperLib.Metric.curveWeightIntegral_const_curve`,
  `PaperLib.Metric.curveWeightIntegral_comp_of_monotoneOn`,
  `PaperLib.Metric.curveWeightIntegral_symm`, `PaperLib.Metric.curveWeightIntegral_concat`,
  `PaperLib.Metric.curveWeightIntegral_eq_mul_integral_of_hasConstantSpeedOnWith`,
  `PaperLib.Metric.curveWeightIntegral_eq_integral_of_arclength`,
  `PaperLib.Metric.curveWeightIntegral_comp_mul_of_hasUnitSpeedOn`,
  `PaperLib.Metric.curveWeightIntegral_comp_subtype`: weighted arclength curve integral calculus.
- `PaperLib.Metric.weightedDist_nonneg`, `PaperLib.Metric.weightedDist_le_curveWeightIntegral`,
  `PaperLib.Metric.le_weightedDist`, `PaperLib.Metric.weightedDist_self`,
  `PaperLib.Metric.weightedDist_comm`, `PaperLib.Metric.weightedDist_triangle`,
  `PaperLib.Metric.weightedDist_mono`, `PaperLib.Metric.weightedDist_const_mul`,
  `PaperLib.Metric.dist_le_weightedDist_one`: weighted path distance and its properties.
- `PaperLib.Metric.dist_le_mul_curveWeightIntegral_of_localLipschitzConstant_le`,
  `PaperLib.Metric.dist_le_mul_weightedDist_of_localLipschitzConstant_le`: upper-gradient
  integration bounds for `TauCeti.localLipschitzConstant`.
- `PaperLib.Metric.localLipschitzConstant_eq_enorm_fderiv`,
  `PaperLib.Metric.localLipschitzConstant_eq_enorm_fderiv'`,
  `PaperLib.Metric.toReal_localLipschitzConstant_eq_norm_fderiv`,
  `PaperLib.Metric.localLipschitzConstant_subtype_of_isOpen`,
  `PaperLib.Metric.localLipschitzConstant_subtype_eq_enorm_fderiv`: Fréchet derivative norm
  identities for `TauCeti.localLipschitzConstant`.
- `PaperLib.Metric.isWeight_boundaryDist_Ioi_zero`,
  `PaperLib.Metric.curveWeightIntegral_lineMap_real`, `PaperLib.Metric.weightedDist_one_real`,
  `PaperLib.Metric.weightedDist_sq_add_one_zero_one`,
  `PaperLib.Metric.localLipschitzConstant_sq_real`,
  `PaperLib.Metric.localLipschitzConstant_subtype_sq_Ioi`: concrete nontrivial witnesses on
  $\mathbb{R}$.

## References

- J. Heinonen, *Lectures on Analysis on Metric Spaces*, Universitext, Springer, New York, 2001,
  doi:10.1007/978-1-4613-0131-8.
- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001,
  doi:10.1090/gsm/033.
- J. Heinonen, P. Koskela, N. Shanmugalingam, and J. T. Tyson, *Sobolev Spaces on Metric Measure
  Spaces*, New Mathematical Monographs **27**, Cambridge University Press, 2015,
  doi:10.1017/cbo9781316135914.
* Marijan Marković, *The distance function and Lipschitz classes of mappings between metric
  spaces*, arXiv:2507.14508 (2025) (source licensed under CC BY 4.0).
-/
namespace PaperLib.Metric

public section

open Filter MeasureTheory Set Topology
open _root_.Metric (boundaryDist boundaryDist_pos_of_isOpen continuous_boundaryDist)
open scoped ENNReal NNReal Pointwise

/-! ### Continuous positive weights -/

section Weights

variable {X : Type*} [TopologicalSpace X]

/-- A function $w : X \to \mathbb{R}$ is a **weight** if it is continuous and strictly positive. -/
@[expose] def IsWeight (w : X → ℝ) : Prop :=
  Continuous w ∧ ∀ x, 0 < w x

/-- Definitional unfolding of `PaperLib.Metric.IsWeight`. -/
lemma isWeight_def (w : X → ℝ) : IsWeight w = (Continuous w ∧ ∀ x, 0 < w x) := by rfl

/-- Characterization of `PaperLib.Metric.IsWeight`. -/
@[grind =]
lemma isWeight_iff {w : X → ℝ} : IsWeight w ↔ Continuous w ∧ ∀ x, 0 < w x := Iff.rfl

/-- Every weight is continuous. -/
lemma IsWeight.continuous {w : X → ℝ} (hw : IsWeight w) : Continuous w := hw.1

/-- Every weight is strictly positive at every point. -/
lemma IsWeight.pos {w : X → ℝ} (hw : IsWeight w) (x : X) : 0 < w x := hw.2 x

/-- Every weight is nonnegative at every point. -/
lemma IsWeight.nonneg {w : X → ℝ} (hw : IsWeight w) (x : X) : 0 ≤ w x := (hw.pos x).le

/-- Every weight is nonzero at every point. -/
lemma IsWeight.ne_zero {w : X → ℝ} (hw : IsWeight w) (x : X) : w x ≠ 0 := (hw.pos x).ne'

/-- Multiplying a weight by a strictly positive constant yields a weight. -/
lemma IsWeight.const_mul {w : X → ℝ} (hw : IsWeight w) {c : ℝ} (hc : 0 < c) :
    IsWeight (fun x ↦ c * w x) :=
  ⟨continuous_const.mul hw.continuous, fun x ↦ mul_pos hc (hw.pos x)⟩

/-- Raising a weight to any real power $p \in \mathbb{R}$ yields a weight. -/
lemma IsWeight.rpow {w : X → ℝ} (hw : IsWeight w) (p : ℝ) : IsWeight (fun x ↦ (w x) ^ p) :=
  ⟨hw.continuous.rpow_const fun x ↦ Or.inl (hw.ne_zero x),
    fun x ↦ Real.rpow_pos_of_pos (hw.pos x) p⟩

/-- Taking the pointwise reciprocal of a weight yields a weight. -/
lemma IsWeight.inv {w : X → ℝ} (hw : IsWeight w) : IsWeight (fun x ↦ (w x)⁻¹) :=
  ⟨hw.continuous.inv₀ hw.ne_zero, fun x ↦ inv_pos.mpr (hw.pos x)⟩

/-- On an open set $s$ with nonempty complement $s^c$, `Metric.boundaryDist s` restricted to `s`
is a weight. -/
theorem isWeight_boundaryDist_subtype {Y : Type*} [PseudoMetricSpace Y] {s : Set Y}
    (hs : IsOpen s) (hne : sᶜ.Nonempty) : IsWeight (fun x : s ↦ boundaryDist s x.val) :=
  ⟨(continuous_boundaryDist s).comp continuous_subtypeVal,
    fun x ↦ boundaryDist_pos_of_isOpen hs hne x.property⟩

end Weights

/-! ### Rectifiable joining curves -/

section RectifiableCurves

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve $\gamma : \mathbb{R} \to X$ is a **rectifiable curve joining $x$ to $y$** if it
continuously joins $x$ to $y$ on $[0, 1]$ and has bounded total variation on $[0, 1]$. -/
def IsRectifiableCurveJoining (γ : ℝ → X) (x y : X) : Prop :=
  TauCeti.IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1)

/-- Definitional unfolding of `PaperLib.Metric.IsRectifiableCurveJoining`. -/
lemma isRectifiableCurveJoining_def (γ : ℝ → X) (x y : X) :
    IsRectifiableCurveJoining γ x y =
      (TauCeti.IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1)) := by rfl

/-- Characterization of `PaperLib.Metric.IsRectifiableCurveJoining`. -/
@[grind =]
lemma isRectifiableCurveJoining_iff {γ : ℝ → X} {x y : X} :
    IsRectifiableCurveJoining γ x y ↔
      TauCeti.IsCurveJoining γ x y ∧ BoundedVariationOn γ (Icc 0 1) := Iff.rfl

/-- A rectifiable curve joining $x$ to $y$ is a continuous curve joining $x$ to $y$. -/
lemma IsRectifiableCurveJoining.isCurveJoining {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveJoining γ x y) : TauCeti.IsCurveJoining γ x y := h.1

/-- A rectifiable curve joining $x$ to $y$ has bounded variation on $[0, 1]$. -/
lemma IsRectifiableCurveJoining.boundedVariationOn {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveJoining γ x y) : BoundedVariationOn γ (Icc 0 1) := h.2

/-- A rectifiable curve joining $x$ to $y$ is continuous on $[0, 1]$. -/
lemma IsRectifiableCurveJoining.continuousOn {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveJoining γ x y) : ContinuousOn γ (Icc 0 1) := h.1.continuousOn

/-- A rectifiable curve joining $x$ to $y$ starts at $x$. -/
lemma IsRectifiableCurveJoining.source {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveJoining γ x y) : γ 0 = x := h.1.source

/-- A rectifiable curve joining $x$ to $y$ ends at $y$. -/
lemma IsRectifiableCurveJoining.target {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveJoining γ x y) : γ 1 = y := h.1.target

private lemma eVariationOn_const_eq_zero (x : X) (s : Set ℝ) :
    eVariationOn (fun _ : ℝ ↦ x) s = 0 :=
  (eVariationOn.eq_zero_iff (fun _ : ℝ ↦ x)).mpr fun _ _ _ _ ↦ edist_self x

/-- The constant curve at $x$ is a rectifiable curve joining $x$ to itself. -/
theorem IsRectifiableCurveJoining.const (x : X) :
    IsRectifiableCurveJoining (fun _ : ℝ ↦ x) x x :=
  ⟨⟨continuousOn_const, rfl, rfl⟩,
    by rw [BoundedVariationOn, eVariationOn_const_eq_zero]; exact ENNReal.zero_ne_top⟩

private lemma image_sub_one_Icc : (fun t : ℝ ↦ 1 - t) '' Icc (0 : ℝ) 1 = Icc 0 1 := by
  ext s; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨_, ⟨h0, h1⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨1 - s, ⟨by linarith [h1], by linarith [h0]⟩, by ring⟩⟩

private lemma image_two_mul_Icc (t : ℝ) : (fun u : ℝ ↦ 2 * u) '' Icc (0 : ℝ) t = Icc 0 (2 * t) := by
  ext s; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨_, ⟨h0, h1⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨s / 2, ⟨by linarith [h0], by linarith [h1]⟩, by ring⟩⟩

private lemma image_two_mul_sub_one_Icc (t : ℝ) :
    (fun u : ℝ ↦ 2 * u - 1) '' Icc (1 / 2 : ℝ) t = Icc 0 (2 * t - 1) := by
  ext s; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨_, ⟨h0, h1⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨(s + 1) / 2, ⟨by linarith [h0], by linarith [h1]⟩, by ring⟩⟩

private lemma monotoneOn_two_mul (s : Set ℝ) : MonotoneOn (fun u : ℝ ↦ 2 * u) s :=
  fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h zero_le_two

private lemma monotoneOn_two_mul_sub_one (s : Set ℝ) : MonotoneOn (fun u : ℝ ↦ 2 * u - 1) s :=
  fun _ _ _ _ h ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left h zero_le_two) 1

omit [PseudoMetricSpace X] in
private lemma concat_eqOn_left (γ₁ γ₂ : ℝ → X) :
    EqOn (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1))
      (γ₁ ∘ fun t ↦ 2 * t) (Icc 0 (1 / 2)) :=
  fun _ ht ↦ ite_eq_left ht.2

omit [PseudoMetricSpace X] in
private lemma concat_eqOn_right {γ₁ γ₂ : ℝ → X} (hmid : γ₁ 1 = γ₂ 0) :
    EqOn (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1))
      (γ₂ ∘ fun t ↦ 2 * t - 1) (Icc (1 / 2) 1) := fun _ ht ↦ by
  dsimp only [Function.comp_apply]
  rcases ht.1.eq_or_lt with rfl | hlt
  · rw [ite_eq_left le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, hmid]
  · exact ite_eq_right (not_le.mpr hlt)

/-- Time reversal $t \mapsto \gamma(1 - t)$ of a rectifiable curve joining $x$ to $y$ is a
rectifiable curve joining $y$ to $x$. -/
theorem IsRectifiableCurveJoining.symm {γ : ℝ → X} {x y : X}
    (h : IsRectifiableCurveJoining γ x y) :
    IsRectifiableCurveJoining (fun t ↦ γ (1 - t)) y x := by
  have hanti : AntitoneOn (fun t : ℝ ↦ 1 - t) (Icc 0 1) := fun _ _ _ _ hst ↦ sub_le_sub_left hst 1
  have hvar : eVariationOn (fun t ↦ γ (1 - t)) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
    change eVariationOn (γ ∘ fun t ↦ 1 - t) (Icc 0 1) = eVariationOn γ (Icc 0 1)
    rw [eVariationOn.comp_eq_of_antitoneOn γ _ hanti, image_sub_one_Icc]
  exact ⟨⟨h.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    by simpa using h.target, by simpa using h.source⟩,
    by rw [BoundedVariationOn, hvar]; exact h.boundedVariationOn⟩

private lemma eVariationOn_concat {γ₁ γ₂ : ℝ → X} {x y z : X}
    (h₁ : IsRectifiableCurveJoining γ₁ x y) (h₂ : IsRectifiableCurveJoining γ₂ y z) :
    eVariationOn (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)) (Icc 0 1) =
      eVariationOn γ₁ (Icc 0 1) + eVariationOn γ₂ (Icc 0 1) := by
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  change eVariationOn γ (Icc 0 1) = _
  rw [(Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).symm,
    eVariationOn.union γ (x := 1 / 2) (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num)),
    eVariationOn.eq_of_eqOn (concat_eqOn_left γ₁ γ₂),
    eVariationOn.eq_of_eqOn (concat_eqOn_right (h₁.target.trans h₂.source.symm)),
    eVariationOn.comp_eq_of_monotoneOn _ _ (monotoneOn_two_mul _), image_two_mul_Icc,
    eVariationOn.comp_eq_of_monotoneOn _ _ (monotoneOn_two_mul_sub_one _),
    image_two_mul_sub_one_Icc]
  norm_num

/-- Concatenation on $[0, 1/2]$ and $[1/2, 1]$ of rectifiable curves joining $x$ to $y$ and $y$ to
$z$ yields a rectifiable curve joining $x$ to $z$. -/
theorem IsRectifiableCurveJoining.trans {γ₁ γ₂ : ℝ → X} {x y z : X}
    (h₁ : IsRectifiableCurveJoining γ₁ x y) (h₂ : IsRectifiableCurveJoining γ₂ y z) :
    IsRectifiableCurveJoining
      (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)) x z := by
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hcont₁ : ContinuousOn γ (Icc 0 (1 / 2)) :=
    (h₁.continuousOn.comp (continuous_const_mul (2 : ℝ)).continuousOn
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr (concat_eqOn_left γ₁ γ₂)
  have hcont₂ : ContinuousOn γ (Icc (1 / 2) 1) :=
    (h₂.continuousOn.comp ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 1)).continuousOn
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        (concat_eqOn_right (h₁.target.trans h₂.source.symm))
  have htgt : γ 1 = z := by
    dsimp only [γ]
    rw [ite_eq_right (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, h₂.target]
  have hIcc : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 = Icc 0 1 :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  exact ⟨⟨hIcc ▸ hcont₁.union_of_isClosed hcont₂ isClosed_Icc isClosed_Icc,
    by simp [h₁.source], htgt⟩, by
    rw [BoundedVariationOn, eVariationOn_concat h₁ h₂]
    exact ENNReal.add_ne_top.mpr ⟨h₁.boundedVariationOn, h₂.boundedVariationOn⟩⟩

/-- A curve into a subtype `s : Set X` is rectifiable and joins `x` to `y` if and only if its
coercion to `X` is rectifiable and joins `x.1` to `y.1`. -/
theorem isRectifiableCurveJoining_subtype_iff {s : Set X} {γ : ℝ → s} {x y : s} :
    IsRectifiableCurveJoining γ x y ↔
      IsRectifiableCurveJoining (fun t ↦ (γ t).val) x.val y.val := by
  refine ⟨fun h ↦ ⟨⟨continuous_subtypeVal.comp_continuousOn h.continuousOn,
      congrArg Subtype.val h.source, congrArg Subtype.val h.target⟩, ?_⟩,
    fun h ↦ ⟨⟨Topology.IsInducing.subtypeVal.continuousOn_iff.mpr h.continuousOn,
      Subtype.ext h.source, Subtype.ext h.target⟩, ?_⟩⟩
  · change eVariationOn (Subtype.val ∘ γ) (Icc 0 1) ≠ ⊤
    rw [← TauCeti.eVariationOn_subtypeVal_comp]; exact h.boundedVariationOn
  · rw [BoundedVariationOn, TauCeti.eVariationOn_subtypeVal_comp]; exact h.boundedVariationOn

end RectifiableCurves

/-! ### Curve weight integrals -/

section CurveWeightIntegral

variable {X : Type*} [MetricSpace X]

/-- The **weighted curve integral** $\int_\gamma w\,ds$ of $w : X \to \mathbb{R}$ along
$\gamma : \mathbb{R} \to X$ on $[0, 1]$, defined via `naturalParameterization γ (Icc 0 1) 0`. -/
noncomputable def curveWeightIntegral (w : X → ℝ) (γ : ℝ → X) : ℝ :=
  ∫ s in (0 : ℝ)..(eVariationOn γ (Icc 0 1)).toReal,
    w (naturalParameterization γ (Icc 0 1) 0 s)

/-- Definitional unfolding of `PaperLib.Metric.curveWeightIntegral`. -/
lemma curveWeightIntegral_def (w : X → ℝ) (γ : ℝ → X) :
    curveWeightIntegral w γ =
      ∫ s in (0 : ℝ)..(eVariationOn γ (Icc 0 1)).toReal,
        w (naturalParameterization γ (Icc 0 1) 0 s) := by rfl

private lemma lipschitzOnWith_naturalParameterization {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveJoining γ x y) :
    LipschitzOnWith 1 (naturalParameterization γ (Icc 0 1) 0)
      (Icc 0 (eVariationOn γ (Icc 0 1)).toReal) :=
  (hγ.boundedVariationOn.hasUnitSpeedOn_naturalParameterization
    hγ.continuousOn zero_le_one).lipschitzOnWith

private lemma naturalParameterization_source {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveJoining γ x y) : naturalParameterization γ (Icc 0 1) 0 0 = x := by
  simpa [hγ.source] using
    hγ.boundedVariationOn.locallyBoundedVariationOn.naturalParameterization_zero
      (left_mem_Icc.mpr zero_le_one)

private lemma naturalParameterization_target {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveJoining γ x y) :
    naturalParameterization γ (Icc 0 1) 0 (eVariationOn γ (Icc 0 1)).toReal = y := by
  simpa [hγ.target] using
    hγ.boundedVariationOn.naturalParameterization_toReal_eVariationOn zero_le_one

private lemma intervalIntegrable_comp_naturalParameterization {w : X → ℝ} (hw : Continuous w)
    {γ : ℝ → X} {x y : X} (hγ : IsRectifiableCurveJoining γ x y) :
    IntervalIntegrable (fun s ↦ w (naturalParameterization γ (Icc 0 1) 0 s))
      volume 0 (eVariationOn γ (Icc 0 1)).toReal :=
  (uIcc_of_le ENNReal.toReal_nonneg ▸ hw.comp_continuousOn
    (lipschitzOnWith_naturalParameterization hγ).continuousOn).intervalIntegrable

/-- The weighted curve integral of a nonnegative function is nonnegative. -/
theorem curveWeightIntegral_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (γ : ℝ → X) :
    0 ≤ curveWeightIntegral w γ :=
  intervalIntegral.integral_nonneg ENNReal.toReal_nonneg fun _ _ ↦ hw _

/-- Scaling a weight by a constant $c \in \mathbb{R}$ scales the curve weight integral by $c$. -/
theorem curveWeightIntegral_const_mul (c : ℝ) (w : X → ℝ) (γ : ℝ → X) :
    curveWeightIntegral (fun x ↦ c * w x) γ = c * curveWeightIntegral w γ :=
  intervalIntegral.integral_const_mul c _

/-- Monotonicity of `PaperLib.Metric.curveWeightIntegral` for continuous weights along a
rectifiable joining curve. -/
theorem curveWeightIntegral_mono {w₁ w₂ : X → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hle : ∀ x, w₁ x ≤ w₂ x) {γ : ℝ → X} {x y : X} (hγ : IsRectifiableCurveJoining γ x y) :
    curveWeightIntegral w₁ γ ≤ curveWeightIntegral w₂ γ :=
  intervalIntegral.integral_mono_on ENNReal.toReal_nonneg
    (intervalIntegrable_comp_naturalParameterization hw₁ hγ)
    (intervalIntegrable_comp_naturalParameterization hw₂ hγ) fun _ _ ↦ hle _

/-- Integrating the unit weight $1$ along $\gamma$ gives its real total variation on $[0, 1]$. -/
@[simp, grind =]
theorem curveWeightIntegral_one (γ : ℝ → X) :
    curveWeightIntegral (fun _ ↦ (1 : ℝ)) γ = (eVariationOn γ (Icc 0 1)).toReal := by
  rw [curveWeightIntegral_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- The weighted curve integral along a constant curve vanishes. -/
@[simp]
theorem curveWeightIntegral_const_curve (w : X → ℝ) (x : X) :
    curveWeightIntegral w (fun _ ↦ x) = 0 := by
  rw [curveWeightIntegral_def, eVariationOn_const_eq_zero, ENNReal.toReal_zero,
    intervalIntegral.integral_same]

/-- Monotone reparameterization of a rectifiable joining curve preserves its curve weight
integral. -/
theorem curveWeightIntegral_comp_of_monotoneOn (w : X → ℝ) {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveJoining γ x y) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hφm : MonotoneOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    curveWeightIntegral w (γ ∘ φ) = curveWeightIntegral w γ := by
  have hvar : eVariationOn (γ ∘ φ) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ hφm, hφ.image_Icc_of_monotoneOn zero_le_one hφm,
      hφ0, hφ1]
  have heq := hγ.boundedVariationOn.eqOn_naturalParameterization_comp_of_monotoneOn
    hγ.continuousOn zero_le_one hφ hφm hφ0 hφ1
  rw [curveWeightIntegral_def, curveWeightIntegral_def, hvar]
  exact intervalIntegral.integral_congr fun s hs ↦
    congrArg w (heq (uIcc_of_le ENNReal.toReal_nonneg ▸ hs))

/-- Time reversal $t \mapsto \gamma(1 - t)$ preserves the curve weight integral of any rectifiable
joining curve. -/
theorem curveWeightIntegral_symm (w : X → ℝ) {γ : ℝ → X} {x y : X}
    (hγ : IsRectifiableCurveJoining γ x y) :
    curveWeightIntegral w (fun t ↦ γ (1 - t)) = curveWeightIntegral w γ := by
  let φ : ℝ → ℝ := fun t ↦ 1 - t
  have hφ_anti : AntitoneOn φ (Icc 0 1) := fun _ _ _ _ hst ↦ sub_le_sub_left hst 1
  have hvar : eVariationOn (γ ∘ φ) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
    rw [eVariationOn.comp_eq_of_antitoneOn γ φ hφ_anti, image_sub_one_Icc]
  have heq := hγ.boundedVariationOn.eqOn_naturalParameterization_comp_of_antitoneOn
    hγ.continuousOn zero_le_one (by fun_prop : Continuous φ).continuousOn hφ_anti
    (by simp [φ]) (by simp [φ])
  set L := (eVariationOn γ (Icc 0 1)).toReal
  change curveWeightIntegral w (γ ∘ φ) = curveWeightIntegral w γ
  rw [curveWeightIntegral_def, curveWeightIntegral_def, hvar,
    intervalIntegral.integral_congr fun s hs ↦
      congrArg w (heq (uIcc_of_le ENNReal.toReal_nonneg ▸ hs)),
    intervalIntegral.integral_comp_sub_left
      (fun u ↦ w (naturalParameterization γ (Icc 0 1) 0 u)) L, sub_self, sub_zero]

private lemma eqOn_naturalParameterization_concat {γ₁ γ₂ : ℝ → X} {x y z : X}
    (h₁ : IsRectifiableCurveJoining γ₁ x y) (h₂ : IsRectifiableCurveJoining γ₂ y z) :
    EqOn (fun s ↦ if s ≤ (eVariationOn γ₁ (Icc 0 1)).toReal
        then naturalParameterization γ₁ (Icc 0 1) 0 s
        else naturalParameterization γ₂ (Icc 0 1) 0 (s - (eVariationOn γ₁ (Icc 0 1)).toReal))
      (naturalParameterization (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1))
        (Icc 0 1) 0)
      (Icc 0 ((eVariationOn γ₁ (Icc 0 1)).toReal + (eVariationOn γ₂ (Icc 0 1)).toReal)) := by
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hγ := h₁.trans h₂
  set L₁ := (eVariationOn γ₁ (Icc 0 1)).toReal
  set L₂ := (eVariationOn γ₂ (Icc 0 1)).toReal
  have hL : (eVariationOn γ (Icc 0 1)).toReal = L₁ + L₂ := by
    rw [eVariationOn_concat h₁ h₂, ENNReal.toReal_add h₁.boundedVariationOn h₂.boundedVariationOn]
  have hmid : γ₁ 1 = γ₂ 0 := h₁.target.trans h₂.source.symm
  rw [show Icc 0 (L₁ + L₂) = Icc 0 (eVariationOn γ (Icc 0 1)).toReal by rw [hL]]
  refine hγ.boundedVariationOn.eqOn_naturalParameterization hγ.continuousOn zero_le_one
    fun t ht ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases ht_half : t ≤ 1 / 2
  · have h2t_I : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have hv_eq : variationOnFromTo γ (Icc 0 1) 0 t = variationOnFromTo γ₁ (Icc 0 1) 0 (2 * t) := by
      rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ h2t_I.1,
        inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2),
        inter_eq_right.mpr (Icc_subset_Icc le_rfl h2t_I.2),
        eVariationOn.eq_of_eqOn ((concat_eqOn_left γ₁ γ₂).mono (Icc_subset_Icc le_rfl ht_half)),
        eVariationOn.comp_eq_of_monotoneOn _ _ (monotoneOn_two_mul _), image_two_mul_Icc]
    have hv_le : variationOnFromTo γ (Icc 0 1) 0 t ≤ L₁ := by
      rw [hv_eq, variationOnFromTo.eq_of_le _ _ h2t_I.1]
      exact ENNReal.toReal_mono h₁.boundedVariationOn (eVariationOn.mono γ₁ inter_subset_left)
    rw [ite_eq_left hv_le, hv_eq,
      h₁.boundedVariationOn.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
        (left_mem_Icc.mpr zero_le_one) h2t_I]
    exact (concat_eqOn_left γ₁ γ₂ ⟨ht.1, ht_half⟩).symm
  · have hhalf_lt : 1 / 2 < t := not_le.mp ht_half
    have h2t1_I : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have hv_half : variationOnFromTo γ (Icc 0 1) 0 (1 / 2) = L₁ := by
      rw [variationOnFromTo.eq_of_le _ _ (by norm_num),
        inter_eq_right.mpr (Icc_subset_Icc le_rfl (by norm_num)),
        eVariationOn.eq_of_eqOn (concat_eqOn_left γ₁ γ₂),
        eVariationOn.comp_eq_of_monotoneOn _ _ (monotoneOn_two_mul _), image_two_mul_Icc]
      norm_num [L₁]
    have hv_tail : variationOnFromTo γ (Icc 0 1) (1 / 2) t =
        variationOnFromTo γ₂ (Icc 0 1) 0 (2 * t - 1) := by
      rw [variationOnFromTo.eq_of_le _ _ hhalf_lt.le, variationOnFromTo.eq_of_le _ _ h2t1_I.1,
        inter_eq_right.mpr (Icc_subset_Icc (by norm_num) ht.2),
        inter_eq_right.mpr (Icc_subset_Icc le_rfl h2t1_I.2),
        eVariationOn.eq_of_eqOn ((concat_eqOn_right hmid).mono (Icc_subset_Icc le_rfl ht.2)),
        eVariationOn.comp_eq_of_monotoneOn _ _ (monotoneOn_two_mul_sub_one _),
        image_two_mul_sub_one_Icc]
    have hv_add : variationOnFromTo γ (Icc 0 1) 0 t =
        L₁ + variationOnFromTo γ₂ (Icc 0 1) 0 (2 * t - 1) := by
      rw [← hv_half, ← hv_tail]
      exact (variationOnFromTo.add hγ.boundedVariationOn.locallyBoundedVariationOn
        (left_mem_Icc.mpr zero_le_one) ⟨by norm_num, by norm_num⟩ ht).symm
    have hv2_nn : 0 ≤ variationOnFromTo γ₂ (Icc 0 1) 0 (2 * t - 1) := by
      rw [variationOnFromTo.eq_of_le _ _ h2t1_I.1]; exact ENNReal.toReal_nonneg
    have hrec :=
      h₂.boundedVariationOn.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
        (left_mem_Icc.mpr zero_le_one) h2t1_I
    by_cases hle : variationOnFromTo γ (Icc 0 1) 0 t ≤ L₁
    · have hy_eq : naturalParameterization γ₂ (Icc 0 1) 0
          (variationOnFromTo γ₂ (Icc 0 1) 0 (2 * t - 1)) = y := by
        rw [show variationOnFromTo γ₂ (Icc 0 1) 0 (2 * t - 1) = 0 by linarith,
          naturalParameterization_source h₂]
      rw [ite_eq_left hle, show variationOnFromTo γ (Icc 0 1) 0 t = L₁ by linarith,
        naturalParameterization_target h₁, ← hy_eq]
      exact hrec.trans (concat_eqOn_right hmid ⟨hhalf_lt.le, ht.2⟩).symm
    · rw [ite_eq_right hle, hv_add, add_sub_cancel_left]
      exact hrec.trans (concat_eqOn_right hmid ⟨hhalf_lt.le, ht.2⟩).symm

/-- Additivity of `PaperLib.Metric.curveWeightIntegral` under curve concatenation for a continuous
weight. -/
theorem curveWeightIntegral_concat {w : X → ℝ} (hw : Continuous w) {γ₁ γ₂ : ℝ → X} {x y z : X}
    (h₁ : IsRectifiableCurveJoining γ₁ x y) (h₂ : IsRectifiableCurveJoining γ₂ y z) :
    curveWeightIntegral w (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)) =
      curveWeightIntegral w γ₁ + curveWeightIntegral w γ₂ := by
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  set L₁ := (eVariationOn γ₁ (Icc 0 1)).toReal
  set L₂ := (eVariationOn γ₂ (Icc 0 1)).toReal
  have hL₁_nn : 0 ≤ L₁ := ENNReal.toReal_nonneg
  have hL₂_nn : 0 ≤ L₂ := ENNReal.toReal_nonneg
  have hL : (eVariationOn γ (Icc 0 1)).toReal = L₁ + L₂ := by
    rw [eVariationOn_concat h₁ h₂, ENNReal.toReal_add h₁.boundedVariationOn h₂.boundedVariationOn]
  let g : ℝ → X := fun s ↦ if s ≤ L₁ then naturalParameterization γ₁ (Icc 0 1) 0 s
    else naturalParameterization γ₂ (Icc 0 1) 0 (s - L₁)
  have hgnat := eqOn_naturalParameterization_concat h₁ h₂
  have hint_tot : IntervalIntegrable (fun s ↦ w (g s)) volume 0 (L₁ + L₂) :=
    (uIcc_of_le (add_nonneg hL₁_nn hL₂_nn) ▸ ((hw.comp_continuousOn
      (hL ▸ (lipschitzOnWith_naturalParameterization (h₁.trans h₂)).continuousOn)).congr
      fun _ hs ↦ congrArg w (hgnat hs))).intervalIntegrable
  have hL₁_mem : L₁ ∈ uIcc 0 (L₁ + L₂) :=
    uIcc_of_le (add_nonneg hL₁_nn hL₂_nn) ▸ ⟨hL₁_nn, le_add_of_nonneg_right hL₂_nn⟩
  change curveWeightIntegral w γ = curveWeightIntegral w γ₁ + curveWeightIntegral w γ₂
  rw [curveWeightIntegral_def, hL,
    intervalIntegral.integral_congr fun _ hs ↦
      congrArg w (hgnat (uIcc_of_le (add_nonneg hL₁_nn hL₂_nn) ▸ hs)).symm,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_tot.mono_set (uIcc_subset_uIcc left_mem_uIcc hL₁_mem))
      (hint_tot.mono_set (uIcc_subset_uIcc hL₁_mem right_mem_uIcc))]
  congr 1
  · exact intervalIntegral.integral_congr fun _ hs ↦ by
      rw [uIcc_of_le hL₁_nn] at hs; simp only [g, ite_eq_left hs.2]
  · rw [intervalIntegral.integral_congr (g := fun s ↦
          w (naturalParameterization γ₂ (Icc 0 1) 0 (s - L₁))) fun _ hs ↦ by
        rw [uIcc_of_le (le_add_of_nonneg_right hL₂_nn)] at hs
        rcases hs.1.eq_or_lt with rfl | hlt
        · simp only [g, ite_eq_left le_rfl, sub_self, L₁, naturalParameterization_target h₁,
            naturalParameterization_source h₂]
        · simp only [g, ite_eq_right (not_le.mpr hlt)],
      intervalIntegral.integral_comp_sub_right
        (fun u ↦ w (naturalParameterization γ₂ (Icc 0 1) 0 u)) L₁,
      sub_self, add_sub_cancel_left, curveWeightIntegral_def]

/-- For a curve $\gamma : \mathbb{R} \to X$ with constant speed $l$ on $[0, 1]$, its weighted curve
integral equals $l \int_0^1 w(\gamma(t))\,dt$. -/
theorem curveWeightIntegral_eq_mul_integral_of_hasConstantSpeedOnWith (w : X → ℝ) {γ : ℝ → X}
    {l : ℝ≥0} (hγ : HasConstantSpeedOnWith γ (Icc 0 1) l) :
    curveWeightIntegral w γ = (l : ℝ) * ∫ t in (0 : ℝ)..1, w (γ t) := by
  have hvar : eVariationOn γ (Icc 0 1) = ENNReal.ofReal (l : ℝ) := by
    simpa [inter_self] using hγ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hL : (eVariationOn γ (Icc 0 1)).toReal = (l : ℝ) := by
    rw [hvar, ENNReal.toReal_ofReal l.coe_nonneg]
  rw [curveWeightIntegral_def, hL]
  rcases eq_or_lt_of_le l.coe_nonneg with hl0 | hl_pos
  · rw [← hl0, zero_mul, intervalIntegral.integral_same]
  · have hbv : BoundedVariationOn γ (Icc 0 1) := by
      rw [BoundedVariationOn, hvar]; exact ENNReal.ofReal_ne_top
    have hv : ∀ t ∈ Icc (0 : ℝ) 1, variationOnFromTo γ (Icc 0 1) 0 t = (l : ℝ) * t := fun t ht ↦ by
      simpa using (hasConstantSpeedOnWith_iff_variationOnFromTo_eq.mp hγ).2
        (left_mem_Icc.mpr zero_le_one) ht
    have heq : EqOn (fun s ↦ γ (s / (l : ℝ))) (naturalParameterization γ (Icc 0 1) 0)
        (Icc 0 (l : ℝ)) := by
      rw [show Icc 0 (l : ℝ) = Icc 0 (eVariationOn γ (Icc 0 1)).toReal by rw [hL]]
      exact hbv.eqOn_naturalParameterization hγ.lipschitzOnWith.continuousOn zero_le_one
        fun t ht ↦ by rw [Function.comp_apply, hv t ht, mul_div_cancel_left₀ t hl_pos.ne']
    rw [intervalIntegral.integral_congr fun _ hs ↦
        congrArg w (heq (uIcc_of_le l.coe_nonneg ▸ hs)).symm,
      intervalIntegral.integral_comp_div (fun t ↦ w (γ t)) hl_pos.ne',
      zero_div, div_self hl_pos.ne', smul_eq_mul]

/-- For a curve $\gamma : \mathbb{R} \to X$ parameterized by arclength (`HasUnitSpeedOn`) on
$[0, 1]$, its weighted curve integral equals $\int_0^1 w(\gamma(t))\,dt$. -/
theorem curveWeightIntegral_eq_integral_of_arclength (w : X → ℝ) {γ : ℝ → X}
    (hγ : HasUnitSpeedOn γ (Icc 0 1)) :
    curveWeightIntegral w γ = ∫ t in (0 : ℝ)..1, w (γ t) := by
  simpa using curveWeightIntegral_eq_mul_integral_of_hasConstantSpeedOnWith w hγ

/-- For a curve $\alpha : \mathbb{R} \to X$ parameterized by arclength (`HasUnitSpeedOn`) on
$[0, L]$ ($0 \le L$), the weighted curve integral of $t \mapsto \alpha(L t)$ equals
$\int_0^L w(\alpha(s))\,ds$. -/
theorem curveWeightIntegral_comp_mul_of_hasUnitSpeedOn (w : X → ℝ) {α : ℝ → X} {L : ℝ}
    (hL : 0 ≤ L) (hα : HasUnitSpeedOn α (Icc 0 L)) :
    curveWeightIntegral w (fun t ↦ α (L * t)) = ∫ s in (0 : ℝ)..L, w (α s) := by
  have hspeed : HasConstantSpeedOnWith (fun t ↦ α (L * t)) (Icc 0 1) L.toNNReal := by
    rw [hasConstantSpeedOnWith_iff_ordered]
    intro a ha b hb hab
    have hm : MonotoneOn (fun t : ℝ ↦ L * t) (Icc a b) :=
      fun _ _ _ _ hst ↦ mul_le_mul_of_nonneg_left hst hL
    have hLa : L * a ∈ Icc 0 L := ⟨mul_nonneg hL ha.1, mul_le_of_le_one_right hL ha.2⟩
    have hLb : L * b ∈ Icc 0 L := ⟨mul_nonneg hL hb.1, mul_le_of_le_one_right hL hb.2⟩
    change eVariationOn (α ∘ fun t ↦ L * t) (Icc 0 1 ∩ Icc a b) = _
    rw [inter_eq_right.mpr (Icc_subset_Icc ha.1 hb.2),
      eVariationOn.comp_eq_of_monotoneOn α _ hm,
      ContinuousOn.image_Icc_of_monotoneOn hab (continuous_const_mul L).continuousOn hm,
      ← inter_eq_right.mpr (Icc_subset_Icc hLa.1 hLb.2), hα hLa hLb,
      NNReal.coe_one, one_mul, Real.coe_toNNReal L hL, mul_sub]
  rw [curveWeightIntegral_eq_mul_integral_of_hasConstantSpeedOnWith w hspeed,
    Real.coe_toNNReal L hL]
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp
  · rw [intervalIntegral.integral_comp_mul_left (fun s ↦ w (α s)) hL_pos.ne',
      mul_zero, mul_one, smul_eq_mul, mul_inv_cancel_left₀ hL_pos.ne']

/-- The weighted curve integral of a curve in a subtype `s : Set X` agrees with the weighted curve
integral of the coerced curve in `X`. -/
theorem curveWeightIntegral_comp_subtype {s : Set X} (w : X → ℝ) (γ : ℝ → s) :
    curveWeightIntegral (fun z : s ↦ w z.val) γ = curveWeightIntegral w (fun t ↦ (γ t).val) :=
  by rfl

end CurveWeightIntegral

/-! ### Weighted distance -/

section WeightedDist

variable {X : Type*} [MetricSpace X]

/-- The **weighted distance** $d_w(x, y)$ induced by $w : X \to \mathbb{R}$ on a metric space $X$,
defined as the infimum of `PaperLib.Metric.curveWeightIntegral w γ` over all rectifiable curves
joining $x$ to $y$. When no rectifiable curve joins $x$ to $y$, this inherits `sInf ∅ = 0`; lower
bounds and triangle inequalities explicitly assume the existence of joining rectifiable curves. -/
noncomputable def weightedDist (w : X → ℝ) (x y : X) : ℝ :=
  sInf {r : ℝ | ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y ∧ r = curveWeightIntegral w γ}

/-- Definitional unfolding of `PaperLib.Metric.weightedDist`. -/
lemma weightedDist_def (w : X → ℝ) (x y : X) :
    weightedDist w x y =
      sInf {r : ℝ | ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y ∧ r = curveWeightIntegral w γ} :=
  by rfl

/-- For a nonnegative weight $w$, the weighted distance $d_w(x, y)$ is nonnegative. -/
theorem weightedDist_nonneg {w : X → ℝ} (hw : ∀ z, 0 ≤ w z) (x y : X) :
    0 ≤ weightedDist w x y :=
  Real.sInf_nonneg fun _ ⟨γ, _, hr⟩ ↦ hr ▸ curveWeightIntegral_nonneg hw γ

/-- For a nonnegative weight $w$, $d_w(x, y)$ is at most the curve weight integral along any
rectifiable curve joining $x$ to $y$. -/
theorem weightedDist_le_curveWeightIntegral {w : X → ℝ} (hw : ∀ z, 0 ≤ w z) {γ : ℝ → X}
    {x y : X} (hγ : IsRectifiableCurveJoining γ x y) :
    weightedDist w x y ≤ curveWeightIntegral w γ :=
  csInf_le ⟨0, fun _ ⟨γ', _, hr⟩ ↦ hr ▸ curveWeightIntegral_nonneg hw γ'⟩ ⟨γ, hγ, rfl⟩

/-- Lower bound criterion for `PaperLib.Metric.weightedDist`: if a rectifiable curve joins $x$ to
$y$ and every such curve has weight integral at least $c$, then $c \le d_w(x, y)$. -/
theorem le_weightedDist {w : X → ℝ} {x y : X} {c : ℝ}
    (hne : ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y)
    (h : ∀ γ : ℝ → X, IsRectifiableCurveJoining γ x y → c ≤ curveWeightIntegral w γ) :
    c ≤ weightedDist w x y :=
  let ⟨γ₀, hγ₀⟩ := hne
  le_csInf ⟨curveWeightIntegral w γ₀, γ₀, hγ₀, rfl⟩ fun _ ⟨γ, hγ, hr⟩ ↦ hr ▸ h γ hγ

/-- For a nonnegative weight $w$, the weighted distance from any point to itself is $0$. -/
@[simp, grind =]
theorem weightedDist_self {w : X → ℝ} (hw : ∀ z, 0 ≤ w z) (x : X) : weightedDist w x x = 0 :=
  le_antisymm ((weightedDist_le_curveWeightIntegral hw (IsRectifiableCurveJoining.const x)).trans_eq
    (curveWeightIntegral_const_curve w x)) (weightedDist_nonneg hw x x)

/-- Symmetry of `PaperLib.Metric.weightedDist`: $d_w(x, y) = d_w(y, x)$ for every weight $w$. -/
theorem weightedDist_comm (w : X → ℝ) (x y : X) : weightedDist w x y = weightedDist w y x := by
  rw [weightedDist_def, weightedDist_def]; congr 1; ext r
  exact ⟨fun ⟨γ, hγ, hr⟩ ↦ ⟨_, hγ.symm, hr.trans (curveWeightIntegral_symm w hγ).symm⟩,
    fun ⟨γ, hγ, hr⟩ ↦ ⟨_, hγ.symm, hr.trans (curveWeightIntegral_symm w hγ).symm⟩⟩

/-- Triangle inequality for `PaperLib.Metric.weightedDist` with respect to a continuous nonnegative
weight $w$, whenever rectifiable joining curves exist from $x$ to $y$ and from $y$ to $z$. -/
theorem weightedDist_triangle {w : X → ℝ} (hw : Continuous w) (hw_nn : ∀ z, 0 ≤ w z)
    {x y z : X} (hxy : ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y)
    (hyz : ∃ γ : ℝ → X, IsRectifiableCurveJoining γ y z) :
    weightedDist w x z ≤ weightedDist w x y + weightedDist w y z := by
  have hstep : weightedDist w x z - weightedDist w x y ≤ weightedDist w y z :=
    le_weightedDist hyz fun γ₂ hγ₂ ↦ by
      have h1 : weightedDist w x z - curveWeightIntegral w γ₂ ≤ weightedDist w x y :=
        le_weightedDist hxy fun γ₁ hγ₁ ↦ by
          have hle := weightedDist_le_curveWeightIntegral hw_nn (hγ₁.trans hγ₂)
          rw [curveWeightIntegral_concat hw hγ₁ hγ₂] at hle; linarith
      linarith
  linarith

/-- Monotonicity of `PaperLib.Metric.weightedDist` for continuous weights $0 \le w_1 \le w_2$. -/
theorem weightedDist_mono {w₁ w₂ : X → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hw₁_nn : ∀ z, 0 ≤ w₁ z) (hle : ∀ z, w₁ z ≤ w₂ z) (x y : X) :
    weightedDist w₁ x y ≤ weightedDist w₂ x y := by
  by_cases hne : ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y
  · exact le_weightedDist hne fun γ hγ ↦
      (weightedDist_le_curveWeightIntegral hw₁_nn hγ).trans
        (curveWeightIntegral_mono hw₁ hw₂ hle hγ)
  · have hempty (w : X → ℝ) : {r : ℝ | ∃ γ : ℝ → X,
        IsRectifiableCurveJoining γ x y ∧ r = curveWeightIntegral w γ} = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨γ, hγ, _⟩ ↦ hne ⟨γ, hγ⟩
    rw [weightedDist_def, weightedDist_def, hempty w₁, hempty w₂]

/-- Positive homogeneity of `PaperLib.Metric.weightedDist` under multiplication by $c \ge 0$. -/
theorem weightedDist_const_mul {c : ℝ} (hc : 0 ≤ c) (w : X → ℝ) (x y : X) :
    weightedDist (fun z ↦ c * w z) x y = c * weightedDist w x y := by
  let S : Set ℝ :=
    {r : ℝ | ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y ∧ r = curveWeightIntegral w γ}
  have hset : {r : ℝ | ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y ∧
      r = curveWeightIntegral (fun z ↦ c * w z) γ} = c • S := by
    ext r; simp only [S, mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
    exact ⟨fun ⟨γ, hγ, hr⟩ ↦ ⟨curveWeightIntegral w γ, ⟨γ, hγ, rfl⟩,
        (curveWeightIntegral_const_mul c w γ).symm.trans hr.symm⟩,
      fun ⟨_, ⟨γ, hγ, rfl⟩, hr⟩ ↦ ⟨γ, hγ, hr.symm.trans (curveWeightIntegral_const_mul c w γ).symm⟩⟩
  rw [weightedDist_def, weightedDist_def, hset, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

/-- The metric distance $\mathrm{dist}(x, y)$ is at most the unit-weight distance $d_1(x, y)$
whenever a rectifiable curve joins $x$ to $y$. -/
theorem dist_le_weightedDist_one {x y : X} (hne : ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y) :
    dist x y ≤ weightedDist (fun _ ↦ (1 : ℝ)) x y :=
  le_weightedDist hne fun γ hγ ↦ by
    rw [curveWeightIntegral_one, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
    exact ENNReal.toReal_mono hγ.boundedVariationOn hγ.isCurveJoining.edist_le

end WeightedDist

/-! ### Fundamental integration theorem for `TauCeti.localLipschitzConstant` -/

section LocalLipschitzIntegration

private lemma eventually_dist_le_of_localLipschitzConstant_lt {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {f : X → Y} {z : X} {B : ℝ} (hB : 0 ≤ B)
    (h : TauCeti.localLipschitzConstant f z < ENNReal.ofReal B) :
    ∀ᶠ u in 𝓝 z, dist (f u) (f z) ≤ B * dist u z := by
  rw [TauCeti.localLipschitzConstant_def] at h
  filter_upwards [eventually_nhdsWithin_iff.mp (eventually_lt_of_limsup_lt h)] with u hu
  by_cases huz : u = z
  · subst huz; simp
  · have hed : edist (f u) (f z) ≤ ENNReal.ofReal B * edist u z :=
      (ENNReal.div_le_iff_le_mul (Or.inl (mt edist_eq_zero.mp huz))
        (Or.inl (edist_ne_top u z))).mp (hu huz).le
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hB] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB dist_nonneg)).mp hed

private lemma continuousAt_of_localLipschitzConstant_le {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {f : X → Y} {z : X} {M : ℝ} (hM : 0 ≤ M)
    (h : TauCeti.localLipschitzConstant f z ≤ ENNReal.ofReal M) :
    ContinuousAt f z := by
  obtain ⟨r, hr_pos, hr⟩ := _root_.Metric.eventually_nhds_iff.mp <|
    eventually_dist_le_of_localLipschitzConstant_lt (B := M + 1) (by linarith) <|
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  rw [_root_.Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (M + 1)), lt_min hr_pos (div_pos hε (by linarith)), fun u hu ↦ ?_⟩
  calc dist (f u) (f z) ≤ (M + 1) * dist u z := hr (hu.trans_le (min_le_left _ _))
    _ < (M + 1) * (ε / (M + 1)) :=
      mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Fundamental integration theorem for `TauCeti.localLipschitzConstant` along rectifiable
curves**: if $f : X \to Y$ satisfies $\mathrm{Lip}\, f(z) \le C\,w(z)$ everywhere for a continuous
nonnegative weight $w : X \to \mathbb{R}$ and $C \ge 0$, then
$\mathrm{dist}(f(x), f(y)) \le C \int_\gamma w\,ds$ for every rectifiable curve $\gamma$ joining
$x$ to $y$. -/
theorem dist_le_mul_curveWeightIntegral_of_localLipschitzConstant_le {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {f : X → Y} {w : X → ℝ} (hw : Continuous w)
    (hw_nn : ∀ z, 0 ≤ w z) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ z, TauCeti.localLipschitzConstant f z ≤ ENNReal.ofReal (C * w z))
    {x y : X} {γ : ℝ → X} (hγ : IsRectifiableCurveJoining γ x y) :
    dist (f x) (f y) ≤ C * curveWeightIntegral w γ := by
  set L := (eVariationOn γ (Icc 0 1)).toReal
  set η := naturalParameterization γ (Icc 0 1) 0
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hη0 : η 0 = x := naturalParameterization_source hγ
  have hηL : η L = y := naturalParameterization_target hγ
  have hη_lip := lipschitzOnWith_naturalParameterization hγ
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦
    continuousAt_of_localLipschitzConstant_le (mul_nonneg hC (hw_nn z)) (hLip z)
  have hh_cont : ContinuousOn (fun s ↦ dist (f x) (f (η s))) (Icc 0 L) :=
    (continuous_const.dist hf_cont).comp_continuousOn hη_lip.continuousOn
  have hcw_cont : ContinuousOn (fun t ↦ C * w (η t)) (Icc 0 L) :=
    ((continuous_const_mul C).comp hw).comp_continuousOn hη_lip.continuousOn
  have hε_bound : ∀ ε : ℝ, 0 < ε → dist (f x) (f y) ≤ C * curveWeightIntegral w γ + 2 * ε * L := by
    intro ε hε
    let h : ℝ → ℝ := fun s ↦ dist (f x) (f (η s))
    let g : ℝ → ℝ := fun t ↦ C * w (η t) + 2 * ε
    let F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, g t
    let S : Set ℝ := {s ∈ Icc 0 L | ∀ u ∈ Icc 0 s, h u ≤ F u}
    have hg_int : IntervalIntegrable g volume 0 L :=
      (uIcc_of_le hL_nn ▸ (hcw_cont.add continuousOn_const)).intervalIntegrable
    have hF_cont : ContinuousOn F (Icc 0 L) :=
      uIcc_of_le hL_nn ▸ intervalIntegral.continuousOn_primitive_interval' hg_int
        (left_mem_uIcc (a := (0 : ℝ)) (b := L))
    have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr hL_nn, fun u hu ↦ by
      rw [le_antisymm hu.2 hu.1]; simp [h, F, hη0]⟩
    have hbdd : BddAbove S := ⟨L, fun _ hs ↦ hs.1.2⟩
    set s₀ := sSup S
    have hs₀_Icc : s₀ ∈ Icc 0 L := ⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun _ hs ↦ hs.1.2⟩
    have hs₀_le : ∀ u ∈ Ico 0 s₀, h u ≤ F u := fun u hu ↦
      let ⟨_, hs, hus⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hu.2; hs.2 u ⟨hu.1, hus.le⟩
    have hs₀_S : s₀ ∈ S := ⟨hs₀_Icc, fun u hu ↦ by
      rcases hu.2.eq_or_lt with rfl | hlt
      · rcases hs₀_Icc.1.eq_or_lt with hs0 | hs_pos
        · rw [← hs0]; simp [h, F, hη0]
        · have hIco : Ico 0 s₀ ∈ 𝓝[<] s₀ := Ico_mem_nhdsLT hs_pos
          have hnhds : 𝓝[<] s₀ ≤ 𝓝[Icc 0 L] s₀ := le_inf nhdsWithin_le_nhds <|
            le_principal_iff.mpr (Filter.mem_of_superset hIco fun _ ht ↦
              ⟨ht.1, ht.2.le.trans hs₀_Icc.2⟩)
          exact le_of_tendsto_of_tendsto ((hh_cont s₀ hs₀_Icc).tendsto.mono_left hnhds)
            ((hF_cont s₀ hs₀_Icc).tendsto.mono_left hnhds) (Filter.mem_of_superset hIco hs₀_le)
      · exact hs₀_le u ⟨hu.1, hlt⟩⟩
    have hs₀_eq_L : s₀ = L := by
      by_contra hneL
      have hcw_nn : 0 ≤ C * w (η s₀) := mul_nonneg hC (hw_nn (η s₀))
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := _root_.Metric.eventually_nhds_iff.mp <|
        eventually_dist_le_of_localLipschitzConstant_lt (B := C * w (η s₀) + ε) (by linarith) <|
          (hLip (η s₀)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
        _root_.Metric.continuousWithinAt_iff.mp (hcw_cont s₀ hs₀_Icc) ε hε
      set δ := min (L - s₀) (min (r₁ / 2) (r₂ / 2))
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr (lt_of_le_of_ne hs₀_Icc.2 hneL))
        (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos))
      have hδ_L : s₀ + δ ≤ L := by linarith [min_le_left (L - s₀) (min (r₁ / 2) (r₂ / 2))]
      have hδ_r₁ : δ < r₁ :=
        (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
      have hδ_r₂ : δ < r₂ :=
        (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂_pos))
      have hs₀_add_mem : s₀ + δ ∈ S := ⟨⟨by linarith [hs₀_Icc.1], hδ_L⟩, fun t ht ↦ by
        rcases le_or_gt t s₀ with hts | hst
        · exact hs₀_S.2 t ⟨ht.1, hts⟩
        · have ht_Icc : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hδ_L⟩
          have hη_dist : dist (η t) (η s₀) ≤ t - s₀ := by
            have hd := hη_lip.dist_le_mul t ht_Icc s₀ hs₀_Icc
            rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)] at hd
          have hf_step : dist (f (η t)) (f (η s₀)) ≤ (C * w (η s₀) + ε) * (t - s₀) :=
            (hr₁ (hη_dist.trans_lt (by linarith [ht.2]))).trans
              (mul_le_mul_of_nonneg_left hη_dist (by linarith))
          have htri : h t ≤ h s₀ + dist (f (η t)) (f (η s₀)) := by
            simpa [h, dist_comm (f (η s₀)) (f (η t))] using
              dist_triangle (f x) (f (η s₀)) (f (η t))
          have hg_int₁ :=
            hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hL_nn ▸ hs₀_Icc))
          have hg_int₂ := hg_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hL_nn ▸ hs₀_Icc)
            (uIcc_of_le hL_nn ▸ ht_Icc))
          have hconst_le : ∫ _ in s₀..t, (C * w (η s₀) + ε) ≤ ∫ u in s₀..t, g u :=
            intervalIntegral.integral_mono_on hst.le intervalIntegrable_const hg_int₂ fun u hu ↦ by
              have hcw := hr₂ ⟨hs₀_Icc.1.trans hu.1, hu.2.trans ht_Icc.2⟩ (by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2, ht.2])
              rw [Real.dist_eq] at hcw
              have hsub := (abs_lt.mp hcw).1
              simp only [g]; linarith
          have hF_split := intervalIntegral.integral_add_adjacent_intervals hg_int₁ hg_int₂
          have hint_c : ∫ _ in s₀..t, (C * w (η s₀) + ε) = (C * w (η s₀) + ε) * (t - s₀) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          have hhs₀ : h s₀ ≤ F s₀ := hs₀_S.2 s₀ ⟨hs₀_Icc.1, le_rfl⟩
          linarith⟩
      linarith [le_csSup hbdd hs₀_add_mem]
    have hFL : F L = C * curveWeightIntegral w γ + 2 * ε * L := by
      simp only [F, g]
      rw [intervalIntegral.integral_add
          ((intervalIntegrable_comp_naturalParameterization hw hγ).const_mul C)
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_comm L (2 * ε), curveWeightIntegral_def]
    have hfinal : h L ≤ F L := (hs₀_eq_L ▸ hs₀_S).2 L ⟨hL_nn, le_rfl⟩
    simpa [h, hηL, hFL] using hfinal
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h1 := hε_bound (δ / (2 * (L + 1))) (div_pos hδ (by positivity))
  have h2 : 2 * (δ / (2 * (L + 1))) * L ≤ δ := by
    rw [show 2 * (δ / (2 * (L + 1))) * L = δ * (L / (L + 1)) by field_simp]
    exact mul_le_of_le_one_right hδ.le ((div_le_one (by linarith)).mpr (by linarith))
  linarith

/-- **Fundamental integration theorem for `TauCeti.localLipschitzConstant` via weighted distance**:
if $\mathrm{Lip}\, f(z) \le C\,w(z)$ everywhere for a continuous nonnegative weight $w$ and
$C \ge 0$, and $x$ is joined to $y$ by a rectifiable curve, then
$\mathrm{dist}(f(x), f(y)) \le C\,d_w(x, y)$. -/
theorem dist_le_mul_weightedDist_of_localLipschitzConstant_le {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {f : X → Y} {w : X → ℝ} (hw : Continuous w)
    (hw_nn : ∀ z, 0 ≤ w z) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ z, TauCeti.localLipschitzConstant f z ≤ ENNReal.ofReal (C * w z))
    {x y : X} (hne : ∃ γ : ℝ → X, IsRectifiableCurveJoining γ x y) :
    dist (f x) (f y) ≤ C * weightedDist w x y := by
  rw [← weightedDist_const_mul hC]
  exact le_weightedDist hne fun γ hγ ↦ by
    rw [curveWeightIntegral_const_mul]
    exact dist_le_mul_curveWeightIntegral_of_localLipschitzConstant_le hw hw_nn hC hLip hγ

end LocalLipschitzIntegration

/-! ### Fréchet derivative norm and local Lipschitz constant -/

section FrechetLocalLipschitz

/-- Restricting a map $f : X \to Y$ to an open subset $D \subseteq X$ leaves its local Lipschitz
constant unchanged at every point of $D$. -/
theorem localLipschitzConstant_subtype_of_isOpen {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {D : Set X} (hD : IsOpen D) (f : X → Y) (x : D) :
    TauCeti.localLipschitzConstant (fun y : D ↦ f y.val) x =
      TauCeti.localLipschitzConstant f x.val := by
  have himg : Subtype.val '' ({x}ᶜ : Set D) = ({x.val}ᶜ : Set X) ∩ D := by
    ext z; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_inter_iff]
    exact ⟨fun ⟨y, hyx, hyz⟩ ↦ ⟨fun h ↦ hyx (Subtype.ext (hyz.trans h)), hyz ▸ y.property⟩,
      fun ⟨hzx, hzD⟩ ↦ ⟨⟨z, hzD⟩, fun h ↦ hzx (congrArg Subtype.val h), rfl⟩⟩
  have hmap : Filter.map (Subtype.val : D → X) (𝓝[≠] x) = 𝓝[≠] x.val := by
    rw [nhdsWithin, Filter.map_inf Subtype.val_injective,
      hD.isOpenEmbedding_subtypeVal.map_nhds_eq x, Filter.map_principal, himg, ← nhdsWithin,
      inter_comm, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hD.mem_nhds x.property))]
  rw [TauCeti.localLipschitzConstant_def, TauCeti.localLipschitzConstant_def, ← hmap]
  exact Filter.limsup_comp (fun y ↦ edist (f y) (f x.val) / edist y x.val) Subtype.val (𝓝[≠] x)

/-- **Fréchet derivative norm equals local Lipschitz constant**: if $f : E \to F$ has Fréchet
derivative $f' : E \to_L[\mathbb{k}] F$ at $x$, then
`TauCeti.localLipschitzConstant f x = ‖f'‖ₑ`. -/
theorem localLipschitzConstant_eq_enorm_fderiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {f' : E →L[𝕜] F} {x : E} (hf : HasFDerivAt f f' x) :
    TauCeti.localLipschitzConstant f x = ‖f'‖ₑ := by
  have hupper : TauCeti.localLipschitzConstant f x ≤ ‖f'‖ₑ := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    have hle : TauCeti.localLipschitzConstant f x ≤ ENNReal.ofReal (‖f'‖ + ε) := by
      refine TauCeti.localLipschitzConstant_le_of_eventually_le ?_
      filter_upwards [nhdsWithin_le_nhds (hf.isLittleO.bound hε_pos)] with y hy
      have hdist : dist (f y) (f x) ≤ (‖f'‖ + ε) * dist y x := by
        rw [dist_eq_norm, dist_eq_norm]
        calc ‖f y - f x‖ = ‖f' (y - x) + (f y - f x - f' (y - x))‖ := by abel_nf
          _ ≤ ‖f' (y - x)‖ + ‖f y - f x - f' (y - x)‖ := norm_add_le _ _
          _ ≤ ‖f'‖ * ‖y - x‖ + (ε : ℝ) * ‖y - x‖ := add_le_add (f'.le_opNorm _) hy
          _ = (‖f'‖ + ε) * ‖y - x‖ := by ring
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hdist
    exact hle.trans_eq <| by
      rw [ENNReal.ofReal_add (norm_nonneg f') hε_pos.le, ofReal_norm, ENNReal.ofReal_coe_nnreal]
  refine le_antisymm hupper ?_
  set L := (TauCeti.localLipschitzConstant f x).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : ENNReal.ofReal L = TauCeti.localLipschitzConstant f x :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top eNorm_ne_top hupper)
  rw [← hL_eq, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal <| ContinuousLinearMap.opNorm_le_bound f' hL_nn fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set ε' := ε / (2 * ‖v‖)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hε'_pos : 0 < ε' := div_pos hε (mul_pos two_pos hv_pos)
    have hlip_lt : TauCeti.localLipschitzConstant f x < ENNReal.ofReal (L + ε') := by
      rw [← hL_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hev₁ := eventually_dist_le_of_localLipschitzConstant_lt (by linarith) hlip_lt
    obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one 𝕜
    have hy_tend : Tendsto (fun n : ℕ ↦ x + (c ^ n) • v) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := x)).add
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1).smul (tendsto_const_nhds (x := v)))
    obtain ⟨n, hn₁, hn₂⟩ :=
      ((hy_tend.eventually hev₁).and (hy_tend.eventually (hf.isLittleO.bound hε'_pos))).exists
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at hn₁
    rw [add_sub_cancel_left, norm_smul] at hn₂
    have htri : ‖c ^ n‖ * ‖f' v‖ ≤
        ‖f (x + (c ^ n) • v) - f x‖ + ‖f (x + (c ^ n) • v) - f x - f' ((c ^ n) • v)‖ := by
      rw [← norm_smul, ← map_smul]
      calc ‖f' ((c ^ n) • v)‖
          = ‖(f (x + (c ^ n) • v) - f x) - (f (x + (c ^ n) • v) - f x - f' ((c ^ n) • v))‖ := by
            abel_nf
        _ ≤ _ := norm_sub_le _ _
    have hdiv := le_of_mul_le_mul_left
      (show ‖c ^ n‖ * ‖f' v‖ ≤ ‖c ^ n‖ * ((L + 2 * ε') * ‖v‖) by linarith)
      (by rw [norm_pow]; exact pow_pos hc0 n)
    have hε_eq : (L + 2 * ε') * ‖v‖ = L * ‖v‖ + ε := by simp only [ε']; field_simp
    linarith

/-- For a map $f : E \to F$ differentiable at $x$, `TauCeti.localLipschitzConstant f x` equals the
extended operator norm `‖fderiv 𝕜 f x‖ₑ`. -/
theorem localLipschitzConstant_eq_enorm_fderiv' {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} (hf : DifferentiableAt 𝕜 f x) :
    TauCeti.localLipschitzConstant f x = ‖fderiv 𝕜 f x‖ₑ :=
  localLipschitzConstant_eq_enorm_fderiv hf.hasFDerivAt

/-- For a map $f : E \to F$ differentiable at $x$, `(TauCeti.localLipschitzConstant f x).toReal`
equals the real operator norm `‖fderiv 𝕜 f x‖`. -/
theorem toReal_localLipschitzConstant_eq_norm_fderiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} (hf : DifferentiableAt 𝕜 f x) :
    (TauCeti.localLipschitzConstant f x).toReal = ‖fderiv 𝕜 f x‖ := by
  rw [localLipschitzConstant_eq_enorm_fderiv' hf, toReal_eNorm]

/-- On an open subset $D \subseteq E$, the local Lipschitz constant of the subtype restriction
$y \mapsto f(y)$ at $x \in D$ equals `‖f'‖ₑ` whenever `HasFDerivAt f f' x.1`. -/
theorem localLipschitzConstant_subtype_eq_enorm_fderiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {D : Set E} (hD : IsOpen D) {f : E → F} {f' : E →L[𝕜] F} {x : D}
    (hf : HasFDerivAt f f' x.val) :
    TauCeti.localLipschitzConstant (fun y : D ↦ f y.val) x = ‖f'‖ₑ := by
  rw [localLipschitzConstant_subtype_of_isOpen hD f x, localLipschitzConstant_eq_enorm_fderiv hf]

end FrechetLocalLipschitz

/-! ### Concrete nontrivial witnesses on `ℝ` -/

section ConcreteWitnesses

/-- The boundary distance on $(0, \infty) \subset \mathbb{R}$ is a weight on `Ioi (0 : ℝ)`. -/
theorem isWeight_boundaryDist_Ioi_zero :
    IsWeight (fun x : Ioi (0 : ℝ) ↦ boundaryDist (Ioi (0 : ℝ)) x.val) :=
  isWeight_boundaryDist_subtype isOpen_Ioi ⟨0, by simp⟩

/-- Along the affine segment from $a$ to $b$ in $\mathbb{R}$ ($a \le b$), the curve weight integral
of $w : \mathbb{R} \to \mathbb{R}$ equals $\int_a^b w(u)\,du$. -/
theorem curveWeightIntegral_lineMap_real (w : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    curveWeightIntegral w (AffineMap.lineMap a b) = ∫ u in a..b, w u := by
  have hseg := TauCeti.isGeodesicSegment_lineMap a b
  have hspeed : HasConstantSpeedOnWith (AffineMap.lineMap a b) (Icc 0 1) (b - a).toNNReal := by
    rw [hasConstantSpeedOnWith_iff_ordered]
    intro s hs t ht hst
    rw [inter_eq_right.mpr (Icc_subset_Icc hs.1 ht.2), hseg.eVariationOn_eq_edist hs ht hst,
      edist_dist, hseg.dist_eq s hs t ht, Real.dist_eq, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hst), neg_sub,
      Real.coe_toNNReal _ (sub_nonneg.mpr hab), mul_comm]
  rw [curveWeightIntegral_eq_mul_integral_of_hasConstantSpeedOnWith w hspeed,
    Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · simp_rw [show ∀ t : ℝ, AffineMap.lineMap a b t = (b - a) * t + a from fun t ↦ by
      rw [AffineMap.lineMap_apply_ring']; ring]
    rw [intervalIntegral.integral_comp_mul_add (f := w) (sub_ne_zero.mpr hlt.ne'),
      mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul,
      mul_inv_cancel_left₀ (sub_pos.mpr hlt).ne']

/-- On $\mathbb{R}$, the unit-weight distance $d_1(a, b)$ equals $\mathrm{dist}(a, b)$. -/
theorem weightedDist_one_real (a b : ℝ) :
    weightedDist (fun _ : ℝ ↦ (1 : ℝ)) a b = dist a b := by
  have hseg := TauCeti.isGeodesicSegment_lineMap a b
  have hrec : IsRectifiableCurveJoining (AffineMap.lineMap a b) a b :=
    ⟨hseg.isCurveJoining, by rw [BoundedVariationOn, hseg.eVariationOn_eq]; exact edist_ne_top a b⟩
  refine le_antisymm ?_ (dist_le_weightedDist_one ⟨_, hrec⟩)
  calc weightedDist (fun _ : ℝ ↦ (1 : ℝ)) a b
      ≤ curveWeightIntegral (fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap a b) :=
        weightedDist_le_curveWeightIntegral (fun _ ↦ zero_le_one) hrec
    _ = (eVariationOn (AffineMap.lineMap a b) (Icc 0 1)).toReal := curveWeightIntegral_one _
    _ = dist a b := by rw [hseg.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- Nontrivial non-constant weighted distance witness on $\mathbb{R}$: for the strictly positive
weight $w(x) = x^2 + 1$, $d_w(0, 1) = 4/3$. -/
theorem weightedDist_sq_add_one_zero_one :
    weightedDist (fun x : ℝ ↦ x ^ 2 + 1) 0 1 = 4 / 3 := by
  let w : ℝ → ℝ := fun x ↦ x ^ 2 + 1
  have hw : IsWeight w := ⟨by fun_prop, fun x ↦ by positivity⟩
  have hseg := TauCeti.isGeodesicSegment_lineMap (0 : ℝ) 1
  have hrec : IsRectifiableCurveJoining (AffineMap.lineMap (0 : ℝ) 1) 0 1 :=
    ⟨hseg.isCurveJoining, by rw [BoundedVariationOn, hseg.eVariationOn_eq]; exact edist_ne_top _ _⟩
  have hupper : weightedDist w 0 1 ≤ 4 / 3 := by
    calc weightedDist w 0 1
        ≤ curveWeightIntegral w (AffineMap.lineMap 0 1) :=
          weightedDist_le_curveWeightIntegral hw.nonneg hrec
      _ = ∫ u in (0 : ℝ)..1, (u ^ 2 + 1) := curveWeightIntegral_lineMap_real w zero_le_one
      _ = (∫ u in (0 : ℝ)..1, u ^ 2) + ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_add
            ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 2).intervalIntegrable 0 1)
            intervalIntegrable_const
      _ = 4 / 3 := by rw [integral_pow]; norm_num
  have hlower : 4 / 3 ≤ weightedDist w 0 1 := by
    let f : ℝ → ℝ := fun x ↦ x ^ 3 / 3 + x
    have hf_lip : ∀ z : ℝ, TauCeti.localLipschitzConstant f z ≤ ENNReal.ofReal (1 * w z) := by
      intro z
      have hderiv : HasDerivAt f (w z) z := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * z ^ 2) z := by
          simpa using hasDerivAt_pow 3 z
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (z ^ 2) z := by
          convert h1.div_const 3 using 1; ring
        exact h2.add (hasDerivAt_id z)
      rw [localLipschitzConstant_eq_enorm_fderiv hderiv.hasFDerivAt, one_mul, eNorm_eq_nnNorm,
        ← ENNReal.ofReal_coe_nnreal, ContinuousLinearMap.nnNorm_toSpanSingleton]
      simp [Real.norm_of_nonneg (hw.nonneg z)]
    have hbound := dist_le_mul_weightedDist_of_localLipschitzConstant_le hw.continuous hw.nonneg
      zero_le_one hf_lip ⟨_, hrec⟩
    rw [one_mul, show dist (f 0) (f 1) = 4 / 3 by simp only [f, Real.dist_eq]; norm_num] at hbound
    exact hbound
  exact le_antisymm hupper hlower

/-- Concrete local Lipschitz constant witness on $\mathbb{R}$: for $f(t) = t^2$,
`TauCeti.localLipschitzConstant f x = ‖2 * x‖ₑ`. -/
theorem localLipschitzConstant_sq_real (x : ℝ) :
    TauCeti.localLipschitzConstant (fun t : ℝ ↦ t ^ 2) x = ‖2 * x‖ₑ := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  rw [localLipschitzConstant_eq_enorm_fderiv hderiv.hasFDerivAt, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
    ContinuousLinearMap.nnNorm_toSpanSingleton]

/-- Concrete open-subset witness on $(0, \infty) \subset \mathbb{R}$: the subtype restriction of
$t \mapsto t^2$ has local Lipschitz constant `‖2 * x.1‖ₑ`. -/
theorem localLipschitzConstant_subtype_sq_Ioi (x : Ioi (0 : ℝ)) :
    TauCeti.localLipschitzConstant (fun t : Ioi (0 : ℝ) ↦ t.val ^ 2) x = ‖2 * x.val‖ₑ := by
  rw [localLipschitzConstant_subtype_of_isOpen isOpen_Ioi (fun t : ℝ ↦ t ^ 2) x,
    localLipschitzConstant_sq_real]

end ConcreteWitnesses

end

end PaperLib.Metric
