module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Global Local Slopes, Weak $L^1$ Tail Functionals, and Average Lipschitz Seminorms

This module formalizes the global difference-quotient local slope
(`PaperLib.Metric.globalLocalSlope`), the extended global Lipschitz seminorm
(`PaperLib.Metric.eLipschitzSeminorm`), Hagelstein's weak-$L^1$ tail functional
(`PaperLib.MeasureTheory.eWeakL1Norm` and `PaperLib.MeasureTheory.realWeakL1Norm`), and the strong
and weak average Lipschitz seminorms (`PaperLib.MeasureTheory.strongAvgLipschitz` and
`PaperLib.MeasureTheory.weakAvgLipschitz`) of Ashlagi, Gottlieb, and Kontorovich.

On any metric space `X` and pseudometric space `Y`, `PaperLib.Metric.globalLocalSlope f : X → ℝ≥0∞`
is proved to be lower semicontinuous—and hence Borel measurable—for *every* map `f : X → Y` without
any continuity or measurability assumption on `f`. This universal measurability yields an
unconditional strong triangle inequality for `PaperLib.MeasureTheory.strongAvgLipschitz` on
arbitrary maps into seminormed additive commutative groups, alongside Hagelstein's factor-`2`
quasi-triangle inequality for `PaperLib.MeasureTheory.weakAvgLipschitz` and the probability-measure
hierarchy `weakAvgLipschitz f μ ≤ strongAvgLipschitz f μ ≤ eLipschitzSeminorm f`. Explicit witnesses
on `unitInterval` (`x ↦ (x : ℝ)` and `x ↦ Real.sqrt (x : ℝ)`) demonstrate both sharpness of the
hierarchy (`1 = 1 = 1`) and strict separation of all three functionals (`1 < 2 < ⊤`).

## Main declarations

* `PaperLib.Metric.globalLocalSlope`, `PaperLib.Metric.globalLocalSlope_def`,
  `PaperLib.Metric.eLipschitzSeminorm`, `PaperLib.Metric.eLipschitzSeminorm_def`: global
  difference-quotient local slope and extended global Lipschitz seminorm in `ℝ≥0∞`.
* `PaperLib.Metric.edist_div_le_globalLocalSlope`,
  `PaperLib.Metric.edist_le_globalLocalSlope_mul_edist`, `PaperLib.Metric.globalLocalSlope_le_iff`,
  `PaperLib.Metric.eLipschitzSeminorm_le_iff`, `PaperLib.Metric.eLipschitzSeminorm_eq_sInf`,
  `PaperLib.Metric.globalLocalSlope_le_of_lipschitzWith`,
  `PaperLib.Metric.eLipschitzSeminorm_le_of_lipschitzWith`,
  `PaperLib.Metric.lipschitzWith_of_eLipschitzSeminorm_le`,
  `PaperLib.Metric.eLipschitzSeminorm_lt_top_iff_isLipschitz`,
  `PaperLib.Metric.toReal_eLipschitzSeminorm_eq_lipschitzSeminorm`,
  `PaperLib.Metric.globalLocalSlope_real_eq_iSup`: order characterizations, infimum duality, and
  bridges to `LipschitzWith`, `Metric.IsLipschitz`, and `Metric.lipschitzSeminorm`.
* `PaperLib.Metric.globalLocalSlope_const`, `PaperLib.Metric.eLipschitzSeminorm_const`,
  `PaperLib.Metric.globalLocalSlope_neg`, `PaperLib.Metric.eLipschitzSeminorm_neg`,
  `PaperLib.Metric.globalLocalSlope_add_const`, `PaperLib.Metric.eLipschitzSeminorm_add_const`,
  `PaperLib.Metric.globalLocalSlope_const_smul`, `PaperLib.Metric.eLipschitzSeminorm_const_smul`,
  `PaperLib.Metric.globalLocalSlope_add_le`, `PaperLib.Metric.eLipschitzSeminorm_add_le`: seminorm
  calculus into seminormed additive groups and normed scalar modules.
* `PaperLib.Metric.lowerSemicontinuous_globalLocalSlope`,
  `PaperLib.Metric.measurable_globalLocalSlope`: universal lower semicontinuity and Borel
  measurability of `PaperLib.Metric.globalLocalSlope` on metric spaces.
* `PaperLib.MeasureTheory.eWeakL1Norm`, `PaperLib.MeasureTheory.realWeakL1Norm`,
  `PaperLib.MeasureTheory.eWeakL1Norm_eq_iSup_gt`, `PaperLib.MeasureTheory.eWeakL1Norm_const_mul`,
  `PaperLib.MeasureTheory.realWeakL1Norm_const_smul`,
  `PaperLib.MeasureTheory.eWeakL1Norm_le_lintegral`, `PaperLib.MeasureTheory.eWeakL1Norm_add_le`,
  `PaperLib.MeasureTheory.realWeakL1Norm_add_le`: weak-$L^1$ tail quasinorms, open-tail
  equivalence, Markov's inequality, and Hagelstein's quasi-triangle inequality.
* `PaperLib.MeasureTheory.strongAvgLipschitz`, `PaperLib.MeasureTheory.weakAvgLipschitz`,
  `PaperLib.MeasureTheory.strongAvgLipschitz_add_le`,
  `PaperLib.MeasureTheory.weakAvgLipschitz_add_le`,
  `PaperLib.MeasureTheory.weakAvgLipschitz_le_strongAvgLipschitz`,
  `PaperLib.MeasureTheory.strongAvgLipschitz_le_eLipschitzSeminorm`: strong and weak average
  Lipschitz functionals, unconditional triangle and quasi-triangle inequalities, and
  probability-space bounds.
* `PaperLib.Metric.eLipschitzSeminorm_unitInterval_coe`,
  `PaperLib.MeasureTheory.strongAvgLipschitz_unitInterval_coe`,
  `PaperLib.MeasureTheory.weakAvgLipschitz_unitInterval_coe`,
  `PaperLib.Metric.eLipschitzSeminorm_unitInterval_sqrt`,
  `PaperLib.MeasureTheory.strongAvgLipschitz_unitInterval_sqrt`,
  `PaperLib.MeasureTheory.strongAvgLipschitz_unitInterval_sqrt_le_two`,
  `PaperLib.MeasureTheory.weakAvgLipschitz_unitInterval_sqrt`: sharpness and separation witnesses
  on `unitInterval`.

## References

* Ariel Elperin, Aryeh Kontorovich, *Bounded variation separates weak and strong average
  Lipschitz*, arXiv:2506.16930 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib

namespace Metric

open _root_.Metric

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The *global difference-quotient local slope* of a map `f : X → Y` between pseudometric spaces
at `x : X`, defined in `ℝ≥0∞` as `⨆ y ∈ ({x}ᶜ : Set X), edist (f x) (f y) / edist x y`. -/
def globalLocalSlope (f : X → Y) (x : X) : ℝ≥0∞ :=
  ⨆ y ∈ ({x}ᶜ : Set X), edist (f x) (f y) / edist x y

/-- Explicit equational unfolding of `PaperLib.Metric.globalLocalSlope`. -/
lemma globalLocalSlope_def (f : X → Y) (x : X) :
    globalLocalSlope f x = ⨆ y ∈ ({x}ᶜ : Set X), edist (f x) (f y) / edist x y := by rfl

/-- The *extended global Lipschitz seminorm* of a map `f : X → Y` between pseudometric spaces,
defined in `ℝ≥0∞` as `⨆ x : X, PaperLib.Metric.globalLocalSlope f x`. -/
def eLipschitzSeminorm (f : X → Y) : ℝ≥0∞ := ⨆ x : X, globalLocalSlope f x

/-- Explicit equational unfolding of `PaperLib.Metric.eLipschitzSeminorm`. -/
lemma eLipschitzSeminorm_def (f : X → Y) :
    eLipschitzSeminorm f = ⨆ x : X, globalLocalSlope f x := by rfl

/-- Pointwise bound of the global local slope by the extended global Lipschitz seminorm. -/
theorem globalLocalSlope_le_eLipschitzSeminorm (f : X → Y) (x : X) :
    globalLocalSlope f x ≤ eLipschitzSeminorm f := le_iSup (globalLocalSlope f) x

/-- Every difference quotient `edist (f x) (f y) / edist x y` (including `y = x`, where `0 / 0 = 0`)
is bounded above by `PaperLib.Metric.globalLocalSlope f x`. -/
theorem edist_div_le_globalLocalSlope (f : X → Y) (x y : X) :
    edist (f x) (f y) / edist x y ≤ globalLocalSlope f x := by
  rcases eq_or_ne y x with rfl | hy
  · simp
  · exact le_iSup₂ (f := fun z (_ : z ∈ ({x}ᶜ : Set X)) ↦ edist (f x) (f z) / edist x z) y hy

/-- Any `K`-Lipschitz map has `PaperLib.Metric.globalLocalSlope f x ≤ K` at every point `x`. -/
theorem globalLocalSlope_le_of_lipschitzWith {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : X) : globalLocalSlope f x ≤ K :=
  iSup₂_le fun y _ ↦ ENNReal.div_le_of_le_mul (hf x y)

/-- Any `K`-Lipschitz map has extended global Lipschitz seminorm at most `K`. -/
theorem eLipschitzSeminorm_le_of_lipschitzWith {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) :
    eLipschitzSeminorm f ≤ K := iSup_le (globalLocalSlope_le_of_lipschitzWith hf)

/-- Every constant map has zero global local slope everywhere. -/
@[simp] theorem globalLocalSlope_const (c : Y) (x : X) :
    globalLocalSlope (fun _ : X ↦ c) x = 0 := by simp [globalLocalSlope_def]

/-- Every constant map has zero extended global Lipschitz seminorm. -/
@[simp] theorem eLipschitzSeminorm_const (c : Y) :
    eLipschitzSeminorm (fun _ : X ↦ c) = 0 := by simp [eLipschitzSeminorm_def]

end PseudoMetricSpace

section MetricSpace

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- Multiplicative difference bound on a metric domain: for every `f : X → Y` and all `x, y : X`,
`edist (f x) (f y) ≤ Metric.globalLocalSlope f x * edist x y`. -/
theorem edist_le_globalLocalSlope_mul_edist (f : X → Y) (x y : X) :
    edist (f x) (f y) ≤ globalLocalSlope f x * edist x y := by
  by_cases hy : y = x
  · subst hy
    simp
  · have h0 : edist x y ≠ 0 := (edist_pos.mpr (Ne.symm hy)).ne'
    have htop : edist x y ≠ ⊤ := edist_ne_top x y
    exact (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop)).mp
      (edist_div_le_globalLocalSlope f x y)

/-- Multiplicative global Lipschitz bound on a metric domain: for every `f : X → Y` and all
`x, y : X`, `edist (f x) (f y) ≤ Metric.eLipschitzSeminorm f * edist x y`. -/
theorem edist_le_eLipschitzSeminorm_mul_edist (f : X → Y) (x y : X) :
    edist (f x) (f y) ≤ eLipschitzSeminorm f * edist x y := by
  refine (edist_le_globalLocalSlope_mul_edist f x y).trans ?_
  gcongr
  exact globalLocalSlope_le_eLipschitzSeminorm f x

/-- Order characterization of `Metric.globalLocalSlope` on a metric domain. -/
theorem globalLocalSlope_le_iff {f : X → Y} {x : X} {L : ℝ≥0∞} :
    globalLocalSlope f x ≤ L ↔ ∀ y : X, edist (f x) (f y) ≤ L * edist x y := by
  refine ⟨fun h y ↦ (edist_le_globalLocalSlope_mul_edist f x y).trans (by gcongr), fun h ↦ ?_⟩
  exact iSup₂_le fun y _ ↦ ENNReal.div_le_of_le_mul (h y)

/-- Order characterization of `Metric.eLipschitzSeminorm` on a metric domain:
`eLipschitzSeminorm f ≤ L` if and only if `L` is a global extended Lipschitz constant for `f`. -/
theorem eLipschitzSeminorm_le_iff {f : X → Y} {L : ℝ≥0∞} :
    eLipschitzSeminorm f ≤ L ↔ ∀ x y : X, edist (f x) (f y) ≤ L * edist x y := by
  rw [eLipschitzSeminorm_def, iSup_le_iff]
  simp_rw [globalLocalSlope_le_iff]

/-- Infimum duality on a metric domain: `Metric.eLipschitzSeminorm f` equals the infimum in `ℝ≥0∞`
of all extended Lipschitz constants of `f`. -/
theorem eLipschitzSeminorm_eq_sInf (f : X → Y) :
    eLipschitzSeminorm f = sInf {L : ℝ≥0∞ | ∀ x y : X, edist (f x) (f y) ≤ L * edist x y} :=
  le_antisymm (le_sInf fun _ hL ↦ eLipschitzSeminorm_le_iff.mpr hL)
    (sInf_le (eLipschitzSeminorm_le_iff.mp le_rfl))

/-- On a metric domain, bounding `Metric.eLipschitzSeminorm f` by `K : ℝ≥0` yields
`LipschitzWith K f`. -/
theorem lipschitzWith_of_eLipschitzSeminorm_le {f : X → Y} {K : ℝ≥0}
    (h : eLipschitzSeminorm f ≤ K) : LipschitzWith K f :=
  fun x y ↦ eLipschitzSeminorm_le_iff.mp h x y

/-- On a metric domain, `Metric.eLipschitzSeminorm f < ⊤` if and only if `Metric.IsLipschitz f`. -/
theorem eLipschitzSeminorm_lt_top_iff_isLipschitz {f : X → Y} :
    eLipschitzSeminorm f < ⊤ ↔ IsLipschitz f := by
  rw [isLipschitz_iff]
  refine ⟨fun h ↦ ⟨(eLipschitzSeminorm f).toNNReal,
    lipschitzWith_of_eLipschitzSeminorm_le (by rw [ENNReal.coe_toNNReal h.ne])⟩, ?_⟩
  rintro ⟨K, hK⟩
  exact (eLipschitzSeminorm_le_of_lipschitzWith hK).trans_lt ENNReal.coe_lt_top

/-- Bridge from the extended Lipschitz seminorm to the optimal real Lipschitz seminorm: on a metric
domain, `(PaperLib.Metric.eLipschitzSeminorm f).toReal = Metric.lipschitzSeminorm f`
unconditionally (both sides evaluate to `0` when `f` is not globally Lipschitz). -/
theorem toReal_eLipschitzSeminorm_eq_lipschitzSeminorm (f : X → Y) :
    (eLipschitzSeminorm f).toReal = lipschitzSeminorm f := by
  by_cases hf : IsLipschitz f
  · have hlt : eLipschitzSeminorm f < ⊤ := eLipschitzSeminorm_lt_top_iff_isLipschitz.mpr hf
    have hle₁ : (eLipschitzSeminorm f).toReal ≤ lipschitzSeminorm f := by
      have hlip := eLipschitzSeminorm_le_of_lipschitzWith hf.lipschitzWith_lipschitzSeminorm
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top hlip).trans_eq (ENNReal.coe_toReal _)
    have hle₂ : lipschitzSeminorm f ≤ (eLipschitzSeminorm f).toReal := by
      have hlip : LipschitzWith (eLipschitzSeminorm f).toNNReal f :=
        lipschitzWith_of_eLipschitzSeminorm_le (by rw [ENNReal.coe_toNNReal hlt.ne])
      exact (lipschitzSeminorm_le_coe hlip).trans_eq
        (ENNReal.coe_toNNReal_eq_toReal (eLipschitzSeminorm f))
    exact le_antisymm hle₁ hle₂
  · have htop : eLipschitzSeminorm f = ⊤ :=
      top_unique (not_lt.mp (mt eLipschitzSeminorm_lt_top_iff_isLipschitz.mp hf))
    rw [htop, ENNReal.toReal_top, lipschitzSeminorm_eq_zero_of_not_isLipschitz hf]

/-- Real-codomain difference-quotient formula for `PaperLib.Metric.globalLocalSlope` on a metric
domain. -/
theorem globalLocalSlope_real_eq_iSup (f : X → ℝ) (x : X) :
    globalLocalSlope f x = ⨆ y ∈ ({x}ᶜ : Set X), ENNReal.ofReal (|f x - f y| / dist x y) := by
  rw [globalLocalSlope_def]
  refine biSup_congr fun y hy ↦ ?_
  have hpos : 0 < dist x y := dist_pos.mpr (Ne.symm hy)
  rw [edist_dist, Real.dist_eq, edist_dist, ENNReal.ofReal_div_of_pos hpos]

/-- **Universal lower semicontinuity of the global local slope**: for *every* map `f : X → Y` from
a metric space into a pseudometric space (with no continuity or measurability assumption on `f`),
`PaperLib.Metric.globalLocalSlope f : X → ℝ≥0∞` is lower semicontinuous. -/
theorem lowerSemicontinuous_globalLocalSlope (f : X → Y) :
    LowerSemicontinuous (globalLocalSlope f) := by
  intro x₀ t ht
  have ht₀ : t < globalLocalSlope f x₀ := ht
  change t < globalLocalSlope f x₀ at ht
  rw [globalLocalSlope_def, lt_iSup_iff] at ht
  obtain ⟨x₁, ht⟩ := ht
  rw [lt_iSup_iff] at ht
  obtain ⟨hx₁, ht⟩ := ht
  have hx₀₁ : 0 < dist x₀ x₁ := dist_pos.mpr (Ne.symm hx₁)
  have hquot : edist (f x₀) (f x₁) / edist x₀ x₁ =
      ENNReal.ofReal (dist (f x₀) (f x₁) / dist x₀ x₁) := by
    rw [edist_dist, edist_dist, ENNReal.ofReal_div_of_pos hx₀₁]
  rw [hquot] at ht
  obtain ⟨q, hbq, hqc⟩ := exists_between ht
  have hq_pos : 0 < q := (zero_le : 0 ≤ t).trans_lt hbq
  have hq_ne_top : q ≠ ⊤ := (hqc.trans_le le_top).ne
  let c : ℝ := q.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hq_pos.ne' hq_ne_top
  have hofReal_c : ENNReal.ofReal c = q := ENNReal.ofReal_toReal hq_ne_top
  have hc_lt_div : c < dist (f x₀) (f x₁) / dist x₀ x₁ := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hqc
    rwa [ENNReal.toReal_ofReal (div_nonneg dist_nonneg hx₀₁.le)] at h1
  have hc_mul : c * dist x₀ x₁ < dist (f x₀) (f x₁) := (lt_div_iff₀ hx₀₁).mp hc_lt_div
  let η : ℝ := (dist (f x₀) (f x₁) - c * dist x₀ x₁) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let δ : ℝ := η / (c + 1)
  have hδ_pos : 0 < δ := div_pos hη_pos (by linarith)
  filter_upwards [_root_.Metric.ball_mem_nhds x₀ hδ_pos] with y hy
  rw [_root_.Metric.mem_ball] at hy
  by_cases hyx₀ : y = x₀
  · subst hyx₀
    exact ht₀
  · have hyx₀_pos : 0 < dist y x₀ := dist_pos.mpr hyx₀
    suffices ENNReal.ofReal c < globalLocalSlope f y from (hbq.trans_eq hofReal_c.symm).trans this
    by_cases hcase : η ≤ dist (f y) (f x₀)
    · have hlt_quot : c < dist (f y) (f x₀) / dist y x₀ := by
        have hmul : dist y x₀ * (c + 1) < η := (lt_div_iff₀ (by linarith)).mp hy
        exact (lt_div_iff₀ hyx₀_pos).mpr (by linarith)
      refine ((ENNReal.ofReal_lt_ofReal_iff (hc_pos.trans hlt_quot)).mpr hlt_quot).trans_le ?_
      rw [ENNReal.ofReal_div_of_pos hyx₀_pos, ← edist_dist, ← edist_dist]
      exact edist_div_le_globalLocalSlope f y x₀
    · push Not at hcase
      have hdist_y_x₁ : c * dist x₀ x₁ + η < dist (f y) (f x₁) := by
        have htri := dist_triangle (f x₀) (f y) (f x₁)
        rw [dist_comm (f x₀) (f y)] at htri
        dsimp [η] at hcase ⊢
        linarith
      have hy_ne_x₁ : y ≠ x₁ := by
        rintro rfl
        simp only [dist_self] at hdist_y_x₁
        linarith [mul_nonneg hc_pos.le (dist_nonneg (x := x₀) (y := y))]
      have hyx₁_pos : 0 < dist y x₁ := dist_pos.mpr hy_ne_x₁
      have hc_delta : c * δ < η := by
        dsimp [δ]
        rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
        linarith
      have hlt_quot : c < dist (f y) (f x₁) / dist y x₁ := by
        refine (lt_div_iff₀ hyx₁_pos).mpr ?_
        have htri_x := dist_triangle y x₀ x₁
        have hmul_x : c * dist y x₁ ≤ c * dist y x₀ + c * dist x₀ x₁ := by nlinarith
        have hmul_δ : c * dist y x₀ < c * δ := mul_lt_mul_of_pos_left hy hc_pos
        linarith
      refine ((ENNReal.ofReal_lt_ofReal_iff (hc_pos.trans hlt_quot)).mpr hlt_quot).trans_le ?_
      rw [ENNReal.ofReal_div_of_pos hyx₁_pos, ← edist_dist, ← edist_dist]
      exact edist_div_le_globalLocalSlope f y x₁

/-- **Universal Borel measurability of the global local slope**: on any metric space equipped with
a `σ`-algebra containing all open sets, `Metric.globalLocalSlope f` is measurable for *every* map
`f : X → Y` into a pseudometric space. -/
@[fun_prop]
theorem measurable_globalLocalSlope [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → Y) :
    Measurable (globalLocalSlope f) :=
  (lowerSemicontinuous_globalLocalSlope f).measurable

end MetricSpace

section SeminormedAddCommGroup

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- The zero map into a seminormed additive group has zero global local slope everywhere. -/
@[simp, grind =] theorem globalLocalSlope_zero (x : X) : globalLocalSlope (0 : X → E) x = 0 :=
  globalLocalSlope_const 0 x

/-- The zero map into a seminormed additive group has zero extended global Lipschitz seminorm. -/
@[simp, grind =] theorem eLipschitzSeminorm_zero : eLipschitzSeminorm (0 : X → E) = 0 :=
  eLipschitzSeminorm_const 0

/-- Negation invariance of `Metric.globalLocalSlope`. -/
@[simp, grind =] theorem globalLocalSlope_neg (f : X → E) (x : X) :
    globalLocalSlope (-f) x = globalLocalSlope f x := by
  simp only [globalLocalSlope_def, Pi.neg_apply, edist_neg_neg]

/-- Negation invariance of `Metric.eLipschitzSeminorm`. -/
@[simp, grind =] theorem eLipschitzSeminorm_neg (f : X → E) :
    eLipschitzSeminorm (-f) = eLipschitzSeminorm f := by
  simp only [eLipschitzSeminorm_def, globalLocalSlope_neg]

/-- Translation invariance of `Metric.globalLocalSlope` under adding a constant vector. -/
@[simp] theorem globalLocalSlope_add_const (f : X → E) (c : E) (x : X) :
    globalLocalSlope (fun y ↦ f y + c) x = globalLocalSlope f x := by
  simp only [globalLocalSlope_def, edist_add_right]

/-- Translation invariance of `Metric.eLipschitzSeminorm` under adding a constant vector. -/
@[simp] theorem eLipschitzSeminorm_add_const (f : X → E) (c : E) :
    eLipschitzSeminorm (fun y ↦ f y + c) = eLipschitzSeminorm f := by
  simp only [eLipschitzSeminorm_def, globalLocalSlope_add_const]

/-- Pointwise subadditivity of `Metric.globalLocalSlope` for maps into a seminormed additive
commutative group. -/
theorem globalLocalSlope_add_le (f g : X → E) (x : X) :
    globalLocalSlope (f + g) x ≤ globalLocalSlope f x + globalLocalSlope g x := by
  refine iSup₂_le fun y _ ↦ ?_
  calc edist ((f + g) x) ((f + g) y) / edist x y
    _ ≤ (edist (f x) (f y) + edist (g x) (g y)) / edist x y :=
      ENNReal.div_le_div_right (edist_add_add_le (f x) (g x) (f y) (g y)) (edist x y)
    _ = edist (f x) (f y) / edist x y + edist (g x) (g y) / edist x y :=
      ENNReal.add_div
    _ ≤ globalLocalSlope f x + globalLocalSlope g x :=
      add_le_add (edist_div_le_globalLocalSlope f x y) (edist_div_le_globalLocalSlope g x y)

/-- Subadditivity (triangle inequality) of `Metric.eLipschitzSeminorm` for arbitrary maps into a
seminormed additive commutative group. -/
theorem eLipschitzSeminorm_add_le (f g : X → E) :
    eLipschitzSeminorm (f + g) ≤ eLipschitzSeminorm f + eLipschitzSeminorm g :=
  iSup_le fun x ↦ (globalLocalSlope_add_le f g x).trans
    (add_le_add (globalLocalSlope_le_eLipschitzSeminorm f x)
      (globalLocalSlope_le_eLipschitzSeminorm g x))

/-- Scalar homogeneity of `Metric.globalLocalSlope` under a normed scalar action. -/
@[simp, grind =]
theorem globalLocalSlope_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : X → E) (x : X) :
    globalLocalSlope (c • f) x = ‖c‖ₑ * globalLocalSlope f x := by
  simp only [globalLocalSlope_def, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
    mul_div_assoc, eNorm_eq_nnNorm, ENNReal.mul_iSup]

/-- Scalar homogeneity of `Metric.eLipschitzSeminorm` under a normed scalar action. -/
@[simp, grind =]
theorem eLipschitzSeminorm_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : X → E) :
    eLipschitzSeminorm (c • f) = ‖c‖ₑ * eLipschitzSeminorm f := by
  simp only [eLipschitzSeminorm_def, globalLocalSlope_const_smul, ENNReal.mul_iSup]

end SeminormedAddCommGroup

end Metric

namespace MeasureTheory

open _root_.MeasureTheory

section WeakL1

variable {α : Type*} [MeasurableSpace α]

/-- The *extended weak `L¹` quasinorm* (tail functional) of a function `Z : α → ℝ≥0∞` with respect
to a measure `μ`, defined as
`⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal t * μ {ω | ENNReal.ofReal t ≤ Z ω}`. -/
def eWeakL1Norm (Z : α → ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal t * μ {ω | ENNReal.ofReal t ≤ Z ω}

/-- Explicit equational unfolding of `PaperLib.MeasureTheory.eWeakL1Norm`. -/
lemma eWeakL1Norm_def (Z : α → ℝ≥0∞) (μ : Measure α) :
    eWeakL1Norm Z μ =
      ⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal t * μ {ω | ENNReal.ofReal t ≤ Z ω} := by rfl

/-- The *real weak `L¹` quasiseminorm* of a real-valued function `Z : α → ℝ` with respect to a
measure `μ`, defined via `PaperLib.MeasureTheory.eWeakL1Norm` applied to
`ω ↦ ENNReal.ofReal |Z ω|`. -/
def realWeakL1Norm (Z : α → ℝ) (μ : Measure α) : ℝ≥0∞ :=
  eWeakL1Norm (fun ω ↦ ENNReal.ofReal |Z ω|) μ

/-- Explicit equational unfolding of `PaperLib.MeasureTheory.realWeakL1Norm`. -/
lemma realWeakL1Norm_def (Z : α → ℝ) (μ : Measure α) :
    realWeakL1Norm Z μ = eWeakL1Norm (fun ω ↦ ENNReal.ofReal |Z ω|) μ := by rfl

/-- The zero function in `α → ℝ≥0∞` has weak `L¹` quasinorm `0`. -/
@[simp] theorem eWeakL1Norm_zero (μ : Measure α) : eWeakL1Norm (0 : α → ℝ≥0∞) μ = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun t (ht : 0 < t) ↦ ?_)
  simp [ht.not_ge]

/-- The zero function in `α → ℝ` has real weak `L¹` quasiseminorm `0`. -/
@[simp, grind =] theorem realWeakL1Norm_zero (μ : Measure α) :
    realWeakL1Norm (0 : α → ℝ) μ = 0 := by
  change eWeakL1Norm (fun _ : α ↦ ENNReal.ofReal |(0 : ℝ)|) μ = 0
  simp only [abs_zero, ENNReal.ofReal_zero]
  exact eWeakL1Norm_zero μ

/-- Pointwise monotonicity of `MeasureTheory.eWeakL1Norm`. -/
theorem eWeakL1Norm_mono {Z₁ Z₂ : α → ℝ≥0∞} (h : Z₁ ≤ Z₂) (μ : Measure α) :
    eWeakL1Norm Z₁ μ ≤ eWeakL1Norm Z₂ μ := by
  refine iSup₂_mono fun t _ ↦ ?_
  have hsub : {ω | ENNReal.ofReal t ≤ Z₁ ω} ⊆ {ω | ENNReal.ofReal t ≤ Z₂ ω} :=
    fun ω hω ↦ le_trans hω (h ω)
  exact _root_.mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal t)

/-- Tail bound at any positive threshold `t > 0` in terms of `MeasureTheory.eWeakL1Norm`. -/
theorem mul_measure_ge_le_eWeakL1Norm (Z : α → ℝ≥0∞) (μ : Measure α) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {ω | ENNReal.ofReal t ≤ Z ω} ≤ eWeakL1Norm Z μ :=
  le_iSup₂ (f := fun s (_ : s ∈ Set.Ioi (0 : ℝ)) ↦
    ENNReal.ofReal s * μ {ω | ENNReal.ofReal s ≤ Z ω}) t ht

/-- Order characterization of `MeasureTheory.eWeakL1Norm Z μ ≤ C`. -/
theorem eWeakL1Norm_le_iff {Z : α → ℝ≥0∞} {μ : Measure α} {C : ℝ≥0∞} :
    eWeakL1Norm Z μ ≤ C ↔
      ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {ω | ENNReal.ofReal t ≤ Z ω} ≤ C :=
  iSup₂_le_iff

/-- Equivalence of closed-tail (`Z ω ≥ t`) and open-tail (`Z ω > t`) definitions of
`MeasureTheory.eWeakL1Norm`, valid without measurability assumptions on `Z`. -/
theorem eWeakL1Norm_eq_iSup_gt (Z : α → ℝ≥0∞) (μ : Measure α) :
    eWeakL1Norm Z μ =
      ⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal t * μ {ω | ENNReal.ofReal t < Z ω} := by
  refine le_antisymm ?_ (iSup₂_mono fun t _ ↦ ?_)
  · refine eWeakL1Norm_le_iff.mpr fun t ht ↦ ?_
    have hsup_t : ENNReal.ofReal t = ⨆ s ∈ Set.Ioo (0 : ℝ) t, ENNReal.ofReal s := by
      refine le_antisymm ?_ (iSup₂_le fun s hs ↦ ENNReal.ofReal_le_ofReal hs.2.le)
      refine le_of_forall_lt fun q hq ↦ ?_
      rcases eq_or_lt_of_le (zero_le : 0 ≤ q) with hq0 | hq_pos
      · rw [← hq0]
        have hmid : t / 2 ∈ Set.Ioo (0 : ℝ) t := ⟨half_pos ht, half_lt_self ht⟩
        exact (ENNReal.ofReal_pos.mpr hmid.1).trans_le
          (le_iSup₂ (f := fun s (_ : s ∈ Set.Ioo (0 : ℝ) t) ↦ ENNReal.ofReal s) (t / 2) hmid)
      · have hq_ne_top : q ≠ ⊤ := (hq.trans_le le_top).ne
        have hqt : q.toReal < t := by
          have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hq
          rwa [ENNReal.toReal_ofReal ht.le] at h1
        have hq_nonneg : 0 ≤ q.toReal := ENNReal.toReal_nonneg
        let s : ℝ := (q.toReal + t) / 2
        have hs : s ∈ Set.Ioo (0 : ℝ) t := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
        have hqs : q < ENNReal.ofReal s := by
          rw [← ENNReal.ofReal_toReal hq_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hs.1).mpr (by dsimp [s]; linarith)
        exact hqs.trans_le
          (le_iSup₂ (f := fun u (_ : u ∈ Set.Ioo (0 : ℝ) t) ↦ ENNReal.ofReal u) s hs)
    conv_lhs => lhs; rw [hsup_t]
    rw [ENNReal.iSup_mul]
    refine iSup_le fun s ↦ ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hs ↦ ?_
    have hsub : {ω | ENNReal.ofReal t ≤ Z ω} ⊆ {ω | ENNReal.ofReal s < Z ω} := fun ω hω ↦
      ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hs.2).trans_le hω
    exact (_root_.mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal s)).trans
      (le_iSup₂ (f := fun u (_ : u ∈ Set.Ioi (0 : ℝ)) ↦
        ENNReal.ofReal u * μ {ω | ENNReal.ofReal u < Z ω}) s hs.1)
  · have hsub : {ω | ENNReal.ofReal t < Z ω} ⊆ {ω | ENNReal.ofReal t ≤ Z ω} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω ⊢
      exact hω.le
    exact _root_.mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal t)

/-- Unconditional positive homogeneity of `MeasureTheory.eWeakL1Norm` for all `c : ℝ≥0∞`
(including `c = 0` and `c = ⊤`). -/
@[simp]
theorem eWeakL1Norm_const_mul (c : ℝ≥0∞) (Z : α → ℝ≥0∞) (μ : Measure α) :
    eWeakL1Norm (fun ω ↦ c * Z ω) μ = c * eWeakL1Norm Z μ := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_mul]
    exact eWeakL1Norm_zero μ
  rcases eq_or_ne c ⊤ with rfl | hctop
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ eWeakL1Norm Z μ) with hZ0 | hZpos
    · rw [← hZ0, mul_zero]
      have hnull_n : ∀ n : ℕ, μ {ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ Z ω} = 0 := by
        intro n
        have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hle := (mul_measure_ge_le_eWeakL1Norm Z μ hn_pos).trans hZ0.symm.le
        exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left
          (ENNReal.ofReal_pos.mpr hn_pos).ne'
      have hpos_eq : {ω | 0 < Z ω} ⊆ ⋃ n : ℕ, {ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ Z ω} := by
        intro ω hω
        rcases eq_or_ne (Z ω) ⊤ with htop | hntop
        · exact mem_iUnion.mpr ⟨0, by simp [htop]⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hω.ne' hntop)
          refine mem_iUnion.mpr ⟨n, ?_⟩
          rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal hntop]
          exact ENNReal.ofReal_le_ofReal hn.le
      have hnull_pos : μ {ω | 0 < Z ω} = 0 :=
        measure_mono_null hpos_eq (measure_iUnion_null hnull_n)
      refine nonpos_iff_eq_zero.mp (eWeakL1Norm_le_iff.mpr fun t ht ↦ ?_)
      have hsub : {ω | ENNReal.ofReal t ≤ ⊤ * Z ω} ⊆ {ω | 0 < Z ω} := by
        intro ω hω
        rw [mem_ofPred_eq] at hω ⊢
        by_contra hnot
        simp only [nonpos_iff_eq_zero.mp (not_lt.mp hnot), mul_zero] at hω
        exact (ENNReal.ofReal_pos.mpr ht).not_ge hω
      simp [measure_mono_null hsub hnull_pos]
    · rw [ENNReal.top_mul hZpos.ne']
      rw [eWeakL1Norm_def, lt_iSup_iff] at hZpos
      obtain ⟨t₀, hZpos⟩ := hZpos
      rw [lt_iSup_iff] at hZpos
      obtain ⟨ht₀, hZpos⟩ := hZpos
      have hm₀ : μ {ω | ENNReal.ofReal t₀ ≤ Z ω} ≠ 0 := right_ne_zero_of_mul hZpos.ne'
      have hn_le : ∀ n : ℕ, (n : ℝ≥0∞) * μ {ω | ENNReal.ofReal t₀ ≤ Z ω} ≤
          eWeakL1Norm (fun ω ↦ ⊤ * Z ω) μ := by
        intro n
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hsub : {ω | ENNReal.ofReal t₀ ≤ Z ω} ⊆
            {ω | ENNReal.ofReal ((n : ℝ) + 1) ≤ ⊤ * Z ω} := by
          intro ω hω
          have hz : Z ω ≠ 0 := ((ENNReal.ofReal_pos.mpr ht₀).trans_le hω).ne'
          simp [ENNReal.top_mul hz]
        have hcast : (n : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast]
          exact le_self_add
        exact (mul_le_mul' hcast (measure_mono hsub)).trans (mul_measure_ge_le_eWeakL1Norm _ μ hn1)
      refine top_unique ?_
      conv_lhs => rw [← ENNReal.top_mul hm₀, ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
      exact iSup_le hn_le
  · let r : ℝ := c.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hc0 hctop
    have hcr : ENNReal.ofReal r = c := ENNReal.ofReal_toReal hctop
    refine le_antisymm (eWeakL1Norm_le_iff.mpr fun t ht ↦ ?_) ?_
    · have htr : 0 < t / r := div_pos ht hr_pos
      have ht_eq : ENNReal.ofReal t = c * ENNReal.ofReal (t / r) := by
        rw [← hcr, ← ENNReal.ofReal_mul hr_pos.le, mul_div_cancel₀ t hr_pos.ne']
      have hset : {ω | ENNReal.ofReal t ≤ c * Z ω} = {ω | ENNReal.ofReal (t / r) ≤ Z ω} := by
        ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, ht_eq, ENNReal.mul_le_mul_iff_right hc0 hctop]
      rw [hset, ht_eq, mul_assoc]
      exact _root_.mul_le_mul_right (mul_measure_ge_le_eWeakL1Norm Z μ htr) c
    · rw [eWeakL1Norm_def, ENNReal.mul_iSup]
      refine iSup_le fun u ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hu ↦ ?_
      have hru : 0 < r * u := mul_pos hr_pos hu
      have hru_eq : ENNReal.ofReal (r * u) = c * ENNReal.ofReal u := by
        rw [ENNReal.ofReal_mul hr_pos.le, hcr]
      have hset : {ω | ENNReal.ofReal u ≤ Z ω} = {ω | ENNReal.ofReal (r * u) ≤ c * Z ω} := by
        ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, hru_eq, ENNReal.mul_le_mul_iff_right hc0 hctop]
      rw [hset, ← mul_assoc, ← hru_eq]
      exact mul_measure_ge_le_eWeakL1Norm (fun ω ↦ c * Z ω) μ hru

/-- Absolute homogeneity of `MeasureTheory.realWeakL1Norm` under real scalar multiplication. -/
@[simp, grind =] theorem realWeakL1Norm_const_smul (c : ℝ) (Z : α → ℝ) (μ : Measure α) :
    realWeakL1Norm (c • Z) μ = ENNReal.ofReal |c| * realWeakL1Norm Z μ := by
  simp only [realWeakL1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul]
  rw [funext fun ω ↦ ENNReal.ofReal_mul (abs_nonneg c) (q := |Z ω|), eWeakL1Norm_const_mul]

/-- **Markov's inequality** in weak-`L¹` form: for any `μ`-almost everywhere measurable function
`Z : α → ℝ≥0∞`, `MeasureTheory.eWeakL1Norm Z μ ≤ ∫⁻ ω, Z ω ∂μ`. -/
theorem eWeakL1Norm_le_lintegral {Z : α → ℝ≥0∞} {μ : Measure α} (hZ : AEMeasurable Z μ) :
    eWeakL1Norm Z μ ≤ ∫⁻ ω, Z ω ∂μ :=
  eWeakL1Norm_le_iff.mpr fun t _ ↦ mul_meas_ge_le_lintegral₀ hZ (ENNReal.ofReal t)

/-- **Hagelstein's weak-`L¹` quasi-triangle inequality** on `ℝ≥0∞`: for arbitrary functions
`Z₁, Z₂ : α → ℝ≥0∞` (without measurability assumptions),
`eWeakL1Norm (Z₁ + Z₂) μ ≤ 2 * (eWeakL1Norm Z₁ μ + eWeakL1Norm Z₂ μ)`. -/
theorem eWeakL1Norm_add_le (Z₁ Z₂ : α → ℝ≥0∞) (μ : Measure α) :
    eWeakL1Norm (Z₁ + Z₂) μ ≤ 2 * (eWeakL1Norm Z₁ μ + eWeakL1Norm Z₂ μ) := by
  refine eWeakL1Norm_le_iff.mpr fun t ht ↦ ?_
  let s : ℝ := t / 2
  have hs : 0 < s := half_pos ht
  have hsub : {ω | ENNReal.ofReal t ≤ (Z₁ + Z₂) ω} ⊆
      {ω | ENNReal.ofReal s ≤ Z₁ ω} ∪ {ω | ENNReal.ofReal s ≤ Z₂ ω} := by
    intro ω hω
    by_contra hnot
    rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_le, not_le] at hnot
    have hsum : Z₁ ω + Z₂ ω < ENNReal.ofReal s + ENNReal.ofReal s :=
      ENNReal.add_lt_add hnot.1 hnot.2
    have hts : ENNReal.ofReal s + ENNReal.ofReal s = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_add hs.le hs.le]
      dsimp [s]
      ring_nf
    exact (hsum.trans_eq hts).not_ge hω
  have ht2s : ENNReal.ofReal t = 2 * ENNReal.ofReal s := by
    have h2 : t = 2 * s := by dsimp [s]; ring
    rw [h2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hunion : μ {ω | ENNReal.ofReal t ≤ (Z₁ + Z₂) ω} ≤
      μ {ω | ENNReal.ofReal s ≤ Z₁ ω} + μ {ω | ENNReal.ofReal s ≤ Z₂ ω} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have htail₁ := mul_measure_ge_le_eWeakL1Norm Z₁ μ hs
  have htail₂ := mul_measure_ge_le_eWeakL1Norm Z₂ μ hs
  calc ENNReal.ofReal t * μ {ω | ENNReal.ofReal t ≤ (Z₁ + Z₂) ω}
    _ = (2 * ENNReal.ofReal s) * μ {ω | ENNReal.ofReal t ≤ (Z₁ + Z₂) ω} := by rw [ht2s]
    _ ≤ (2 * ENNReal.ofReal s) *
          (μ {ω | ENNReal.ofReal s ≤ Z₁ ω} + μ {ω | ENNReal.ofReal s ≤ Z₂ ω}) := by gcongr
    _ = 2 * (ENNReal.ofReal s * μ {ω | ENNReal.ofReal s ≤ Z₁ ω} +
          ENNReal.ofReal s * μ {ω | ENNReal.ofReal s ≤ Z₂ ω}) := by ring
    _ ≤ 2 * (eWeakL1Norm Z₁ μ + eWeakL1Norm Z₂ μ) := by gcongr

/-- **Hagelstein's weak-`L¹` quasi-triangle inequality** for real-valued functions (without
measurability assumptions). -/
theorem realWeakL1Norm_add_le (Z₁ Z₂ : α → ℝ) (μ : Measure α) :
    realWeakL1Norm (Z₁ + Z₂) μ ≤ 2 * (realWeakL1Norm Z₁ μ + realWeakL1Norm Z₂ μ) := by
  refine (eWeakL1Norm_mono (fun ω ↦ ?_) μ).trans
    (eWeakL1Norm_add_le (fun ω ↦ ENNReal.ofReal |Z₁ ω|) (fun ω ↦ ENNReal.ofReal |Z₂ ω|) μ)
  simp only [Pi.add_apply]
  exact (ENNReal.ofReal_le_ofReal (abs_add_le (Z₁ ω) (Z₂ ω))).trans_eq
    (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))

end WeakL1

section AvgLipschitzPseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]

/-- The *strong average Lipschitz seminorm* of a map `f : X → Y` with respect to a measure `μ` on
`X`, defined as the lower Lebesgue integral `∫⁻ x, Metric.globalLocalSlope f x ∂μ`. -/
def strongAvgLipschitz (f : X → Y) (μ : Measure X) : ℝ≥0∞ := ∫⁻ x, Metric.globalLocalSlope f x ∂μ

/-- Explicit equational unfolding of `PaperLib.MeasureTheory.strongAvgLipschitz`. -/
lemma strongAvgLipschitz_def (f : X → Y) (μ : Measure X) :
    strongAvgLipschitz f μ = ∫⁻ x, Metric.globalLocalSlope f x ∂μ := by rfl

/-- The *weak average Lipschitz quasiseminorm* of a map `f : X → Y` with respect to a measure `μ`
on `X`, defined as `PaperLib.MeasureTheory.eWeakL1Norm (PaperLib.Metric.globalLocalSlope f) μ`. -/
def weakAvgLipschitz (f : X → Y) (μ : Measure X) : ℝ≥0∞ :=
  eWeakL1Norm (Metric.globalLocalSlope f) μ

/-- Explicit equational unfolding of `PaperLib.MeasureTheory.weakAvgLipschitz`. -/
lemma weakAvgLipschitz_def (f : X → Y) (μ : Measure X) :
    weakAvgLipschitz f μ = eWeakL1Norm (Metric.globalLocalSlope f) μ := by rfl

/-- Every constant map has zero strong average Lipschitz seminorm. -/
@[simp] theorem strongAvgLipschitz_const (c : Y) (μ : Measure X) :
    strongAvgLipschitz (fun _ : X ↦ c) μ = 0 := by simp [strongAvgLipschitz_def]

/-- Every constant map has zero weak average Lipschitz quasiseminorm. -/
@[simp] theorem weakAvgLipschitz_const (c : Y) (μ : Measure X) :
    weakAvgLipschitz (fun _ : X ↦ c) μ = 0 := by
  rw [weakAvgLipschitz_def, funext (Metric.globalLocalSlope_const c)]
  exact eWeakL1Norm_zero μ

/-- On a probability space, `MeasureTheory.strongAvgLipschitz f μ` is bounded above by the global
extended Lipschitz seminorm `Metric.eLipschitzSeminorm f`. -/
theorem strongAvgLipschitz_le_eLipschitzSeminorm (f : X → Y) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    strongAvgLipschitz f μ ≤ Metric.eLipschitzSeminorm f := by
  calc strongAvgLipschitz f μ
    _ ≤ ∫⁻ _ : X, Metric.eLipschitzSeminorm f ∂μ :=
      lintegral_mono (Metric.globalLocalSlope_le_eLipschitzSeminorm f)
    _ = Metric.eLipschitzSeminorm f := by simp

end AvgLipschitzPseudoMetric

section AvgLipschitzSeminormedGroup

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]

/-- Negation invariance of `MeasureTheory.strongAvgLipschitz`. -/
@[simp, grind =] theorem strongAvgLipschitz_neg (f : X → E) (μ : Measure X) :
    strongAvgLipschitz (-f) μ = strongAvgLipschitz f μ := by
  simp only [strongAvgLipschitz_def, Metric.globalLocalSlope_neg]

/-- Negation invariance of `MeasureTheory.weakAvgLipschitz`. -/
@[simp, grind =] theorem weakAvgLipschitz_neg (f : X → E) (μ : Measure X) :
    weakAvgLipschitz (-f) μ = weakAvgLipschitz f μ := by
  rw [weakAvgLipschitz_def, weakAvgLipschitz_def, funext (Metric.globalLocalSlope_neg f)]

/-- Translation invariance of `MeasureTheory.strongAvgLipschitz` under adding a constant vector. -/
@[simp] theorem strongAvgLipschitz_add_const (f : X → E) (c : E) (μ : Measure X) :
    strongAvgLipschitz (fun x ↦ f x + c) μ = strongAvgLipschitz f μ := by
  simp only [strongAvgLipschitz_def, Metric.globalLocalSlope_add_const]

/-- Translation invariance of `MeasureTheory.weakAvgLipschitz` under adding a constant vector. -/
@[simp] theorem weakAvgLipschitz_add_const (f : X → E) (c : E) (μ : Measure X) :
    weakAvgLipschitz (fun x ↦ f x + c) μ = weakAvgLipschitz f μ := by
  rw [weakAvgLipschitz_def, weakAvgLipschitz_def, funext (Metric.globalLocalSlope_add_const f c)]

/-- Scalar homogeneity of `MeasureTheory.strongAvgLipschitz` under a normed scalar action. -/
@[simp, grind =] theorem strongAvgLipschitz_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : X → E) (μ : Measure X) :
    strongAvgLipschitz (c • f) μ = ‖c‖ₑ * strongAvgLipschitz f μ := by
  simp only [strongAvgLipschitz_def, Metric.globalLocalSlope_const_smul]
  exact lintegral_const_mul' ‖c‖ₑ (Metric.globalLocalSlope f) eNorm_ne_top

/-- Scalar homogeneity of `MeasureTheory.weakAvgLipschitz` under a normed scalar action. -/
@[simp, grind =] theorem weakAvgLipschitz_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : X → E) (μ : Measure X) :
    weakAvgLipschitz (c • f) μ = ‖c‖ₑ * weakAvgLipschitz f μ := by
  rw [weakAvgLipschitz_def, weakAvgLipschitz_def,
    funext (Metric.globalLocalSlope_const_smul c f), eWeakL1Norm_const_mul]

/-- Quasi-triangle inequality for `MeasureTheory.weakAvgLipschitz`: for arbitrary maps
`f, g : X → E` into a seminormed additive group (with no measurability assumptions),
`weakAvgLipschitz (f + g) μ ≤ 2 * (weakAvgLipschitz f μ + weakAvgLipschitz g μ)`. -/
theorem weakAvgLipschitz_add_le (f g : X → E) (μ : Measure X) :
    weakAvgLipschitz (f + g) μ ≤ 2 * (weakAvgLipschitz f μ + weakAvgLipschitz g μ) :=
  (eWeakL1Norm_mono (Metric.globalLocalSlope_add_le f g) μ).trans
    (eWeakL1Norm_add_le (Metric.globalLocalSlope f) (Metric.globalLocalSlope g) μ)

end AvgLipschitzSeminormedGroup

section AvgLipschitzMetricSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Unconditional triangle inequality for `MeasureTheory.strongAvgLipschitz`**: on any metric
space whose `σ`-algebra contains the open sets, `strongAvgLipschitz (f + g) μ ≤
strongAvgLipschitz f μ + strongAvgLipschitz g μ` for *arbitrary* maps `f, g : X → E` into a
seminormed additive commutative group (without measurability or continuity assumptions on `f` or
`g`). -/
theorem strongAvgLipschitz_add_le {E : Type*} [SeminormedAddCommGroup E]
    (f g : X → E) (μ : Measure X) :
    strongAvgLipschitz (f + g) μ ≤ strongAvgLipschitz f μ + strongAvgLipschitz g μ := by
  calc strongAvgLipschitz (f + g) μ
    _ ≤ ∫⁻ x, (Metric.globalLocalSlope f x + Metric.globalLocalSlope g x) ∂μ :=
      lintegral_mono (Metric.globalLocalSlope_add_le f g)
    _ = strongAvgLipschitz f μ + strongAvgLipschitz g μ :=
      lintegral_add_left (Metric.measurable_globalLocalSlope f) (Metric.globalLocalSlope g)

/-- On any metric space whose `σ`-algebra contains the open sets, the weak average Lipschitz
quasiseminorm is unconditionally bounded above by the strong average Lipschitz seminorm. -/
theorem weakAvgLipschitz_le_strongAvgLipschitz {Y : Type*} [PseudoMetricSpace Y]
    (f : X → Y) (μ : Measure X) :
    weakAvgLipschitz f μ ≤ strongAvgLipschitz f μ :=
  eWeakL1Norm_le_lintegral (Metric.measurable_globalLocalSlope f).aemeasurable

end AvgLipschitzMetricSpace

end MeasureTheory

/-! ### Sharpness and Separation Witnesses on `unitInterval` -/

section UnitIntervalWitnesses

open _root_.MeasureTheory PaperLib.MeasureTheory

/-- At every point `x : unitInterval`, the canonical inclusion `unitInterval → ℝ` has global local
slope equal to `1`. -/
@[simp] theorem Metric.globalLocalSlope_unitInterval_coe (x : unitInterval) :
    Metric.globalLocalSlope (fun y : unitInterval ↦ (y : ℝ)) x = 1 := by
  refine le_antisymm
    (Metric.globalLocalSlope_le_of_lipschitzWith (LipschitzWith.subtypeVal unitInterval) x) ?_
  by_cases hx0 : x = 0
  · have h10 : (1 : unitInterval) ≠ x := hx0 ▸ one_ne_zero
    have hquot : edist (x : ℝ) ((1 : unitInterval) : ℝ) / edist x (1 : unitInterval) = 1 :=
      ENNReal.div_self (edist_pos.mpr h10.symm).ne' (edist_ne_top x 1)
    exact hquot.symm.trans_le
      (Metric.edist_div_le_globalLocalSlope (fun y : unitInterval ↦ (y : ℝ)) x 1)
  · have hquot : edist (x : ℝ) ((0 : unitInterval) : ℝ) / edist x (0 : unitInterval) = 1 :=
      ENNReal.div_self (edist_pos.mpr hx0).ne' (edist_ne_top x 0)
    exact hquot.symm.trans_le
      (Metric.edist_div_le_globalLocalSlope (fun y : unitInterval ↦ (y : ℝ)) x 0)

/-- The canonical inclusion `unitInterval → ℝ` has extended global Lipschitz seminorm `1`. -/
@[simp] theorem Metric.eLipschitzSeminorm_unitInterval_coe :
    Metric.eLipschitzSeminorm (fun x : unitInterval ↦ (x : ℝ)) = 1 := by
  simp [Metric.eLipschitzSeminorm_def]

/-- With respect to uniform Lebesgue `volume` on `unitInterval`, the canonical inclusion
`unitInterval → ℝ` has strong average Lipschitz seminorm `1`. -/
@[simp] theorem MeasureTheory.strongAvgLipschitz_unitInterval_coe :
    strongAvgLipschitz (fun x : unitInterval ↦ (x : ℝ)) volume = 1 := by
  simp [strongAvgLipschitz_def]

/-- With respect to uniform Lebesgue `volume` on `unitInterval`, the canonical inclusion
`unitInterval → ℝ` has weak average Lipschitz quasiseminorm `1`. -/
@[simp] theorem MeasureTheory.weakAvgLipschitz_unitInterval_coe :
    weakAvgLipschitz (fun x : unitInterval ↦ (x : ℝ)) volume = 1 := by
  refine le_antisymm ((weakAvgLipschitz_le_strongAvgLipschitz _ volume).trans_eq
    strongAvgLipschitz_unitInterval_coe) ?_
  simpa [weakAvgLipschitz_def] using mul_measure_ge_le_eWeakL1Norm
    (Metric.globalLocalSlope (fun x : unitInterval ↦ (x : ℝ))) volume zero_lt_one

/-- At the left endpoint `0 : unitInterval`, the square-root map `x ↦ Real.sqrt (x : ℝ)` has
infinite global local slope. -/
@[simp] theorem Metric.globalLocalSlope_unitInterval_sqrt_zero :
    Metric.globalLocalSlope (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) 0 = ⊤ := by
  rw [eq_top_iff, ← ENNReal.iSup_natCast]
  refine iSup_le fun n ↦ ?_
  let m : ℝ := (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  have hm_sq : 1 ≤ m ^ 2 := by dsimp [m]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let y : unitInterval := ⟨1 / m ^ 2, ⟨by positivity, (div_le_one (by positivity)).mpr hm_sq⟩⟩
  have h0_coe : ((0 : unitInterval) : ℝ) = 0 := rfl
  have hdist : dist (0 : unitInterval) y = 1 / m ^ 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, h0_coe, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hsqrt_y : Real.sqrt (y : ℝ) = 1 / m := by
    simpa [y, one_div] using Real.sqrt_sq hm_pos.le
  have hnum : edist (Real.sqrt ((0 : unitInterval) : ℝ)) (Real.sqrt (y : ℝ)) =
      ENNReal.ofReal (1 / m) := by
    rw [edist_dist, Real.dist_eq, h0_coe, Real.sqrt_zero, hsqrt_y, zero_sub, abs_neg,
      abs_of_pos (by positivity)]
  have hquot : edist (Real.sqrt ((0 : unitInterval) : ℝ)) (Real.sqrt (y : ℝ)) /
      edist (0 : unitInterval) y = ENNReal.ofReal m := by
    rw [hnum, edist_dist, hdist, ← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1; field_simp
  have hcast : (n : ℝ≥0∞) ≤ ENNReal.ofReal m := by
    dsimp [m]; rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast]
    exact le_self_add
  exact (hcast.trans_eq hquot.symm).trans
    (Metric.edist_div_le_globalLocalSlope (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) 0 y)

/-- At every strictly positive `x : unitInterval`, the square-root map `y ↦ Real.sqrt (y : ℝ)` has
exact global local slope `ENNReal.ofReal ((Real.sqrt (x : ℝ))⁻¹)`. -/
theorem Metric.globalLocalSlope_unitInterval_sqrt_of_pos {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Metric.globalLocalSlope (fun y : unitInterval ↦ Real.sqrt (y : ℝ)) x =
      ENNReal.ofReal ((Real.sqrt (x : ℝ))⁻¹) := by
  have hsqrt_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx
  rw [Metric.globalLocalSlope_real_eq_iSup]
  refine le_antisymm (iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · have hsum_pos : 0 < Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ) :=
      add_pos_of_pos_of_nonneg hsqrt_pos (Real.sqrt_nonneg _)
    have hdiff : |(x : ℝ) - (y : ℝ)| =
        |Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)| * (Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ)) := by
      calc |(x : ℝ) - (y : ℝ)| = |Real.sqrt (x : ℝ) ^ 2 - Real.sqrt (y : ℝ) ^ 2| := by
            rw [Real.sq_sqrt hx.le, Real.sq_sqrt y.property.1]
        _ = |(Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)) *
              (Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ))| := by ring_nf
        _ = |Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)| *
              (Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ)) := by rw [abs_mul, abs_of_pos hsum_pos]
    have hdist_pos : 0 < dist x y := dist_pos.mpr (Ne.symm hy)
    have hdist_eq : dist x y = |(x : ℝ) - (y : ℝ)| := Real.dist_eq _ _
    have hsub_ne : |Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)| ≠ 0 := fun h0 ↦ by
      rw [hdist_eq, hdiff, h0, zero_mul] at hdist_pos; exact lt_irrefl 0 hdist_pos
    rw [hdist_eq, hdiff, div_mul_eq_div_div, div_self hsub_ne, one_div]
    exact inv_anti₀ hsqrt_pos (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · have h0_mem : (0 : unitInterval) ∈ ({x}ᶜ : Set unitInterval) := fun h0 ↦
      hx.ne' (congrArg Subtype.val h0).symm
    have h0_coe : ((0 : unitInterval) : ℝ) = 0 := rfl
    have hquot : |Real.sqrt (x : ℝ) - Real.sqrt ((0 : unitInterval) : ℝ)| /
        dist x (0 : unitInterval) = (Real.sqrt (x : ℝ))⁻¹ := by
      rw [Subtype.dist_eq, Real.dist_eq, h0_coe, Real.sqrt_zero, sub_zero, sub_zero,
        abs_of_pos hsqrt_pos, abs_of_pos hx]
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hx.le]
      rw [div_mul_eq_div_div, div_self hsqrt_pos.ne', one_div]
    rw [← hquot]
    exact le_iSup₂ (f := fun y (_ : y ∈ ({x}ᶜ : Set unitInterval)) ↦
      ENNReal.ofReal (|Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)| / dist x y)) 0 h0_mem

/-- The square-root map on `unitInterval` is not globally Lipschitz: its extended global Lipschitz
seminorm is `⊤`. -/
@[simp] theorem Metric.eLipschitzSeminorm_unitInterval_sqrt :
    Metric.eLipschitzSeminorm (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) = ⊤ :=
  top_unique <| Metric.globalLocalSlope_unitInterval_sqrt_zero.symm.trans_le
    (Metric.globalLocalSlope_le_eLipschitzSeminorm _ 0)

/-- Exact strong average Lipschitz evaluation for the square-root cusp on `unitInterval`:
`strongAvgLipschitz (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) volume = 2`. -/
@[simp]
theorem MeasureTheory.strongAvgLipschitz_unitInterval_sqrt :
    strongAvgLipschitz (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) volume = 2 := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-1 / 2 : ℝ))
  have hae : Metric.globalLocalSlope (fun y : unitInterval ↦ Real.sqrt (y : ℝ)) =ᵐ[volume]
      fun x : unitInterval ↦ g (x : ℝ) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨({0}ᶜ : Set unitInterval), ?_, fun x hx ↦ ?_⟩
    · rw [mem_ae_iff, compl_compl]
      exact measure_singleton (0 : unitInterval)
    · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 fun h ↦ hx (Subtype.ext h.symm)
      rw [Metric.globalLocalSlope_unitInterval_sqrt_of_pos hx_pos]
      dsimp [g]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx_pos.le]
      congr 1
      ring
  have hg_meas : Measurable g := by fun_prop
  have hint_ivl : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_ivl
  have hnn_ioc : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ t ^ (-1 / 2 : ℝ) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _
  calc strongAvgLipschitz (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) volume
    _ = ∫⁻ x : unitInterval, g (x : ℝ) ∂volume := lintegral_congr_ae hae
    _ = ∫⁻ t in Set.Icc (0 : ℝ) 1, g t ∂volume :=
      unitInterval.measurePreserving_subtypeVal.lintegral_comp hg_meas
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, g t ∂volume :=
      setLIntegral_congr Ioc_ae_eq_Icc.symm
    _ = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hint_ioc hnn_ioc).symm
    _ = ENNReal.ofReal (∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
    _ = 2 := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
      have hval : ((1 : ℝ) ^ (-1 / 2 + 1 : ℝ) - (0 : ℝ) ^ (-1 / 2 + 1 : ℝ)) / (-1 / 2 + 1 : ℝ) =
          2 := by norm_num
      rw [hval, ENNReal.ofReal_ofNat]

/-- Upper bound `strongAvgLipschitz (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) volume ≤ 2`. -/
theorem MeasureTheory.strongAvgLipschitz_unitInterval_sqrt_le_two :
    strongAvgLipschitz (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) volume ≤ 2 :=
  strongAvgLipschitz_unitInterval_sqrt.le

/-- Finiteness of the strong average Lipschitz seminorm of the square-root map on `unitInterval`,
witnessing strict separation from `Metric.eLipschitzSeminorm = ⊤`. -/
theorem MeasureTheory.strongAvgLipschitz_unitInterval_sqrt_lt_top :
    strongAvgLipschitz (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) volume < ⊤ := by
  rw [strongAvgLipschitz_unitInterval_sqrt]
  exact ENNReal.ofNat_lt_top

/-- Exact weak average Lipschitz evaluation for the square-root cusp on `unitInterval`:
`weakAvgLipschitz (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) volume = 1`, witnessing strict
separation `weakAvgLipschitz < strongAvgLipschitz < eLipschitzSeminorm` (`1 < 2 < ⊤`). -/
@[simp] theorem MeasureTheory.weakAvgLipschitz_unitInterval_sqrt :
    weakAvgLipschitz (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) volume = 1 := by
  let f : unitInterval → ℝ := fun x ↦ Real.sqrt (x : ℝ)
  refine le_antisymm (eWeakL1Norm_le_iff.mpr fun t ht ↦ ?_) ?_
  · rcases le_or_gt t 1 with ht1 | ht1
    · have h1 : ENNReal.ofReal t ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal ht1
      have h2 : volume {x : unitInterval | ENNReal.ofReal t ≤ Metric.globalLocalSlope f x} ≤ 1 :=
        (measure_mono (subset_univ _)).trans_eq measure_univ
      exact (mul_le_mul' h1 h2).trans_eq (one_mul 1)
    · let u : unitInterval := ⟨(t ^ 2)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩⟩
      have hsub : {x : unitInterval | ENNReal.ofReal t ≤ Metric.globalLocalSlope f x} ⊆
          Set.Iic u := by
        intro x hx; rw [mem_ofPred_eq] at hx
        by_cases hx0 : x = 0
        · exact hx0 ▸ u.property.1
        · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 fun h ↦ hx0 (Subtype.ext h.symm)
          rw [Metric.globalLocalSlope_unitInterval_sqrt_of_pos hx_pos] at hx
          have hsqrt_le : Real.sqrt (x : ℝ) ≤ t⁻¹ := (le_inv_comm₀ ht (Real.sqrt_pos.mpr hx_pos)).mp
            ((ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hx)
          change (x : ℝ) ≤ (t ^ 2)⁻¹
          calc (x : ℝ) = Real.sqrt (x : ℝ) ^ 2 := (Real.sq_sqrt hx_pos.le).symm
            _ ≤ (t⁻¹) ^ 2 :=
              sq_le_sq' (by linarith [Real.sqrt_nonneg (x : ℝ), inv_nonneg.mpr ht.le]) hsqrt_le
            _ = (t ^ 2)⁻¹ := inv_pow t 2
      calc ENNReal.ofReal t *
            volume {x : unitInterval | ENNReal.ofReal t ≤ Metric.globalLocalSlope f x}
        _ ≤ ENNReal.ofReal t * volume (Set.Iic u) :=
          _root_.mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal t)
        _ = ENNReal.ofReal (t⁻¹) := by
          rw [unitInterval.volume_Iic, ← ENNReal.ofReal_mul ht.le]
          dsimp [u]; congr 1; field_simp
        _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ht1.le)
  · have huniv : {x : unitInterval | ENNReal.ofReal 1 ≤ Metric.globalLocalSlope f x} =
        Set.univ := by
      ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]
      by_cases hx0 : x = 0
      · simp [hx0, f]
      · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 fun h ↦ hx0 (Subtype.ext h.symm)
        rw [Metric.globalLocalSlope_unitInterval_sqrt_of_pos hx_pos]
        exact ENNReal.ofReal_le_ofReal
          ((one_le_inv₀ (Real.sqrt_pos.mpr hx_pos)).mpr (Real.sqrt_le_one.mpr x.property.2))
    have h1 := mul_measure_ge_le_eWeakL1Norm (Metric.globalLocalSlope f) volume zero_lt_one
    rwa [huniv, ENNReal.ofReal_one, measure_univ, mul_one] at h1

end UnitIntervalWitnesses

end PaperLib
