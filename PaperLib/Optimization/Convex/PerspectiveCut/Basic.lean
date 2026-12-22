module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Optimization.Benders.Basic

import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Perspective Cuts and McCormick Linearizations for Semicontinuous Convex Programs

Reusable mixed-integer nonlinear optimization infrastructure over `ℝ` and real normed /
inner-product spaces:

1. **McCormick bilinear linearizations**: the four-inequality McCormick envelope
   `IsBilinearMcCormick` for a binary variable `z` multiplying a bounded continuous variable
   `u ∈ [uLo, uHi]` and its nonnegative specialization `IsBilinearMcCormickNonneg` on `[0, uMax]`,
   envelope validity on the unit box `[0, 1] × [uLo, uHi]`, exact equivalence `w = z * u` for
   binary `z`, and exact capacity-bound linearization `IsBilinearMcCormickNonneg.capBounds_iff`.
2. **Semicontinuous domains and perspective cuts (Frangioni–Gentile / Bestuzheva)**:
   semicontinuous membership `IsSemiContinuousOn` and coordinate box specialization
   `IsSemiContinuousBox` (with its linear linking-inequality characterization), Fréchet-derivative
   perspective cuts `perspectiveCutFDeriv` and inner-product gradient form `perspectiveCutInner`,
   pointwise and epigraph perspective-cut predicates `SatisfiesPerspectiveCut` and
   `SatisfiesPerspectiveCutEpigraph`, domination by `TauCeti.realPerspective`, soundness on
   continuous perspective relaxations, and convex semicontinuous cut validity.
3. **Outer approximation relaxation and exactness**: MINLP semicontinuous feasibility
   `IsMinlpSemiContFeasible`, perspective-cut outer approximation `IsPerspectiveCutOuterFeasible`,
   cut-set antitonicity, full-cut equivalence under `g 0 ≤ 0`, and infimal-value lower bounds and
   exactness over arbitrary joint feasible regions `Ω : Set (Y × E × ℝ)` via
   `PaperLib.Optimization.Benders.Basic`.
4. **Non-vacuity and sharpness witnesses**: concrete binary exactness and fractional relaxation gap
   witnesses for McCormick envelopes (verified privately), strict tightness of perspective cuts over
   standard tangent cuts at `(0, 0)`, single-cut relaxation gap, and the necessity of `g 0 ≤ 0` for
   exactness at the inactive state.

## Main declarations

- **McCormick bilinear linearizations**: `PaperLib.Optimization.IsBilinearMcCormick`,
  `PaperLib.Optimization.isBilinearMcCormick_def`, `PaperLib.Optimization.isBilinearMcCormick_iff`,
  `PaperLib.Optimization.IsBilinearMcCormickNonneg`,
  `PaperLib.Optimization.isBilinearMcCormickNonneg_def`,
  `PaperLib.Optimization.isBilinearMcCormickNonneg_iff`,
  `PaperLib.Optimization.isBilinearMcCormickNonneg_iff_isBilinearMcCormick`,
  `PaperLib.Optimization.isBilinearMcCormick_mul_of_unit_box`,
  `PaperLib.Optimization.IsBilinearMcCormick.bounds_of_unit_box`,
  `PaperLib.Optimization.IsBilinearMcCormick.mem_Icc_of_unit_box`,
  `PaperLib.Optimization.IsBilinearMcCormick.eq_mul_of_isBinary`,
  `PaperLib.Optimization.IsBilinearMcCormickNonneg.eq_mul_of_isBinary`,
  `PaperLib.Optimization.IsBilinearMcCormickNonneg.capBounds_iff`.
- **Semicontinuous domains and perspective cuts**: `PaperLib.Optimization.IsSemiContinuousOn`,
  `PaperLib.Optimization.IsSemiContinuousBox`,
  `PaperLib.Optimization.isSemiContinuousBox_iff_isSemiContinuousOn`,
  `PaperLib.Optimization.isSemiContinuousBox_iff_mul_bounds`,
  `PaperLib.Optimization.perspectiveCutFDeriv`, `PaperLib.Optimization.perspectiveCutInner`,
  `PaperLib.Optimization.perspectiveCutInner_eq_perspectiveCutFDeriv`,
  `PaperLib.Optimization.SatisfiesPerspectiveCut`,
  `PaperLib.Optimization.SatisfiesPerspectiveCutEpigraph`,
  `PaperLib.Optimization.perspectiveCutFDeriv_eq_of_pos`,
  `PaperLib.Optimization.perspectiveCutFDeriv_le_realPerspective`,
  `PaperLib.Optimization.satisfiesPerspectiveCut_of_convexOn`,
  `PaperLib.Optimization.satisfiesPerspectiveCutEpigraph_of_convexOn`,
  `PaperLib.Optimization.satisfiesPerspectiveCut_of_realPerspective_nonpos`.
- **Outer approximation relaxation & exactness**: `PaperLib.Optimization.IsMinlpSemiContFeasible`,
  `PaperLib.Optimization.IsPerspectiveCutOuterFeasible`,
  `PaperLib.Optimization.isPerspectiveCutOuterFeasible_of_isMinlpSemiContFeasible`,
  `PaperLib.Optimization.IsPerspectiveCutOuterFeasible.mono`,
  `PaperLib.Optimization.isPerspectiveCutOuterFeasible_iff_isMinlpSemiContFeasible_of_zero_le`,
  `PaperLib.Optimization.sInf_perspectiveOuter_le_sInf_minlp`,
  `PaperLib.Optimization.sInf_perspectiveOuter_mono_cuts`,
  `PaperLib.Optimization.isMinOn_minlp_of_perspectiveOuter`,
  `PaperLib.Optimization.sInf_minlp_eq_sInf_perspectiveOuter_of_feasible`.
- **Non-vacuity & sharpness witnesses**:
  `PaperLib.Optimization.perspectiveCut_strictly_tighter_than_tangent_at_zero`,
  `PaperLib.Optimization.perspectiveCut_single_cut_relaxation_gap`,
  `PaperLib.Optimization.perspectiveCut_requires_g_zero_le_zero`
  (McCormick envelope witnesses are verified privately).

## References

* Saba Ghasemi Naraghi, Zheyu Jiang, *Stochastic Optimization of Global Agrochemical Supply
  Chains with Risk Management: Modeling and Reformulation*, arXiv:2401.12348 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Optimization (IsBinary isBinary_zero isBinary_one)

namespace PaperLib.Optimization

/-! ### 1. McCormick bilinear linearizations -/

section McCormickBilinear

/-- McCormick bilinear envelope constraints linearizing `w = z * u` for `z ∈ [0, 1]` and
`u ∈ [uLo, uHi]`: `uLo * z ≤ w`, `w ≤ uHi * z`, `u - uHi * (1 - z) ≤ w`, and
`w ≤ u - uLo * (1 - z)`. -/
@[expose]
def IsBilinearMcCormick (z u w uLo uHi : ℝ) : Prop :=
  uLo * z ≤ w ∧ w ≤ uHi * z ∧ u - uHi * (1 - z) ≤ w ∧ w ≤ u - uLo * (1 - z)

lemma isBilinearMcCormick_def (z u w uLo uHi : ℝ) :
    IsBilinearMcCormick z u w uLo uHi =
      (uLo * z ≤ w ∧ w ≤ uHi * z ∧ u - uHi * (1 - z) ≤ w ∧ w ≤ u - uLo * (1 - z)) := rfl

@[grind =]
lemma isBilinearMcCormick_iff (z u w uLo uHi : ℝ) :
    IsBilinearMcCormick z u w uLo uHi ↔
      uLo * z ≤ w ∧ w ≤ uHi * z ∧ u - uHi * (1 - z) ≤ w ∧ w ≤ u - uLo * (1 - z) := Iff.rfl

/-- Nonnegative specialization of the McCormick bilinear linearization for `u ∈ [0, uMax]`:
`0 ≤ w`, `w ≤ uMax * z`, `u - uMax * (1 - z) ≤ w`, and `w ≤ u`. -/
@[expose]
def IsBilinearMcCormickNonneg (z u w uMax : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ uMax * z ∧ u - uMax * (1 - z) ≤ w ∧ w ≤ u

lemma isBilinearMcCormickNonneg_def (z u w uMax : ℝ) :
    IsBilinearMcCormickNonneg z u w uMax =
      (0 ≤ w ∧ w ≤ uMax * z ∧ u - uMax * (1 - z) ≤ w ∧ w ≤ u) := rfl

@[grind =]
lemma isBilinearMcCormickNonneg_iff (z u w uMax : ℝ) :
    IsBilinearMcCormickNonneg z u w uMax ↔
      0 ≤ w ∧ w ≤ uMax * z ∧ u - uMax * (1 - z) ≤ w ∧ w ≤ u := Iff.rfl

/-- `IsBilinearMcCormickNonneg z u w uMax` coincides with `IsBilinearMcCormick z u w 0 uMax`. -/
theorem isBilinearMcCormickNonneg_iff_isBilinearMcCormick (z u w uMax : ℝ) :
    IsBilinearMcCormickNonneg z u w uMax ↔ IsBilinearMcCormick z u w 0 uMax := by
  simp [isBilinearMcCormickNonneg_iff, isBilinearMcCormick_iff]

/-- Validity of the McCormick envelope on the unit box `[0, 1] × [uLo, uHi]`: the true product
`z * u` satisfies `IsBilinearMcCormick z u (z * u) uLo uHi`. -/
theorem isBilinearMcCormick_mul_of_unit_box {z u uLo uHi : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (huLo : uLo ≤ u) (huHi : u ≤ uHi) :
    IsBilinearMcCormick z u (z * u) uLo uHi := by
  have hz1' : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- McCormick relaxation bounds on the unit box `[0, 1] × [uLo, uHi]`: any feasible
`(z, u, w)` satisfies `uLo * z ≤ w` and `w ≤ uHi * z`, together with box-consistency
inequalities `uLo * z ≤ uHi * z` and `u - uHi * (1 - z) ≤ u - uLo * (1 - z)`. -/
theorem IsBilinearMcCormick.bounds_of_unit_box {z u w uLo uHi : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (huLo : uLo ≤ u) (huHi : u ≤ uHi)
    (h : IsBilinearMcCormick z u w uLo uHi) :
    uLo * z ≤ w ∧ w ≤ uHi * z ∧ uLo * z ≤ uHi * z ∧
      u - uHi * (1 - z) ≤ u - uLo * (1 - z) :=
  ⟨h.1, h.2.1, mul_le_mul_of_nonneg_right (huLo.trans huHi) hz0,
    sub_le_sub_left (mul_le_mul_of_nonneg_right (huLo.trans huHi) (sub_nonneg.mpr hz1)) u⟩

/-- If `uLo ≤ 0 ≤ uHi` and `z ≤ 1`, then any McCormick-feasible `w` stays in `[uLo, uHi]`. -/
theorem IsBilinearMcCormick.mem_Icc_of_unit_box {z u w uLo uHi : ℝ}
    (hz1 : z ≤ 1) (huLo : uLo ≤ 0) (huHi : 0 ≤ uHi)
    (h : IsBilinearMcCormick z u w uLo uHi) :
    uLo ≤ w ∧ w ≤ uHi := by
  have h1 : uLo * (1 - z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg huLo (sub_nonneg.mpr hz1)
  have h2 : 0 ≤ uHi * (1 - z) := mul_nonneg huHi (sub_nonneg.mpr hz1)
  exact ⟨by linarith [h.1], by linarith [h.2.1]⟩

/-- Exactness of the McCormick bilinear linearization for binary `z`: whenever `IsBinary z` and
`u ∈ [uLo, uHi]`, `IsBilinearMcCormick z u w uLo uHi ↔ w = z * u`. -/
theorem IsBilinearMcCormick.eq_mul_of_isBinary {z u w uLo uHi : ℝ}
    (hz : IsBinary z) (huLo : uLo ≤ u) (huHi : u ≤ uHi) :
    IsBilinearMcCormick z u w uLo uHi ↔ w = z * u := by
  rw [isBilinearMcCormick_iff]
  rcases hz with rfl | rfl
  · constructor
    · intro h; linarith
    · rintro rfl; constructor <;> [norm_num; constructor <;> [norm_num; constructor <;> linarith]]
  · constructor
    · intro h; linarith
    · rintro rfl; constructor <;> [linarith; constructor <;> [linarith; constructor <;> norm_num]]

/-- Exactness of the nonnegative McCormick bilinear linearization for binary `z`: whenever
`IsBinary z` and `u ∈ [0, uMax]`, `IsBilinearMcCormickNonneg z u w uMax ↔ w = z * u`. -/
theorem IsBilinearMcCormickNonneg.eq_mul_of_isBinary {z u w uMax : ℝ}
    (hz : IsBinary z) (hu0 : 0 ≤ u) (huMax : u ≤ uMax) :
    IsBilinearMcCormickNonneg z u w uMax ↔ w = z * u := by
  rw [isBilinearMcCormickNonneg_iff_isBilinearMcCormick]
  exact IsBilinearMcCormick.eq_mul_of_isBinary hz hu0 huMax

/-- Exact capacity-bound linearization: for binary `z` and `0 ≤ u ≤ uMax`, bilinear capacity
bounds `cMin * (z * u) ≤ o ≤ cMax * (z * u)` hold if and only if there exists a McCormick
auxiliary variable `w` satisfying `IsBilinearMcCormickNonneg z u w uMax` and
`cMin * w ≤ o ≤ cMax * w`. -/
theorem IsBilinearMcCormickNonneg.capBounds_iff {z u cMin cMax o uMax : ℝ}
    (hz : IsBinary z) (hu0 : 0 ≤ u) (huMax : u ≤ uMax) :
    (cMin * (z * u) ≤ o ∧ o ≤ cMax * (z * u)) ↔
      ∃ w : ℝ, IsBilinearMcCormickNonneg z u w uMax ∧ cMin * w ≤ o ∧ o ≤ cMax * w := by
  constructor
  · rintro ⟨hMin, hMax⟩
    refine ⟨z * u, ?_, hMin, hMax⟩
    exact (IsBilinearMcCormickNonneg.eq_mul_of_isBinary hz hu0 huMax).mpr rfl
  · rintro ⟨w, hmc, hMin, hMax⟩
    have hw : w = z * u := (IsBilinearMcCormickNonneg.eq_mul_of_isBinary hz hu0 huMax).mp hmc
    rw [hw] at hMin hMax
    exact ⟨hMin, hMax⟩

end McCormickBilinear

/-! ### 2. Semicontinuous domains and perspective cuts -/

section SemiContinuousDefs

variable {E : Type*} [Zero E]

/-- Semicontinuous domain constraint on `E × ℝ`: `z ∈ {0, 1}`, `x = 0` when `z = 0`, and
`x ∈ C` when `z = 1`. -/
@[expose]
def IsSemiContinuousOn (C : Set E) (x : E) (z : ℝ) : Prop :=
  IsBinary z ∧ (z = 0 → x = 0) ∧ (z = 1 → x ∈ C)

lemma isSemiContinuousOn_def (C : Set E) (x : E) (z : ℝ) :
    IsSemiContinuousOn C x z = (IsBinary z ∧ (z = 0 → x = 0) ∧ (z = 1 → x ∈ C)) := rfl

@[grind =]
lemma isSemiContinuousOn_iff (C : Set E) (x : E) (z : ℝ) :
    IsSemiContinuousOn C x z ↔ IsBinary z ∧ (z = 0 → x = 0) ∧ (z = 1 → x ∈ C) := Iff.rfl

/-- The inactive pair `(0, 0)` is semicontinuously feasible on every set `C`. -/
theorem isSemiContinuousOn_zero (C : Set E) : IsSemiContinuousOn C (0 : E) 0 :=
  ⟨isBinary_zero, fun _ ↦ rfl, fun h ↦ absurd h zero_ne_one⟩

/-- Any `x ∈ C` paired with `z = 1` satisfies `IsSemiContinuousOn C x 1`. -/
theorem isSemiContinuousOn_of_mem {C : Set E} {x : E} (hx : x ∈ C) :
    IsSemiContinuousOn C x 1 :=
  ⟨isBinary_one, fun h ↦ absurd h one_ne_zero, fun _ ↦ hx⟩

/-- Enlarging the active domain `C₁ ⊆ C₂` preserves `IsSemiContinuousOn`. -/
theorem IsSemiContinuousOn.mono {C₁ C₂ : Set E} (hSub : C₁ ⊆ C₂) {x : E} {z : ℝ}
    (h : IsSemiContinuousOn C₁ x z) : IsSemiContinuousOn C₂ x z :=
  ⟨h.1, h.2.1, fun hz1 ↦ hSub (h.2.2 hz1)⟩

end SemiContinuousDefs

section SemiContinuousBox

variable {ι : Type*}

/-- Coordinatewise semicontinuous box constraint: `z ∈ {0, 1}`, `x = 0` when `z = 0`, and
`l i ≤ x i ≤ u i` for every coordinate `i : ι` when `z = 1`. -/
@[expose]
def IsSemiContinuousBox (l u x : ι → ℝ) (z : ℝ) : Prop :=
  IsBinary z ∧ (z = 0 → x = 0) ∧ (z = 1 → ∀ i, l i ≤ x i ∧ x i ≤ u i)

lemma isSemiContinuousBox_def (l u x : ι → ℝ) (z : ℝ) :
    IsSemiContinuousBox l u x z =
      (IsBinary z ∧ (z = 0 → x = 0) ∧ (z = 1 → ∀ i, l i ≤ x i ∧ x i ≤ u i)) := rfl

@[grind =]
lemma isSemiContinuousBox_iff (l u x : ι → ℝ) (z : ℝ) :
    IsSemiContinuousBox l u x z ↔
      IsBinary z ∧ (z = 0 → x = 0) ∧ (z = 1 → ∀ i, l i ≤ x i ∧ x i ≤ u i) := Iff.rfl

/-- Bridge between coordinatewise `IsSemiContinuousBox` and set-based `IsSemiContinuousOn` on the
box `Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i))`. -/
theorem isSemiContinuousBox_iff_isSemiContinuousOn (l u x : ι → ℝ) (z : ℝ) :
    IsSemiContinuousBox l u x z ↔
      IsSemiContinuousOn (Set.pi Set.univ fun i ↦ Set.Icc (l i) (u i)) x z := by
  simp [isSemiContinuousBox_iff, isSemiContinuousOn_iff, Pi.le_def, forall_and]

/-- Linear linking-inequality characterization of `IsSemiContinuousBox`: for binary `z`,
semicontinuous box membership is equivalent to `l i * z ≤ x i ≤ u i * z` for every `i`. -/
theorem isSemiContinuousBox_iff_mul_bounds (l u x : ι → ℝ) (z : ℝ) :
    IsSemiContinuousBox l u x z ↔ IsBinary z ∧ ∀ i, l i * z ≤ x i ∧ x i ≤ u i * z := by
  rw [isSemiContinuousBox_iff]
  constructor
  · rintro ⟨hz, h0, h1⟩
    refine ⟨hz, fun i ↦ ?_⟩
    rcases hz with rfl | rfl
    · simp [h0 rfl]
    · simpa using h1 rfl i
  · rintro ⟨hz, hb⟩
    refine ⟨hz, fun hz0 ↦ ?_, fun hz1 i ↦ ?_⟩
    · ext i
      have hbi := hb i
      rw [hz0, mul_zero, mul_zero] at hbi
      exact le_antisymm hbi.2 hbi.1
    · have hbi := hb i
      rwa [hz1, mul_one, mul_one] at hbi

end SemiContinuousBox

section PerspectiveCutDefs

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- Fréchet-derivative perspective cut expression
`g'(x̄)(x) + (g(x̄) - g'(x̄)(x̄)) * z` at linearization point `x̄`. -/
@[expose]
def perspectiveCutFDeriv (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar x : E) (z : ℝ) : ℝ :=
  g' xBar x + (g xBar - g' xBar xBar) * z

lemma perspectiveCutFDeriv_def (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar x : E) (z : ℝ) :
    perspectiveCutFDeriv g g' xBar x z = g' xBar x + (g xBar - g' xBar xBar) * z := rfl

@[simp, grind =]
lemma perspectiveCutFDeriv_apply (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar x : E) (z : ℝ) :
    perspectiveCutFDeriv g g' xBar x z = g' xBar x + (g xBar - g' xBar xBar) * z := rfl

/-- At the inactive point `(0, 0)`, every perspective cut evaluates to `0`. -/
@[grind =]
theorem perspectiveCutFDeriv_zero (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar : E) :
    perspectiveCutFDeriv g g' xBar 0 0 = 0 := by
  simp [perspectiveCutFDeriv_apply]

/-- At the linearization point `(x, 1)`, the perspective cut recovers `g x`. -/
@[grind =]
theorem perspectiveCutFDeriv_self_one (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (x : E) :
    perspectiveCutFDeriv g g' x x 1 = g x := by
  simp only [perspectiveCutFDeriv_apply, mul_one]
  ring

/-- Perspective cut feasibility predicate `perspectiveCutFDeriv g g' xBar x z ≤ 0`. -/
@[expose]
def SatisfiesPerspectiveCut (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar x : E) (z : ℝ) : Prop :=
  perspectiveCutFDeriv g g' xBar x z ≤ 0

lemma satisfiesPerspectiveCut_def (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar x : E) (z : ℝ) :
    SatisfiesPerspectiveCut g g' xBar x z = (perspectiveCutFDeriv g g' xBar x z ≤ 0) := rfl

@[simp, grind =]
lemma satisfiesPerspectiveCut_iff (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar x : E) (z : ℝ) :
    SatisfiesPerspectiveCut g g' xBar x z ↔ perspectiveCutFDeriv g g' xBar x z ≤ 0 := Iff.rfl

/-- Epigraph perspective cut predicate `perspectiveCutFDeriv g g' xBar x z ≤ v`. -/
@[expose]
def SatisfiesPerspectiveCutEpigraph (g : E → ℝ) (g' : E → E →L[ℝ] ℝ)
    (xBar x : E) (z v : ℝ) : Prop :=
  perspectiveCutFDeriv g g' xBar x z ≤ v

lemma satisfiesPerspectiveCutEpigraph_def (g : E → ℝ) (g' : E → E →L[ℝ] ℝ)
    (xBar x : E) (z v : ℝ) :
    SatisfiesPerspectiveCutEpigraph g g' xBar x z v =
      (perspectiveCutFDeriv g g' xBar x z ≤ v) := rfl

@[simp, grind =]
lemma satisfiesPerspectiveCutEpigraph_iff (g : E → ℝ) (g' : E → E →L[ℝ] ℝ)
    (xBar x : E) (z v : ℝ) :
    SatisfiesPerspectiveCutEpigraph g g' xBar x z v ↔
      perspectiveCutFDeriv g g' xBar x z ≤ v := Iff.rfl

/-- Pointwise perspective-cut satisfaction is the `v = 0` specialization of epigraph perspective-cut
satisfaction. -/
theorem satisfiesPerspectiveCut_iff_epigraph_zero (g : E → ℝ) (g' : E → E →L[ℝ] ℝ)
    (xBar x : E) (z : ℝ) :
    SatisfiesPerspectiveCut g g' xBar x z ↔
      SatisfiesPerspectiveCutEpigraph g g' xBar x z 0 := Iff.rfl

end PerspectiveCutDefs

section PerspectiveCutGroup

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- At height `z = 1`, `perspectiveCutFDeriv` coincides with the standard first-order tangent
linearization `g(x̄) + g'(x̄)(x - x̄)`. -/
theorem perspectiveCutFDeriv_one (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar x : E) :
    perspectiveCutFDeriv g g' xBar x 1 = g xBar + g' xBar (x - xBar) := by
  simp only [perspectiveCutFDeriv_apply, mul_one, map_sub]
  ring

/-- Perspective scaling identity: for `0 < z`,
`perspectiveCutFDeriv g g' xBar x z = z * (g xBar + g' xBar (z⁻¹ • x - xBar))`. -/
theorem perspectiveCutFDeriv_eq_of_pos (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (xBar x : E)
    {z : ℝ} (hz : 0 < z) :
    perspectiveCutFDeriv g g' xBar x z = z * (g xBar + g' xBar (z⁻¹ • x - xBar)) := by
  rw [perspectiveCutFDeriv_apply, map_sub, map_smul, smul_eq_mul]
  field_simp [hz.ne']
  ring

end PerspectiveCutGroup

section PerspectiveCutInner

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product gradient form of the perspective cut:
`⟪grad x̄, x⟫_ℝ + (g x̄ - ⟪grad x̄, x̄⟫_ℝ) * z`. -/
@[expose]
def perspectiveCutInner (g : E → ℝ) (grad : E → E) (xBar x : E) (z : ℝ) : ℝ :=
  ⟪grad xBar, x⟫_ℝ + (g xBar - ⟪grad xBar, xBar⟫_ℝ) * z

lemma perspectiveCutInner_def (g : E → ℝ) (grad : E → E) (xBar x : E) (z : ℝ) :
    perspectiveCutInner g grad xBar x z =
      ⟪grad xBar, x⟫_ℝ + (g xBar - ⟪grad xBar, xBar⟫_ℝ) * z := rfl

@[simp, grind =]
lemma perspectiveCutInner_apply (g : E → ℝ) (grad : E → E) (xBar x : E) (z : ℝ) :
    perspectiveCutInner g grad xBar x z =
      ⟪grad xBar, x⟫_ℝ + (g xBar - ⟪grad xBar, xBar⟫_ℝ) * z := rfl

/-- Bridge from the inner-product gradient cut `perspectiveCutInner` to the Fréchet-derivative
cut `perspectiveCutFDeriv` via `innerSL ℝ`. -/
theorem perspectiveCutInner_eq_perspectiveCutFDeriv (g : E → ℝ) (grad : E → E) (xBar x : E)
    (z : ℝ) :
    perspectiveCutInner g grad xBar x z =
      perspectiveCutFDeriv g (fun y ↦ innerSL ℝ (grad y)) xBar x z := by
  simp [perspectiveCutInner_apply, perspectiveCutFDeriv_apply, innerSL_apply_apply]

end PerspectiveCutInner

section PerspectiveCutConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the open cone `0 < z` with `z⁻¹ • x ∈ S`, every convex perspective cut underestimates
`TauCeti.realPerspective g (x, z)`. -/
theorem perspectiveCutFDeriv_le_realPerspective {S : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    {xBar x : E} {z : ℝ} (hg : ConvexOn ℝ S g) (hxBar : xBar ∈ S)
    (hg' : HasFDerivAt g (g' xBar) xBar) (hz : 0 < z) (hxz : z⁻¹ • x ∈ S) :
    perspectiveCutFDeriv g g' xBar x z ≤ TauCeti.realPerspective g (x, z) := by
  rw [perspectiveCutFDeriv_eq_of_pos g g' xBar x hz, TauCeti.realPerspective_of_pos g hz]
  exact mul_le_mul_of_nonneg_left
    (hg.add_apply_sub_le_of_hasFDerivAt hxBar hg' hxz) hz.le

/-- Continuous perspective-relaxation soundness in epigraph form: if `0 ≤ z`, `x = 0` and
`0 ≤ v` when `z = 0`, and `z⁻¹ • x ∈ S` with `TauCeti.realPerspective g (x, z) ≤ v` when
`0 < z`, then `SatisfiesPerspectiveCutEpigraph g g' xBar x z v`. -/
theorem satisfiesPerspectiveCutEpigraph_of_realPerspective_le {S : Set E} {g : E → ℝ}
    {g' : E → E →L[ℝ] ℝ} {xBar x : E} {z v : ℝ}
    (hg : ConvexOn ℝ S g) (hxBar : xBar ∈ S) (hg' : HasFDerivAt g (g' xBar) xBar)
    (hz0 : 0 ≤ z) (hz_zero : z = 0 → x = 0 ∧ 0 ≤ v)
    (hz_pos : 0 < z → z⁻¹ • x ∈ S ∧ TauCeti.realPerspective g (x, z) ≤ v) :
    SatisfiesPerspectiveCutEpigraph g g' xBar x z v := by
  rw [satisfiesPerspectiveCutEpigraph_iff]
  rcases eq_or_lt_of_le hz0 with rfl | hz
  · obtain ⟨rfl, hv⟩ := hz_zero rfl
    simpa using hv
  · obtain ⟨hxz, hpersp⟩ := hz_pos hz
    exact (perspectiveCutFDeriv_le_realPerspective hg hxBar hg' hz hxz).trans hpersp

/-- Continuous perspective-relaxation soundness: for any `(x, z)` in the continuous perspective
relaxation (`0 ≤ z`, `z = 0 → x = 0`, and `0 < z → z⁻¹ • x ∈ S ∧ realPerspective g (x, z) ≤ 0`),
every convex perspective cut is satisfied (`SatisfiesPerspectiveCut g g' xBar x z`). -/
theorem satisfiesPerspectiveCut_of_realPerspective_nonpos {S : Set E} {g : E → ℝ}
    {g' : E → E →L[ℝ] ℝ} {xBar x : E} {z : ℝ}
    (hg : ConvexOn ℝ S g) (hxBar : xBar ∈ S) (hg' : HasFDerivAt g (g' xBar) xBar)
    (hz0 : 0 ≤ z) (hx0 : z = 0 → x = 0)
    (hpos : 0 < z → z⁻¹ • x ∈ S ∧ TauCeti.realPerspective g (x, z) ≤ 0) :
    SatisfiesPerspectiveCut g g' xBar x z :=
  satisfiesPerspectiveCutEpigraph_of_realPerspective_le hg hxBar hg' hz0
    (fun hz ↦ ⟨hx0 hz, le_rfl⟩) hpos

/-- Epigraph validity of perspective cuts on semicontinuous convex domains: if
`IsSemiContinuousOn C x z`, `z = 0 → 0 ≤ v`, `z = 1 → x ∈ S ∧ g x ≤ v`, `ConvexOn ℝ S g`,
`xBar ∈ S`, and `HasFDerivAt g (g' xBar) xBar`, then
`SatisfiesPerspectiveCutEpigraph g g' xBar x z v`. -/
theorem satisfiesPerspectiveCutEpigraph_of_convexOn {C S : Set E} {g : E → ℝ}
    {g' : E → E →L[ℝ] ℝ} {xBar x : E} {z v : ℝ}
    (hsc : IsSemiContinuousOn C x z) (hv0 : z = 0 → 0 ≤ v) (h1 : z = 1 → x ∈ S ∧ g x ≤ v)
    (hg : ConvexOn ℝ S g) (hxBar : xBar ∈ S) (hg' : HasFDerivAt g (g' xBar) xBar) :
    SatisfiesPerspectiveCutEpigraph g g' xBar x z v := by
  rw [satisfiesPerspectiveCutEpigraph_iff]
  rcases hsc.1 with rfl | rfl
  · rw [hsc.2.1 rfl, perspectiveCutFDeriv_zero]
    exact hv0 rfl
  · obtain ⟨hxS, hgx⟩ := h1 rfl
    have hle := perspectiveCutFDeriv_le_realPerspective hg hxBar hg' zero_lt_one
      (by simpa using hxS)
    rw [TauCeti.realPerspective_one] at hle
    exact hle.trans hgx

/-- Validity of perspective cuts on semicontinuous convex domains: if `IsSemiContinuousOn C x z`,
`z = 1 → x ∈ S ∧ g x ≤ 0`, `ConvexOn ℝ S g`, `xBar ∈ S`, and `HasFDerivAt g (g' xBar) xBar`,
then `SatisfiesPerspectiveCut g g' xBar x z`. -/
theorem satisfiesPerspectiveCut_of_convexOn {C S : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    {xBar x : E} {z : ℝ}
    (hsc : IsSemiContinuousOn C x z) (h1 : z = 1 → x ∈ S ∧ g x ≤ 0)
    (hg : ConvexOn ℝ S g) (hxBar : xBar ∈ S) (hg' : HasFDerivAt g (g' xBar) xBar) :
    SatisfiesPerspectiveCut g g' xBar x z :=
  satisfiesPerspectiveCutEpigraph_of_convexOn hsc (fun _ ↦ le_rfl) h1 hg hxBar hg'

end PerspectiveCutConvexity

/-! ### 3. Outer approximation relaxation and exactness -/

section OuterApproximation

section OuterDefs

variable {E : Type*}

/-- Semicontinuous MINLP feasibility: `(x, z)` lies on the semicontinuous domain `C` and satisfies
`g x ≤ 0`. -/
@[expose]
def IsMinlpSemiContFeasible [Zero E] (C : Set E) (g : E → ℝ) (x : E) (z : ℝ) : Prop :=
  IsSemiContinuousOn C x z ∧ g x ≤ 0

lemma isMinlpSemiContFeasible_def [Zero E] (C : Set E) (g : E → ℝ) (x : E) (z : ℝ) :
    IsMinlpSemiContFeasible C g x z = (IsSemiContinuousOn C x z ∧ g x ≤ 0) := rfl

@[simp, grind =]
lemma isMinlpSemiContFeasible_iff [Zero E] (C : Set E) (g : E → ℝ) (x : E) (z : ℝ) :
    IsMinlpSemiContFeasible C g x z ↔ IsSemiContinuousOn C x z ∧ g x ≤ 0 := Iff.rfl

/-- Perspective-cut outer approximation feasibility relative to linearization points `K`:
`IsSemiContinuousOn C x z` and every cut `xBar ∈ K` holds at `(x, z)`. -/
@[expose]
def IsPerspectiveCutOuterFeasible [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (C : Set E) (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (K : Set E) (x : E) (z : ℝ) : Prop :=
  IsSemiContinuousOn C x z ∧ ∀ xBar ∈ K, SatisfiesPerspectiveCut g g' xBar x z

lemma isPerspectiveCutOuterFeasible_def [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (C : Set E) (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (K : Set E) (x : E) (z : ℝ) :
    IsPerspectiveCutOuterFeasible C g g' K x z =
      (IsSemiContinuousOn C x z ∧ ∀ xBar ∈ K, SatisfiesPerspectiveCut g g' xBar x z) := rfl

@[grind =]
lemma isPerspectiveCutOuterFeasible_iff [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (C : Set E) (g : E → ℝ) (g' : E → E →L[ℝ] ℝ) (K : Set E) (x : E) (z : ℝ) :
    IsPerspectiveCutOuterFeasible C g g' K x z ↔
      IsSemiContinuousOn C x z ∧ ∀ xBar ∈ K, SatisfiesPerspectiveCut g g' xBar x z := Iff.rfl

/-- Adding perspective cuts (`K₁ ⊆ K₂`) shrinks the outer-approximation feasible set. -/
theorem IsPerspectiveCutOuterFeasible.mono [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {K₁ K₂ : Set E} {x : E} {z : ℝ}
    (hSub : K₁ ⊆ K₂) (hFeas : IsPerspectiveCutOuterFeasible C g g' K₂ x z) :
    IsPerspectiveCutOuterFeasible C g g' K₁ x z :=
  ⟨hFeas.1, fun xBar hxBar ↦ hFeas.2 xBar (hSub hxBar)⟩

/-- Monotonicity of outer-approximation infimal values when adding perspective cuts (`K₁ ⊆ K₂`)
over any joint feasible region `Ω : Set (Y × E × ℝ)`. -/
theorem sInf_perspectiveOuter_mono_cuts {Y : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {Ω : Set (Y × E × ℝ)} {C : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    {K₁ K₂ : Set E} {obj : Y × E × ℝ → ℝ} (hSub : K₁ ⊆ K₂)
    (hNe : {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K₂ p.2.1 p.2.2}.Nonempty)
    (hBdd : BddBelow (obj ''
      {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K₁ p.2.1 p.2.2})) :
    sInf (obj ''
        {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K₁ p.2.1 p.2.2}) ≤
      sInf (obj ''
        {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K₂ p.2.1 p.2.2}) :=
  csInf_le_csInf_of_relaxation
    (fun _ hp ↦ by
      simp only [Set.mem_ofPred_eq] at hp ⊢
      exact ⟨hp.1, hp.2.mono hSub⟩)
    hNe hBdd

end OuterDefs

section OuterRelaxation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every semicontinuous MINLP-feasible point `(x, z)` is feasible for every convex perspective-cut
outer approximation `K ⊆ S`. -/
theorem isPerspectiveCutOuterFeasible_of_isMinlpSemiContFeasible
    {C S K : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {x : E} {z : ℝ}
    (hCS : C ⊆ S) (hg : ConvexOn ℝ S g) (hKS : K ⊆ S)
    (hg' : ∀ xBar ∈ K, HasFDerivAt g (g' xBar) xBar)
    (hFeas : IsMinlpSemiContFeasible C g x z) :
    IsPerspectiveCutOuterFeasible C g g' K x z := by
  refine ⟨hFeas.1, fun xBar hxBar ↦ ?_⟩
  exact satisfiesPerspectiveCut_of_convexOn hFeas.1
    (fun hz1 ↦ ⟨hCS (hFeas.1.2.2 hz1), hFeas.2⟩) hg (hKS hxBar) (hg' xBar hxBar)

/-- Full-cut exactness under `g 0 ≤ 0`: when `C ⊆ K`, `C ⊆ S`, `K ⊆ S`, `g` is convex on `S`
and differentiable on `K`, and `g 0 ≤ 0`, outer-approximation feasibility on `K` is equivalent to
semicontinuous MINLP feasibility. -/
theorem isPerspectiveCutOuterFeasible_iff_isMinlpSemiContFeasible_of_zero_le
    {C S K : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {x : E} {z : ℝ}
    (hCS : C ⊆ S) (hCK : C ⊆ K) (hg : ConvexOn ℝ S g) (hKS : K ⊆ S)
    (hg' : ∀ xBar ∈ K, HasFDerivAt g (g' xBar) xBar) (hg0 : g 0 ≤ 0) :
    IsPerspectiveCutOuterFeasible C g g' K x z ↔ IsMinlpSemiContFeasible C g x z := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩,
    isPerspectiveCutOuterFeasible_of_isMinlpSemiContFeasible hCS hg hKS hg'⟩
  rcases h.1.1 with rfl | rfl
  · rwa [h.1.2.1 rfl]
  · have hcut := h.2 x (hCK (h.1.2.2 rfl))
    rw [satisfiesPerspectiveCut_iff, perspectiveCutFDeriv_self_one] at hcut
    exact hcut

private lemma minlp_subset_perspectiveOuter {Y : Type*}
    {Ω : Set (Y × E × ℝ)} {C S K : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    (hCS : C ⊆ S) (hg : ConvexOn ℝ S g) (hKS : K ⊆ S)
    (hg' : ∀ xBar ∈ K, HasFDerivAt g (g' xBar) xBar) :
    {p : Y × E × ℝ | p ∈ Ω ∧ IsMinlpSemiContFeasible C g p.2.1 p.2.2} ⊆
      {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K p.2.1 p.2.2} := by
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp ⊢
  exact ⟨hp.1, isPerspectiveCutOuterFeasible_of_isMinlpSemiContFeasible hCS hg hKS hg' hp.2⟩

/-- Outer-approximation lower bound: over any joint feasible region `Ω : Set (Y × E × ℝ)`, the
infimal value of the perspective-cut outer approximation is at most the MINLP infimal value. -/
theorem sInf_perspectiveOuter_le_sInf_minlp {Y : Type*}
    {Ω : Set (Y × E × ℝ)} {C S K : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    {obj : Y × E × ℝ → ℝ}
    (hCS : C ⊆ S) (hg : ConvexOn ℝ S g) (hKS : K ⊆ S)
    (hg' : ∀ xBar ∈ K, HasFDerivAt g (g' xBar) xBar)
    (hNe : {p : Y × E × ℝ | p ∈ Ω ∧ IsMinlpSemiContFeasible C g p.2.1 p.2.2}.Nonempty)
    (hBdd : BddBelow (obj ''
      {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K p.2.1 p.2.2})) :
    sInf (obj ''
        {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K p.2.1 p.2.2}) ≤
      sInf (obj '' {p : Y × E × ℝ | p ∈ Ω ∧ IsMinlpSemiContFeasible C g p.2.1 p.2.2}) :=
  csInf_le_csInf_of_relaxation (minlp_subset_perspectiveOuter hCS hg hKS hg') hNe hBdd

/-- Any minimizer of the perspective-cut outer approximation over `Ω` minimizes `obj` on the
semicontinuous MINLP feasible set inside `Ω`. -/
theorem isMinOn_minlp_of_perspectiveOuter {Y : Type*}
    {Ω : Set (Y × E × ℝ)} {C S K : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    {obj : Y × E × ℝ → ℝ} {pStar : Y × E × ℝ}
    (hCS : C ⊆ S) (hg : ConvexOn ℝ S g) (hKS : K ⊆ S)
    (hg' : ∀ xBar ∈ K, HasFDerivAt g (g' xBar) xBar)
    (hMin : IsMinOn obj
      {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K p.2.1 p.2.2} pStar) :
    IsMinOn obj {p : Y × E × ℝ | p ∈ Ω ∧ IsMinlpSemiContFeasible C g p.2.1 p.2.2} pStar :=
  isMinOn_of_relaxation_exact (minlp_subset_perspectiveOuter hCS hg hKS hg') hMin

/-- Exactness when an outer-approximation minimizer `pStar` is MINLP-feasible: the infimal values
of the semicontinuous MINLP and the perspective-cut outer approximation coincide and equal
`obj pStar`. -/
theorem sInf_minlp_eq_sInf_perspectiveOuter_of_feasible {Y : Type*}
    {Ω : Set (Y × E × ℝ)} {C S K : Set E} {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    {obj : Y × E × ℝ → ℝ} {pStar : Y × E × ℝ}
    (hCS : C ⊆ S) (hg : ConvexOn ℝ S g) (hKS : K ⊆ S)
    (hg' : ∀ xBar ∈ K, HasFDerivAt g (g' xBar) xBar)
    (hMin : IsMinOn obj
      {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K p.2.1 p.2.2} pStar)
    (hpΩ : pStar ∈ Ω) (hpFeas : IsMinlpSemiContFeasible C g pStar.2.1 pStar.2.2) :
    sInf (obj '' {p : Y × E × ℝ | p ∈ Ω ∧ IsMinlpSemiContFeasible C g p.2.1 p.2.2}) =
        sInf (obj ''
          {p : Y × E × ℝ | p ∈ Ω ∧ IsPerspectiveCutOuterFeasible C g g' K p.2.1 p.2.2}) ∧
      sInf (obj '' {p : Y × E × ℝ | p ∈ Ω ∧ IsMinlpSemiContFeasible C g p.2.1 p.2.2}) =
        obj pStar :=
  sInf_eq_of_relaxation_exact (minlp_subset_perspectiveOuter hCS hg hKS hg') hMin ⟨hpΩ, hpFeas⟩

end OuterRelaxation

end OuterApproximation

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma convexOn_univ_sub_sq_add (c d : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (x - c) ^ 2 + d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb1 : b = 1 - a := by linarith
  have hdiff : a * ((x - c) ^ 2 + d) + b * ((y - c) ^ 2 + d) -
      ((a * x + b * y - c) ^ 2 + d) = a * b * (x - y) ^ 2 := by
    rw [hb1]
    ring
  have hnn : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  linarith

private lemma hasFDerivAt_sub_sq_add (c d xBar : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ (x - c) ^ 2 + d)
      ((2 * (xBar - c)) • ContinuousLinearMap.id ℝ ℝ) xBar := by
  have hsq : HasFDerivAt (fun x : ℝ ↦ (x - c) ^ 2 + d)
      ((2 • (xBar - c) ^ (2 - 1)) • ContinuousLinearMap.id ℝ ℝ) xBar :=
    (((hasFDerivAt_id xBar).sub_const c).pow 2).add_const d
  refine hsq.congr_fderiv ?_
  simp [nsmul_eq_mul]

/-- Concrete binary exactness and fractional relaxation-gap witnesses for McCormick bilinear
linearizations on `ℝ`: exact at `z = 1` and `z = 0`, while `(z, u, w) = (1 / 2, 2, 2)` is
McCormick-feasible for `uMax = 4` despite `2 ≠ (1 / 2) * 2`. -/
private theorem bilinearMcCormick_witnesses :
    IsBilinearMcCormick 1 3 3 1 4 ∧
      ¬ IsBilinearMcCormick 1 3 2 1 4 ∧
      IsBilinearMcCormick 0 3 0 1 4 ∧
      ¬ IsBilinearMcCormick 0 3 1 1 4 ∧
      IsBilinearMcCormickNonneg (1 / 2) 2 2 4 ∧
      (2 : ℝ) ≠ (1 / 2 : ℝ) * 2 := by
  simp only [isBilinearMcCormick_iff, isBilinearMcCormickNonneg_iff]
  norm_num

/-- Strict tightness witness at `(0, 0)`: for `g x = (x - 2) ^ 2 - 1` linearized at `xBar = 1`,
the standard tangent cut `g 1 + g' 1 (0 - 1) ≤ 0` fails at `0` (evaluating to `2 > 0`), whereas
the perspective cut `SatisfiesPerspectiveCut g g' 1 0 0` holds at `(0, 0)` (evaluating to `0`). -/
theorem perspectiveCut_strictly_tighter_than_tangent_at_zero :
    let g : ℝ → ℝ := fun x ↦ (x - 2) ^ 2 - 1
    let g' : ℝ → ℝ →L[ℝ] ℝ := fun xBar ↦ (2 * (xBar - 2)) • ContinuousLinearMap.id ℝ ℝ
    ConvexOn ℝ Set.univ g ∧
      HasFDerivAt g (g' 1) 1 ∧
      ¬ (g 1 + g' 1 (0 - 1) ≤ 0) ∧
      SatisfiesPerspectiveCut g g' 1 0 0 ∧
      perspectiveCutFDeriv g g' 1 0 0 < g 1 + g' 1 (0 - 1) := by
  intro g g'
  have hconv : ConvexOn ℝ Set.univ g := by
    simpa [g, sub_eq_add_neg] using convexOn_univ_sub_sq_add 2 (-1)
  have hderiv : HasFDerivAt g (g' 1) 1 := by
    simpa [g, g', sub_eq_add_neg] using hasFDerivAt_sub_sq_add 2 (-1) 1
  refine ⟨hconv, hderiv, ?_, ?_, ?_⟩
  · simp [g, g']
    norm_num
  · simp [satisfiesPerspectiveCut_iff]
  · simp [g, g']
    norm_num

/-- Single-cut relaxation gap witness: for `g x = (x - 2) ^ 2 - 1` linearized at `xBar = 1`,
the active point `(4, 1)` satisfies `SatisfiesPerspectiveCut g g' 1 4 1` (and
`IsPerspectiveCutOuterFeasible (Set.Icc 1 4) g g' {1} 4 1`), yet `g 4 = 3 > 0`. -/
theorem perspectiveCut_single_cut_relaxation_gap :
    let g : ℝ → ℝ := fun x ↦ (x - 2) ^ 2 - 1
    let g' : ℝ → ℝ →L[ℝ] ℝ := fun xBar ↦ (2 * (xBar - 2)) • ContinuousLinearMap.id ℝ ℝ
    SatisfiesPerspectiveCut g g' 1 4 1 ∧
      IsPerspectiveCutOuterFeasible (Set.Icc (1 : ℝ) 4) g g' {1} 4 1 ∧
      g 4 = 3 ∧
      0 < g 4 ∧
      ¬ IsMinlpSemiContFeasible (Set.Icc (1 : ℝ) 4) g 4 1 := by
  intro g g'
  have hcut : SatisfiesPerspectiveCut g g' 1 4 1 := by
    simp only [satisfiesPerspectiveCut_iff, perspectiveCutFDeriv_apply, g, g',
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num
  have hsc : IsSemiContinuousOn (Set.Icc (1 : ℝ) 4) 4 1 :=
    isSemiContinuousOn_of_mem ⟨by norm_num, le_rfl⟩
  have hg4 : g 4 = 3 := by dsimp [g]; norm_num
  refine ⟨hcut, ⟨hsc, fun xBar hxBar ↦ ?_⟩, hg4, by linarith, fun hFeas ↦ by linarith [hFeas.2]⟩
  rw [Set.mem_singleton_iff.mp hxBar]
  exact hcut

/-- Sharpness witness for the `g 0 ≤ 0` requirement: for `g x = x ^ 2 + 1`, the inactive point
`(0, 0)` satisfies `SatisfiesPerspectiveCut g g' xBar 0 0` for every `xBar : ℝ` (hence
`IsPerspectiveCutOuterFeasible (Set.Icc 1 2) g g' Set.univ 0 0`), yet `g 0 = 1 > 0` so `(0, 0)` is
not MINLP-feasible. -/
theorem perspectiveCut_requires_g_zero_le_zero :
    let g : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    let g' : ℝ → ℝ →L[ℝ] ℝ := fun xBar ↦ (2 * xBar) • ContinuousLinearMap.id ℝ ℝ
    ConvexOn ℝ Set.univ g ∧
      (∀ xBar : ℝ, HasFDerivAt g (g' xBar) xBar) ∧
      (∀ xBar : ℝ, SatisfiesPerspectiveCut g g' xBar 0 0) ∧
      IsPerspectiveCutOuterFeasible (Set.Icc (1 : ℝ) 2) g g' Set.univ 0 0 ∧
      g 0 = 1 ∧
      0 < g 0 ∧
      ¬ IsMinlpSemiContFeasible (Set.Icc (1 : ℝ) 2) g 0 0 := by
  intro g g'
  have hconv : ConvexOn ℝ Set.univ g := by
    simpa [g] using convexOn_univ_sub_sq_add 0 1
  have hderiv : ∀ xBar : ℝ, HasFDerivAt g (g' xBar) xBar := fun xBar ↦ by
    simpa [g, g'] using hasFDerivAt_sub_sq_add 0 1 xBar
  have hcuts : ∀ xBar : ℝ, SatisfiesPerspectiveCut g g' xBar 0 0 := fun xBar ↦ by
    simp [satisfiesPerspectiveCut_iff]
  have hg0 : g 0 = 1 := by dsimp [g]; norm_num
  refine ⟨hconv, hderiv, hcuts, ⟨isSemiContinuousOn_zero _, fun xBar _ ↦ hcuts xBar⟩, hg0,
    by linarith, fun hFeas ↦ by linarith [hFeas.2]⟩

end Witnesses

end PaperLib.Optimization
