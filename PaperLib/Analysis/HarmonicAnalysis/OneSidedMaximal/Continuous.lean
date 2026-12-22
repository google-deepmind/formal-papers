module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous One-Sided Maximal Operators and Two-Weight $A_{p,d}^+$ Weights

Foundational measure-theoretic and weighted theory for the continuous forward one-sided
Hardy–Littlewood maximal operator on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):
1. One-sided cubes $Q^\mp(a, h)$ (`oneSidedCubeNeg`, `oneSidedCubePos`), compactness, Borel
   measurability, radius monotonicity, coordinate ordering, and Lebesgue volume formulas.
2. Continuous and scale-truncated one-sided maximal operators (`oneSidedMaximal`,
   `truncOneSidedMaximal`), cube-average bounds, scale-truncation convergence, symmetries,
   rational-scale reduction, lower semicontinuity, Borel measurability, and spatial ball truncation.
3. Conjugate-dual weights (`oneSidedDualWeight`), two-weight Muckenhoupt characteristic
   `oneSidedMuckenhouptConst` ($[w, v]_{A_{p,d}^+}$), constant-weight evaluation, conjugate-dual
   scaling invariance, and weak-type $(p, p)$ operator norm `oneSidedMaximalWeakOpNorm`.

## Main declarations

* Cubes: `MeasureTheory.oneSidedCubeNeg`, `MeasureTheory.oneSidedCubePos`,
  `MeasureTheory.mem_oneSidedCubeNeg`, `MeasureTheory.mem_oneSidedCubePos`,
  `MeasureTheory.isCompact_oneSidedCubeNeg`, `MeasureTheory.isCompact_oneSidedCubePos`,
  `MeasureTheory.measurableSet_oneSidedCubeNeg`, `MeasureTheory.measurableSet_oneSidedCubePos`,
  `MeasureTheory.oneSidedCubeNeg_mono_radius`, `MeasureTheory.oneSidedCubePos_mono_radius`,
  `MeasureTheory.mem_oneSidedCubeNeg_and_pos_coord_le`, `MeasureTheory.volume_oneSidedCubePos`,
  `MeasureTheory.volume_oneSidedCubeNeg`.
* Operators: `MeasureTheory.oneSidedMaximal`, `MeasureTheory.truncOneSidedMaximal`,
  `MeasureTheory.setLAverage_oneSidedCubePos_le_oneSidedMaximal`,
  `MeasureTheory.setLAverage_oneSidedCubePos_le_truncOneSidedMaximal`,
  `MeasureTheory.truncOneSidedMaximal_le_oneSidedMaximal`,
  `MeasureTheory.truncOneSidedMaximal_mono_radius`,
  `MeasureTheory.iSup_truncOneSidedMaximal_nat_eq`, `MeasureTheory.oneSidedMaximal_zero`,
  `MeasureTheory.oneSidedMaximal_const`, `MeasureTheory.oneSidedMaximal_mono_enorm`,
  `MeasureTheory.oneSidedMaximal_const_smul`, `MeasureTheory.oneSidedMaximal_add_le`,
  `MeasureTheory.oneSidedMaximal_comp_add_right`, `MeasureTheory.oneSidedMaximal_eq_iSup_rat`,
  `MeasureTheory.measurable_oneSidedMaximal`, `MeasureTheory.measurable_truncOneSidedMaximal`,
  `MeasureTheory.monotone_oneSidedMaximal_indicator_closedBall`,
  `MeasureTheory.iSup_oneSidedMaximal_indicator_closedBall_eq`.
* Weights and norms: `MeasureTheory.oneSidedDualWeight`,
  `MeasureTheory.oneSidedDualWeight_rpow_one_sub`, `MeasureTheory.oneSidedMuckenhouptConst`,
  `MeasureTheory.oneSidedMuckenhouptConst_le_iff`,
  `MeasureTheory.oneSidedMuckenhouptConst_const_one`,
  `MeasureTheory.oneSidedMuckenhouptConst_smul_dual`, `MeasureTheory.oneSidedMaximalWeakOpNorm`,
  `MeasureTheory.oneSidedMaximalWeakOpNorm_le_iff`,
  `MeasureTheory.oneSidedMaximalWeakOpNorm_eq_top_iff`.

## References

* Dinghuai Wang, *On the Two-Weight Problem for One-Sided Maximal Operators in Higher
  Dimensions*, arXiv:2609.08975 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace MeasureTheory

/-! ### 1. One-Sided Cubes -/

section Cubes

/-- The backward one-sided cube `∏ j, [a j - h, a j]` in `EuclideanSpace ℝ (Fin d)` anchored
at upper-right corner `a` with side length `h`. -/
def oneSidedCubeNeg {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ j, y j ∈ Set.Icc (a j - h) (a j)}

/-- The forward one-sided cube `∏ j, [a j, a j + h]` in `EuclideanSpace ℝ (Fin d)` anchored
at lower-left corner `a` with side length `h`. -/
def oneSidedCubePos {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ j, y j ∈ Set.Icc (a j) (a j + h)}

/-- Definitional unfolding of `MeasureTheory.oneSidedCubeNeg`. -/
theorem oneSidedCubeNeg_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    oneSidedCubeNeg a h = {y | ∀ j, y j ∈ Set.Icc (a j - h) (a j)} := by rfl

/-- Definitional unfolding of `MeasureTheory.oneSidedCubePos`. -/
theorem oneSidedCubePos_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    oneSidedCubePos a h = {y | ∀ j, y j ∈ Set.Icc (a j) (a j + h)} := by rfl

/-- Membership characterization for `oneSidedCubeNeg a h`. -/
@[simp, grind =]
theorem mem_oneSidedCubeNeg {d : ℕ} {a y : EuclideanSpace ℝ (Fin d)} {h : ℝ} :
    y ∈ oneSidedCubeNeg a h ↔ ∀ j, y j ∈ Set.Icc (a j - h) (a j) := Iff.rfl

/-- Membership characterization for `oneSidedCubePos a h`. -/
@[simp, grind =]
theorem mem_oneSidedCubePos {d : ℕ} {a y : EuclideanSpace ℝ (Fin d)} {h : ℝ} :
    y ∈ oneSidedCubePos a h ↔ ∀ j, y j ∈ Set.Icc (a j) (a j + h) := Iff.rfl

private def euclideanHomeomorphPi (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) where
  toEquiv := WithLp.equiv 2 (Fin d → ℝ)
  continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)

private lemma isCompact_coordBox {d : ℕ} (l u : Fin d → ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (l j) (u j)} := by
  rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (l j) (u j)} =
      (euclideanHomeomorphPi d) ⁻¹' (Set.univ.pi fun j ↦ Set.Icc (l j) (u j)) from by
        ext y; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]; rfl,
    (euclideanHomeomorphPi d).isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every backward one-sided cube `oneSidedCubeNeg a h` is compact. -/
theorem isCompact_oneSidedCubeNeg {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    IsCompact (oneSidedCubeNeg a h) := isCompact_coordBox (fun j ↦ a j - h) (fun j ↦ a j)

/-- Every forward one-sided cube `oneSidedCubePos a h` is compact. -/
theorem isCompact_oneSidedCubePos {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    IsCompact (oneSidedCubePos a h) := isCompact_coordBox (fun j ↦ a j) (fun j ↦ a j + h)

/-- Every backward one-sided cube `oneSidedCubeNeg a h` is Borel measurable. -/
@[measurability]
theorem measurableSet_oneSidedCubeNeg {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    MeasurableSet (oneSidedCubeNeg a h) := (isCompact_oneSidedCubeNeg a h).isClosed.measurableSet

/-- Every forward one-sided cube `oneSidedCubePos a h` is Borel measurable. -/
@[measurability]
theorem measurableSet_oneSidedCubePos {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    MeasurableSet (oneSidedCubePos a h) := (isCompact_oneSidedCubePos a h).isClosed.measurableSet

/-- Monotonicity of `oneSidedCubeNeg a h` in the side length `h`. -/
theorem oneSidedCubeNeg_mono_radius {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {h₁ h₂ : ℝ}
    (hh : h₁ ≤ h₂) : oneSidedCubeNeg a h₁ ⊆ oneSidedCubeNeg a h₂ :=
  fun _ hy j ↦ ⟨by linarith [(hy j).1], (hy j).2⟩

/-- Monotonicity of `oneSidedCubePos a h` in the side length `h`. -/
theorem oneSidedCubePos_mono_radius {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {h₁ h₂ : ℝ}
    (hh : h₁ ≤ h₂) : oneSidedCubePos a h₁ ⊆ oneSidedCubePos a h₂ :=
  fun _ hy j ↦ ⟨(hy j).1, by linarith [(hy j).2]⟩

/-- Every point `x ∈ oneSidedCubeNeg a h` lies coordinatewise below every point
`y ∈ oneSidedCubePos a h`. -/
theorem mem_oneSidedCubeNeg_and_pos_coord_le {d : ℕ} {a x y : EuclideanSpace ℝ (Fin d)}
    {h : ℝ} (hx : x ∈ oneSidedCubeNeg a h) (hy : y ∈ oneSidedCubePos a h) (j : Fin d) :
    x j ≤ y j := (hx j).2.trans (hy j).1

private lemma volume_coordBox {d : ℕ} (l u : Fin d → ℝ)
    (hs : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (l j) (u j)}) :
    volume {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (l j) (u j)} =
      ∏ j : Fin d, ENNReal.ofReal (u j - l j) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.measure_preimage hs.nullMeasurableSet,
    show e ⁻¹' {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ Set.Icc (l j) (u j)} =
      Set.univ.pi fun j : Fin d ↦ Set.Icc (l j) (u j) from by
        ext x; simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi]; rfl,
    volume_pi_pi]
  exact Finset.prod_congr rfl fun j _ ↦ Real.volume_Icc

/-- Lebesgue volume of `oneSidedCubePos a h` for `0 ≤ h`. -/
theorem volume_oneSidedCubePos {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {h : ℝ} (_hh : 0 ≤ h) :
    volume (oneSidedCubePos a h) = ENNReal.ofReal h ^ d := by
  rw [oneSidedCubePos_def, volume_coordBox _ _ (measurableSet_oneSidedCubePos a h)]; simp

/-- Lebesgue volume of `oneSidedCubeNeg a h` for `0 ≤ h`. -/
theorem volume_oneSidedCubeNeg {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {h : ℝ} (_hh : 0 ≤ h) :
    volume (oneSidedCubeNeg a h) = ENNReal.ofReal h ^ d := by
  rw [oneSidedCubeNeg_def, volume_coordBox _ _ (measurableSet_oneSidedCubeNeg a h)]; simp

end Cubes

/-! ### 2. Continuous and Scale-Truncated One-Sided Maximal Operators -/

section MaximalOperator

/-- The continuous forward one-sided Hardy–Littlewood maximal operator on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def oneSidedMaximal (d : ℕ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (h : ℝ) (_ : 0 < h),
    (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume

/-- The scale-truncated forward one-sided Hardy–Littlewood maximal operator on
`EuclideanSpace ℝ (Fin d)` at scale bound `R`. -/
noncomputable def truncOneSidedMaximal (d : ℕ) (R : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (h : ℝ) (_ : 0 < h) (_ : h ≤ R),
    (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume

/-- Definitional unfolding of `MeasureTheory.oneSidedMaximal`. -/
theorem oneSidedMaximal_def (d : ℕ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    oneSidedMaximal d f x =
      ⨆ (h : ℝ) (_ : 0 < h),
        (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume := by rfl

/-- Definitional unfolding of `MeasureTheory.truncOneSidedMaximal`. -/
theorem truncOneSidedMaximal_def (d : ℕ) (R : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    truncOneSidedMaximal d R f x =
      ⨆ (h : ℝ) (_ : 0 < h) (_ : h ≤ R),
        (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume := by rfl

private lemma setLAverage_oneSidedCubePos_eq {d : ℕ} {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    ⨍⁻ y in oneSidedCubePos x h, ‖f y‖ₑ =
      (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume := by
  rw [setLAverage_eq, volume_oneSidedCubePos x hh.le, ENNReal.div_eq_inv_mul, ENNReal.inv_pow]

/-- Every forward cube average of positive side length `h` is bounded above by
`oneSidedMaximal d f x`. -/
theorem setLAverage_oneSidedCubePos_le_oneSidedMaximal {d : ℕ} {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    ⨍⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ≤ oneSidedMaximal d f x := by
  rw [setLAverage_oneSidedCubePos_eq f x hh, oneSidedMaximal_def]; exact le_iSup₂_of_le h hh le_rfl

/-- Every forward cube average of positive side length `h ≤ R` is bounded above by
`truncOneSidedMaximal d R f x`. -/
theorem setLAverage_oneSidedCubePos_le_truncOneSidedMaximal {d : ℕ} {R : ℝ} {F : Type*}
    [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) {h : ℝ}
    (hh : 0 < h) (hhR : h ≤ R) :
    ⨍⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ≤ truncOneSidedMaximal d R f x := by
  rw [setLAverage_oneSidedCubePos_eq f x hh, truncOneSidedMaximal_def]
  exact le_iSup₂_of_le h hh (le_iSup_of_le hhR le_rfl)

/-- The scale-truncated maximal operator is bounded above by the full one-sided maximal
operator. -/
theorem truncOneSidedMaximal_le_oneSidedMaximal (d : ℕ) (R : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    truncOneSidedMaximal d R f x ≤ oneSidedMaximal d f x := by
  rw [truncOneSidedMaximal_def, oneSidedMaximal_def]
  exact iSup₂_le fun h hh ↦ iSup_le fun _ ↦ le_iSup₂_of_le h hh le_rfl

/-- Monotonicity of `truncOneSidedMaximal d R f x` in the scale bound `R`. -/
theorem truncOneSidedMaximal_mono_radius (d : ℕ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    truncOneSidedMaximal d R₁ f x ≤ truncOneSidedMaximal d R₂ f x := by
  rw [truncOneSidedMaximal_def, truncOneSidedMaximal_def]
  exact iSup₂_le fun h hh ↦ iSup_le fun hhR₁ ↦
    le_iSup₂_of_le h hh (le_iSup_of_le (hhR₁.trans hR) le_rfl)

/-- Scale-truncation monotone convergence along natural number radii `n : ℕ`. -/
theorem iSup_truncOneSidedMaximal_nat_eq (d : ℕ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    ⨆ n : ℕ, truncOneSidedMaximal d n f x = oneSidedMaximal d f x := by
  refine le_antisymm (iSup_le fun n ↦ truncOneSidedMaximal_le_oneSidedMaximal d n f x)
    (by rw [oneSidedMaximal_def]; refine iSup₂_le fun h hh ↦ ?_; obtain ⟨n, hn⟩ := exists_nat_ge h
        exact le_iSup_of_le n
          (by rw [truncOneSidedMaximal_def]; exact le_iSup₂_of_le h hh (le_iSup_of_le hn le_rfl)))

/-- The one-sided maximal function of the zero function vanishes identically. -/
@[simp]
theorem oneSidedMaximal_zero (d : ℕ) {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] (x : EuclideanSpace ℝ (Fin d)) :
    oneSidedMaximal d (0 : EuclideanSpace ℝ (Fin d) → F) x = 0 := by simp [oneSidedMaximal_def]

/-- On any constant function `fun _ ↦ c` in dimension `1 ≤ d`, `oneSidedMaximal` evaluates
identically to `‖c‖ₑ`. -/
theorem oneSidedMaximal_const {d : ℕ} (_hd : 1 ≤ d) {F : Type*} [ENorm F]
    (c : F) (x : EuclideanSpace ℝ (Fin d)) :
    oneSidedMaximal d (fun _ ↦ c) x = ‖c‖ₑ := by
  have hterm : ∀ h : ℝ, 0 < h →
      (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ _y in oneSidedCubePos x h, ‖c‖ₑ ∂volume = ‖c‖ₑ := fun h hh ↦ by
    rw [setLIntegral_const, volume_oneSidedCubePos x hh.le, mul_comm ‖c‖ₑ, ← mul_assoc,
      ← mul_pow, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hh).ne' ENNReal.ofReal_ne_top,
      one_pow, one_mul]
  rw [oneSidedMaximal_def]
  exact le_antisymm (iSup₂_le fun h hh ↦ (hterm h hh).le)
    (le_iSup₂_of_le 1 one_pos (hterm 1 one_pos).ge)

/-- Pointwise extended-norm monotonicity of `oneSidedMaximal`. -/
theorem oneSidedMaximal_mono_enorm {d : ℕ} {F₁ F₂ : Type*} [ENorm F₁] [ENorm F₂]
    {f : EuclideanSpace ℝ (Fin d) → F₁} {g : EuclideanSpace ℝ (Fin d) → F₂}
    (hfg : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin d)) :
    oneSidedMaximal d f x ≤ oneSidedMaximal d g x := by
  rw [oneSidedMaximal_def, oneSidedMaximal_def]
  exact iSup₂_le fun h hh ↦ le_iSup₂_of_le h hh
    (mul_le_mul_right (setLIntegral_mono' (measurableSet_oneSidedCubePos x h) fun y _ ↦ hfg y) _)

/-- Positive homogeneity of `oneSidedMaximal`. -/
theorem oneSidedMaximal_const_smul {d : ℕ} {𝕜 F : Type*} [NNNorm 𝕜] [ENorm F] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (c : 𝕜) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    oneSidedMaximal d (c • f) x = ‖c‖ₑ * oneSidedMaximal d f x := by
  rw [oneSidedMaximal_def, oneSidedMaximal_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup,
    lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

/-- Subadditivity of `oneSidedMaximal`. -/
theorem oneSidedMaximal_add_le {d : ℕ} {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (x : EuclideanSpace ℝ (Fin d)) :
    oneSidedMaximal d (f + g) x ≤ oneSidedMaximal d f x + oneSidedMaximal d g x := by
  rw [oneSidedMaximal_def]; refine iSup₂_le fun h hh ↦ ?_
  calc (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖(f + g) y‖ₑ ∂volume
      ≤ (ENNReal.ofReal h)⁻¹ ^ d * (∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume +
          ∫⁻ y in oneSidedCubePos x h, ‖g y‖ₑ ∂volume) := by
        gcongr; exact (setLIntegral_mono_ae' (measurableSet_oneSidedCubePos x h)
          (.of_forall fun y _ ↦ eNorm_add_le (f y) (g y))).trans_eq
          (lintegral_add_left' hf.restrict _)
    _ = (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume +
          (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖g y‖ₑ ∂volume := mul_add _ _ _
    _ ≤ oneSidedMaximal d f x + oneSidedMaximal d g x :=
        add_le_add (by rw [oneSidedMaximal_def]; exact le_iSup₂_of_le h hh le_rfl)
          (by rw [oneSidedMaximal_def]; exact le_iSup₂_of_le h hh le_rfl)

/-- Translation covariance of `oneSidedMaximal`. -/
theorem oneSidedMaximal_comp_add_right {d : ℕ} {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (a x : EuclideanSpace ℝ (Fin d)) :
    oneSidedMaximal d (fun y ↦ f (y + a)) x = oneSidedMaximal d f (x + a) := by
  rw [oneSidedMaximal_def, oneSidedMaximal_def]
  refine iSup_congr fun h ↦ iSup_congr fun _ ↦ congrArg _ ?_
  have hmp : MeasurePreserving (· + a) volume volume := measurePreserving_add_right volume a
  rw [← hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight a).measurableEmbedding
    (fun z ↦ ‖f z‖ₑ) _, show (· + a) ⁻¹' oneSidedCubePos (x + a) h = oneSidedCubePos x h from by
      ext y; simp only [mem_preimage, mem_oneSidedCubePos, PiLp.add_apply, mem_Icc,
        add_right_comm _ (a _) h, add_le_add_iff_right]]

private lemma volume_coord_eq_zero {d : ℕ} (j : Fin d) (c : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin d) | y j = c} = 0 := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hs : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | y j = c} :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const |>.measurableSet
  rw [← hmp.measure_preimage hs.nullMeasurableSet,
    show e ⁻¹' {y : EuclideanSpace ℝ (Fin d) | y j = c} =
      Set.pi Set.univ (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) j ({c} : Set ℝ)) from by
        ext x; simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi]
        refine ⟨fun hx i ↦ ?_, fun hx ↦ by simpa [e] using hx j⟩
        by_cases hi : i = j <;> [subst hi; simp [Function.update_of_ne hi]]
        simpa [e] using hx,
    volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private def oneSidedCubePosOpen {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j, y j ∈ Set.Ioo (a j) (a j + h)}

private def oneSidedCubePosIco {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j, y j ∈ Set.Ico (a j) (a j + h)}

private lemma ae_eq_of_subset_null_diff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hsub : s ⊆ t) (hnull : μ (t \ s) = 0) : s =ᵐ[μ] t :=
  ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty], hnull⟩

private lemma oneSidedCubePosOpen_ae_eq {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    oneSidedCubePosOpen a h =ᵐ[volume] oneSidedCubePos a h := by
  have hdiff : oneSidedCubePos a h \ oneSidedCubePosOpen a h ⊆
      ⋃ j : Fin d, ({y | y j = a j} ∪ {y | y j = a j + h}) := by
    intro y ⟨hy1, hy2⟩
    simp only [oneSidedCubePosOpen, mem_ofPred_eq, mem_Ioo, not_forall, not_and_or, not_lt] at hy2
    obtain ⟨j, hj⟩ := hy2; exact mem_iUnion.2 ⟨j, hj.elim
      (fun h1 ↦ Or.inl (le_antisymm h1 (hy1 j).1)) (fun h2 ↦ Or.inr (le_antisymm (hy1 j).2 h2))⟩
  exact ae_eq_of_subset_null_diff (fun _ hy j ↦ Ioo_subset_Icc_self (hy j)) (measure_mono_null hdiff
    (measure_iUnion_null fun j ↦ measure_union_null
      (volume_coord_eq_zero j (a j)) (volume_coord_eq_zero j (a j + h))))

private lemma oneSidedCubePosIco_ae_eq {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    oneSidedCubePosIco a h =ᵐ[volume] oneSidedCubePos a h :=
  ae_eq_of_subset_null_diff (fun _ hy j ↦ Ico_subset_Icc_self (hy j)) (measure_mono_null
    (sdiff_subset_sdiff_right fun _ (hy : _ ∈ oneSidedCubePosOpen a h) j ↦
      Ioo_subset_Ico_self (hy j))
    (ae_eq_set.1 (oneSidedCubePosOpen_ae_eq a h)).2)

/-- Countable rational-scale reduction of `oneSidedMaximal`. -/
theorem oneSidedMaximal_eq_iSup_rat {d : ℕ} {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    oneSidedMaximal d f x =
      ⨆ (q : ℚ) (_ : 0 < q),
        (ENNReal.ofReal (q : ℝ))⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x q, ‖f y‖ₑ ∂volume := by
  rw [oneSidedMaximal_def]
  refine le_antisymm ?_ (iSup₂_le fun q hq ↦ le_iSup₂_of_le (q : ℝ) (Rat.cast_pos.2 hq) le_rfl)
  refine iSup₂_le fun h hh ↦ ?_
  obtain ⟨u, hu_mono, hu_mem, hu_tend⟩ :=
    Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt Rat.cast_strictMono.monotone hh
  have hunion : (⋃ n : ℕ, oneSidedCubePos x (u n)) = oneSidedCubePosIco x h := by
    ext y
    simp only [mem_iUnion, mem_oneSidedCubePos, mem_Icc, oneSidedCubePosIco, mem_ofPred_eq, mem_Ico]
    refine ⟨fun ⟨n, hn⟩ j ↦ ⟨(hn j).1, (hn j).2.trans_lt (by linarith [(hu_mem n).2])⟩, fun hy ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, fun j ↦ Fin.elim0 j⟩
    · have : NeZero d := ⟨hd.ne'⟩
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin d ↦ y j - x j
      have hMh : M < h := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun j _ ↦
        sub_lt_iff_lt_add'.2 (hy j).2
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hu_tend).1 M hMh).exists
      exact ⟨n, fun j ↦ ⟨(hy j).1, by
        linarith [Finset.le_sup' (fun j : Fin d ↦ y j - x j) (Finset.mem_univ j),
          show M < (u n : ℝ) from hn]⟩⟩
  have hdir : Directed (· ⊆ ·) fun n : ℕ ↦ oneSidedCubePos x (u n : ℝ) :=
    Monotone.directed_le fun _ _ hmn ↦
      oneSidedCubePos_mono_radius x (Rat.cast_le.2 (hu_mono.monotone hmn))
  rw [← setLIntegral_congr (oneSidedCubePosIco_ae_eq x h), ← hunion,
    setLIntegral_iUnion_of_directed _ hdir, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ (mul_le_mul_left (pow_le_pow_left₀ zero_le
    (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hu_mem n).2.le)) d) _).trans ?_
  exact le_iSup₂_of_le (u n) (Rat.cast_pos.1 (hu_mem n).1) le_rfl

private lemma lowerSemicontinuous_cubeAvg {d : ℕ} {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) {h : ℝ} (hh : 0 < h) :
    LowerSemicontinuous fun x : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume := by
  intro x t ht
  let δ : ℕ → ℝ := fun m ↦ h / ((m : ℝ) + 3)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ div_pos hh (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul h
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ {y | ∀ j, y j ∈ Set.Icc (x j + δ m) (x j + h - δ m)}
  have hK_dir : Directed (· ⊆ ·) K := Monotone.directed_le fun m n hmn y hy j ↦ by
    have hδ_le : δ n ≤ δ m := div_le_div_of_nonneg_left hh.le (by positivity) (by gcongr)
    exact ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩
  have hK_union : (⋃ m : ℕ, K m) = oneSidedCubePosOpen x h := by
    ext y; simp only [K, oneSidedCubePosOpen, mem_iUnion, mem_ofPred_eq, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨m, hm⟩ j ↦
      ⟨by linarith [hδ_pos m, (hm j).1], by linarith [hδ_pos m, (hm j).2]⟩, fun hy ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, fun j ↦ Fin.elim0 j⟩
    · have : NeZero d := ⟨hd.ne'⟩
      let g : Fin d → ℝ := fun j ↦ min (y j - x j) (x j + h - y j)
      let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty g
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦
        lt_min (sub_pos.2 (hy j).1) (sub_pos.2 (hy j).2)
      obtain ⟨m, hm⟩ := ((tendsto_order.1 hδ_tend).2 ε hε_pos).exists
      refine ⟨m, fun j ↦ ?_⟩; have hεj := Finset.inf'_le g (Finset.mem_univ j)
      exact ⟨by linarith [hm.le.trans (hεj.trans (min_le_left _ _))],
        by linarith [hm.le.trans (hεj.trans (min_le_right _ _))]⟩
  change t < (ENNReal.ofReal h)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h, ‖f y‖ₑ ∂volume at ht
  rw [← setLIntegral_congr (oneSidedCubePosOpen_ae_eq x h), ← hK_union,
    setLIntegral_iUnion_of_directed _ hK_dir, ENNReal.mul_iSup, lt_iSup_iff] at ht
  obtain ⟨m, hm⟩ := ht
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    (euclideanHomeomorphPi d) ⁻¹' (Set.univ.pi fun j ↦ Set.Ioo (x j - δ m) (x j + δ m))
  have hU_open : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (euclideanHomeomorphPi d).continuous
  filter_upwards
    [hU_open.mem_nhds (fun j _ ↦ ⟨sub_lt_self _ (hδ_pos m), lt_add_of_pos_right _ (hδ_pos m)⟩)]
    with z hz
  have hKz : K m ⊆ oneSidedCubePos z h := fun y hy j ↦ by
    have hzj : z j ∈ Set.Ioo (x j - δ m) (x j + δ m) := (mem_univ_pi.1 (mem_preimage.1 hz)) j
    exact ⟨by linarith [hzj.2, (hy j).1], by linarith [hzj.1, (hy j).2]⟩
  exact hm.trans_le (mul_le_mul_right (lintegral_mono_set hKz) _)

/-- Borel measurability of `oneSidedMaximal d f`. -/
@[fun_prop]
theorem measurable_oneSidedMaximal {d : ℕ} {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) : Measurable (oneSidedMaximal d f) := by
  rw [show oneSidedMaximal d f = fun x ↦ ⨆ h : {h : ℝ // 0 < h}, (ENNReal.ofReal h.val)⁻¹ ^ d *
      ∫⁻ y in oneSidedCubePos x h.val, ‖f y‖ₑ ∂volume from by
        ext x; rw [oneSidedMaximal_def, iSup_subtype']]
  exact (lowerSemicontinuous_iSup fun h ↦ lowerSemicontinuous_cubeAvg f h.property).measurable

/-- Borel measurability of `truncOneSidedMaximal d R f` for `0 < R`. -/
@[fun_prop]
theorem measurable_truncOneSidedMaximal {d : ℕ} {R : ℝ} (_hR : 0 < R) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) : Measurable (truncOneSidedMaximal d R f) := by
  rw [show truncOneSidedMaximal d R f = fun x ↦ ⨆ h : {h : ℝ // 0 < h ∧ h ≤ R},
      (ENNReal.ofReal h.val)⁻¹ ^ d * ∫⁻ y in oneSidedCubePos x h.val, ‖f y‖ₑ ∂volume from by
        ext x; rw [truncOneSidedMaximal_def]; exact le_antisymm (iSup₂_le fun h hh ↦ iSup_le
          fun hhR ↦ le_iSup_of_le ⟨h, hh, hhR⟩ le_rfl) (iSup_le fun ⟨h, hh, hhR⟩ ↦
          le_iSup₂_of_le h hh (le_iSup_of_le hhR le_rfl))]
  exact (lowerSemicontinuous_iSup fun h ↦ lowerSemicontinuous_cubeAvg f h.property.1).measurable

/-- Monotonicity of `oneSidedMaximal` under spatial ball truncation
`(closedBall 0 n).indicator f`. -/
theorem monotone_oneSidedMaximal_indicator_closedBall {d : ℕ} {F : Type*}
    [TopologicalSpace F] [ESeminormedAddMonoid F] (f : EuclideanSpace ℝ (Fin d) → F) :
    Monotone fun n : ℕ ↦
      oneSidedMaximal d ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n).indicator f) :=
  fun m n hmn x ↦ oneSidedMaximal_mono_enorm (fun y ↦ by
    by_cases hym : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) m
    · simp [hym, Metric.closedBall_subset_closedBall (Nat.cast_le.2 hmn) hym]
    · simp [hym]) x

/-- Pointwise monotone convergence of `oneSidedMaximal` under spatial ball truncation
`(closedBall 0 n).indicator f`. -/
theorem iSup_oneSidedMaximal_indicator_closedBall_eq {d : ℕ} {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    ⨆ n : ℕ, oneSidedMaximal d
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n).indicator f) x =
    oneSidedMaximal d f x := by
  refine le_antisymm (iSup_le fun n ↦ oneSidedMaximal_mono_enorm (fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n <;> simp [hy]) x) ?_
  rw [oneSidedMaximal_def]; refine iSup₂_le fun h hh ↦ ?_
  obtain ⟨R, hR⟩ := (isCompact_oneSidedCubePos x h).isBounded.subset_closedBall 0
  obtain ⟨N, hRN⟩ := exists_nat_ge R
  rw [setLIntegral_congr_fun (measurableSet_oneSidedCubePos x h)
    (g := fun y ↦ ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N).indicator f y‖ₑ)
    fun y hy ↦ by
      dsimp only; rw [indicator_of_mem ((hR.trans (Metric.closedBall_subset_closedBall hRN)) hy)]]
  exact le_iSup_of_le N (by rw [oneSidedMaximal_def]; exact le_iSup₂_of_le h hh le_rfl)

end MaximalOperator

/-! ### 3. Two-Weight One-Sided Muckenhoupt Weights and Weak Operator Norm -/

section MuckenhouptAndOpNorm

/-- The conjugate-dual weight `σ(x) = v(x) ^ (-(1 / (p - 1)))` associated with exponent `p` and
weight `v`. -/
noncomputable def oneSidedDualWeight {X : Type*} (p : ℝ) (v : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  v x ^ (-(1 / (p - 1)))

/-- Definitional unfolding of `MeasureTheory.oneSidedDualWeight`. -/
theorem oneSidedDualWeight_def {X : Type*} (p : ℝ) (v : X → ℝ≥0∞) (x : X) :
    oneSidedDualWeight p v x = v x ^ (-(1 / (p - 1))) := by rfl

/-- For `1 < p`, `oneSidedDualWeight p` recovers `σ` from `σ ^ (1 - p)`. -/
@[simp]
theorem oneSidedDualWeight_rpow_one_sub {X : Type*} {p : ℝ} (hp : 1 < p)
    (σ : X → ℝ≥0∞) (x : X) : oneSidedDualWeight p (fun y ↦ σ y ^ (1 - p)) x = σ x := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rw [oneSidedDualWeight_def, ← ENNReal.rpow_mul,
    show (1 - p) * -(1 / (p - 1)) = 1 by field_simp; ring, ENNReal.rpow_one]

/-- The continuous two-weight one-sided Muckenhoupt characteristic `[w, v]_{A_{p,d}^+}`. -/
noncomputable def oneSidedMuckenhouptConst (d : ℕ) (p : ℝ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) (_ : 0 < h),
    ((∫⁻ y in oneSidedCubeNeg a h, w y ∂volume) *
      (∫⁻ y in oneSidedCubePos a h, oneSidedDualWeight p v y ∂volume) ^ (p - 1)) /
      ENNReal.ofReal h ^ (d * p : ℝ)

/-- Definitional unfolding of `MeasureTheory.oneSidedMuckenhouptConst`. -/
theorem oneSidedMuckenhouptConst_def (d : ℕ) (p : ℝ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    oneSidedMuckenhouptConst d p w v =
      ⨆ (a : EuclideanSpace ℝ (Fin d)) (h : ℝ) (_ : 0 < h),
        ((∫⁻ y in oneSidedCubeNeg a h, w y ∂volume) *
          (∫⁻ y in oneSidedCubePos a h, oneSidedDualWeight p v y ∂volume) ^ (p - 1)) /
          ENNReal.ofReal h ^ (d * p : ℝ) := by rfl

/-- Characterization of `oneSidedMuckenhouptConst d p w v ≤ K` as a uniform bound over all
anchor points `a` and scales `h > 0`. -/
theorem oneSidedMuckenhouptConst_le_iff (d : ℕ) (p : ℝ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (K : ℝ≥0∞) :
    oneSidedMuckenhouptConst d p w v ≤ K ↔
      ∀ (a : EuclideanSpace ℝ (Fin d)) (h : ℝ), 0 < h →
        ((∫⁻ y in oneSidedCubeNeg a h, w y ∂volume) *
          (∫⁻ y in oneSidedCubePos a h, oneSidedDualWeight p v y ∂volume) ^ (p - 1)) /
          ENNReal.ofReal h ^ (d * p : ℝ) ≤ K := by
  simp only [oneSidedMuckenhouptConst_def, iSup_le_iff]

/-- For `1 ≤ d` and `1 < p`, the unweighted pair `(1, 1)` has
`oneSidedMuckenhouptConst d p (fun _ ↦ 1) (fun _ ↦ 1) = 1`. -/
theorem oneSidedMuckenhouptConst_const_one {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 < p) :
    oneSidedMuckenhouptConst d p (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.2 hd; have hp0 : 0 < p := zero_lt_one.trans hp
  have hterm : ∀ (a : EuclideanSpace ℝ (Fin d)) (h : ℝ), 0 < h →
      ((∫⁻ _y in oneSidedCubeNeg a h, (1 : ℝ≥0∞)) *
        (∫⁻ _y in oneSidedCubePos a h, oneSidedDualWeight p (fun _ ↦ 1) _y) ^ (p - 1)) /
        ENNReal.ofReal h ^ (d * p : ℝ) = 1 := fun a h hh ↦ by
    have hr0 : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.2 hh).ne'
    simp only [oneSidedDualWeight, ENNReal.one_rpow, setLIntegral_one,
      volume_oneSidedCubeNeg a hh.le, volume_oneSidedCubePos a hh.le]
    rw [← ENNReal.rpow_natCast (ENNReal.ofReal h) d, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top,
      show (d : ℝ) + (d : ℝ) * (p - 1) = (d : ℝ) * p by ring]
    exact ENNReal.div_self (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hh) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hd_pos.le hp0.le) ENNReal.ofReal_ne_top)
  refine le_antisymm
    ((oneSidedMuckenhouptConst_le_iff d p _ _ 1).2 fun a h hh ↦ (hterm a h hh).le)
    (by rw [oneSidedMuckenhouptConst_def]
        exact le_iSup₂_of_le 0 1 (le_iSup_of_le one_pos (hterm 0 1 one_pos).ge))

/-- Conjugate-dual scaling invariance of `oneSidedMuckenhouptConst`: simultaneously scaling `w` and
`v` by a positive finite constant `c` leaves `oneSidedMuckenhouptConst d p w v` invariant. -/
theorem oneSidedMuckenhouptConst_smul_dual {d : ℕ} {p : ℝ} (hp : 1 < p)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    oneSidedMuckenhouptConst d p (fun x ↦ c * w x) (fun x ↦ c * v x) =
      oneSidedMuckenhouptConst d p w v := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hcinv_fin : c ^ (-(1 / (p - 1))) ≠ ∞ := by
    rw [ENNReal.rpow_neg]; exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos hc₀ hc_top.ne).ne'
  have hc_cancel : c * (c ^ (-(1 / (p - 1)))) ^ (p - 1) = 1 := by
    rw [← ENNReal.rpow_mul, show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'],
      ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc₀.ne' hc_top.ne]
  rw [oneSidedMuckenhouptConst_def, oneSidedMuckenhouptConst_def]
  refine iSup_congr fun a ↦ iSup_congr fun h ↦ iSup_congr fun _ ↦ ?_
  rw [lintegral_const_mul' _ _ hc_top.ne,
    show (fun y ↦ oneSidedDualWeight p (fun x ↦ c * v x) y) =
      fun y ↦ c ^ (-(1 / (p - 1))) * oneSidedDualWeight p v y from by
        ext y; simp [oneSidedDualWeight_def, ENNReal.mul_rpow_eq_ite, hc₀.ne', hc_top.ne],
    lintegral_const_mul' _ _ hcinv_fin, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
    mul_mul_mul_comm, hc_cancel, one_mul]

/-- The weak-type `(p, p)` operator norm of `oneSidedMaximal d` from weighted `L^p(v)` to
weighted `L^{p,∞}(w)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def oneSidedMaximalWeakOpNorm (d : ℕ) (p : ℝ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (_ : MemLp f (ENNReal.ofReal p) (volume.withDensity v))
    (_ : eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) ≠ 0),
    eLorentzNorm (oneSidedMaximal d f) (ENNReal.ofReal p) ∞ (volume.withDensity w) /
      eLpNorm f (ENNReal.ofReal p) (volume.withDensity v)

/-- Definitional unfolding of `MeasureTheory.oneSidedMaximalWeakOpNorm`. -/
theorem oneSidedMaximalWeakOpNorm_def (d : ℕ) (p : ℝ) (w v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    oneSidedMaximalWeakOpNorm d p w v = ⨆ (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : MemLp f (ENNReal.ofReal p) (volume.withDensity v))
      (_ : eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) ≠ 0),
      eLorentzNorm (oneSidedMaximal d f) (ENNReal.ofReal p) ∞ (volume.withDensity w) /
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) := by rfl

/-- Characterization of `oneSidedMaximalWeakOpNorm d p w v ≤ K` in terms of weak-`L^p(w)` to
`L^p(v)` inequalities for non-null `MemLp` functions. -/
theorem oneSidedMaximalWeakOpNorm_le_iff (d : ℕ) (p : ℝ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (K : ℝ≥0∞) :
    oneSidedMaximalWeakOpNorm d p w v ≤ K ↔ ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp f (ENNReal.ofReal p) (volume.withDensity v) →
      eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) ≠ 0 →
      eLorentzNorm (oneSidedMaximal d f) (ENNReal.ofReal p) ∞ (volume.withDensity w) ≤
        K * eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) := by
  simp only [oneSidedMaximalWeakOpNorm_def, iSup_le_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun hf ↦ forall_congr' fun hb0 ↦
    ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hf.eLpNorm_lt_top.ne)

/-- Characterization of `oneSidedMaximalWeakOpNorm d p w v = ∞` as unboundedness of the
weak-type `(p, p)` ratio over non-null `MemLp` functions. -/
theorem oneSidedMaximalWeakOpNorm_eq_top_iff (d : ℕ) (p : ℝ)
    (w v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    oneSidedMaximalWeakOpNorm d p w v = ∞ ↔ ∀ C : ℝ≥0, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp f (ENNReal.ofReal p) (volume.withDensity v) ∧
      eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) ≠ 0 ∧
      (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (volume.withDensity v) <
        eLorentzNorm (oneSidedMaximal d f) (ENNReal.ofReal p) ∞ (volume.withDensity w) := by
  rw [show (oneSidedMaximalWeakOpNorm d p w v = ∞) ↔
      ¬ ∃ C : ℝ≥0, oneSidedMaximalWeakOpNorm d p w v ≤ C from ⟨fun h ⟨C, hC⟩ ↦ absurd (h ▸ hC)
        (by simp), fun h ↦ by_contra fun hne ↦ h ⟨_, (ENNReal.coe_toNNReal hne).ge⟩⟩]
  simp only [oneSidedMaximalWeakOpNorm_le_iff]; push Not; rfl

end MuckenhouptAndOpNorm

end MeasureTheory
