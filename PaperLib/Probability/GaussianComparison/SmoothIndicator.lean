module

public import PaperLib.Probability.Concentration.LindebergComparison.Quintic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Min-Max Product Indicator for Gordon Comparison

This module constructs the $C^2$ smooth indicator `ProbabilityTheory.gordonSmoothIndicator` of
the min-max event $\min_{i \in I} \max_{j \in J} z_{ij} \ge c$ from the clamped quintic Hermite
step `ProbabilityTheory.quinticStepScaled`, and establishes its uniform derivative bounds,
continuity, directional derivatives, and signed mixed second partial derivatives.

## Main declarations

* `ProbabilityTheory.gordonSmoothIndicator`, `ProbabilityTheory.gordonSmoothIndicator_def`,
  `ProbabilityTheory.gordonSmoothIndicator_nonneg`,
  `ProbabilityTheory.gordonSmoothIndicator_le_one`,
  `ProbabilityTheory.gordonSmoothIndicator_eq_one_of`,
  `ProbabilityTheory.gordonSmoothIndicator_eq_zero_of`,
  `ProbabilityTheory.continuous_gordonSmoothIndicator`: smooth product indicator and its pointwise
  indicator bounds.
* `ProbabilityTheory.gordonSmoothIndicatorPartial`,
  `ProbabilityTheory.gordonSmoothIndicatorPartial_def`,
  `ProbabilityTheory.gordonSmoothIndicatorPartial_nonneg`,
  `ProbabilityTheory.abs_gordonSmoothIndicatorPartial_le`,
  `ProbabilityTheory.continuous_gordonSmoothIndicatorPartial`,
  `ProbabilityTheory.hasDerivAt_gordonSmoothIndicator_comp`: first partial derivatives,
  nonnegativity, uniform bound, and chain rule.
* `ProbabilityTheory.gordonSmoothIndicatorPartial2`,
  `ProbabilityTheory.gordonSmoothIndicatorPartial2_def`,
  `ProbabilityTheory.gordonSmoothIndicatorPartial2_nonneg_of_ne`,
  `ProbabilityTheory.gordonSmoothIndicatorPartial2_nonpos_of_eq_ne`,
  `ProbabilityTheory.abs_gordonSmoothIndicatorPartial2_le`,
  `ProbabilityTheory.continuous_gordonSmoothIndicatorPartial2`,
  `ProbabilityTheory.hasDerivAt_gordonSmoothIndicatorPartial_comp`: second partial derivatives,
  opposite off-diagonal signs within and across rows, uniform bound, and chain rule.

## References

* Mihailo Stojnic, *Exact objectives of random linear programs and mean widths of random
  polyhedrons*, arXiv:2403.03637 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Real Set
open scoped BigOperators ContDiff

namespace ProbabilityTheory

/-! ### Smooth min-max indicator and derivative signs -/

section SmoothIndicator

/-- Smooth $C^2$ approximation to the indicator of `∀ i, ∃ j, c ≤ z i j` (i.e.
`c ≤ min_i max_j z i j`), built from `quinticStepScaled`. -/
def gordonSmoothIndicator {I J : Type*} [Fintype I] [Fintype J] (η c : ℝ) (z : I → J → ℝ) : ℝ :=
  ∏ i : I, (1 - ∏ j : J, quinticStepScaled η c (z i j))

/-- Definitional formula for `ProbabilityTheory.gordonSmoothIndicator`. -/
theorem gordonSmoothIndicator_def {I J : Type*} [Fintype I] [Fintype J] (η c : ℝ)
    (z : I → J → ℝ) :
    gordonSmoothIndicator η c z = ∏ i : I, (1 - ∏ j : J, quinticStepScaled η c (z i j)) := rfl

private lemma colProd_nonneg {J : Type*} (S : Finset J) (η c : ℝ) (v : J → ℝ) :
    0 ≤ ∏ j ∈ S, quinticStepScaled η c (v j) :=
  Finset.prod_nonneg fun _ _ ↦ quinticStepScaled_nonneg _ _ _

private lemma colProd_le_one {J : Type*} (S : Finset J) (η c : ℝ) (v : J → ℝ) :
    ∏ j ∈ S, quinticStepScaled η c (v j) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ quinticStepScaled_nonneg _ _ _)
    (fun _ _ ↦ quinticStepScaled_le_one _ _ _)

private lemma rowProd_nonneg {I J : Type*} [Fintype J] (S : Finset I) (η c : ℝ)
    (z : I → J → ℝ) :
    0 ≤ ∏ i ∈ S, (1 - ∏ j : J, quinticStepScaled η c (z i j)) :=
  Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (colProd_le_one Finset.univ η c (z i))

private lemma rowProd_le_one {I J : Type*} [Fintype J] (S : Finset I) (η c : ℝ)
    (z : I → J → ℝ) :
    ∏ i ∈ S, (1 - ∏ j : J, quinticStepScaled η c (z i j)) ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (colProd_le_one Finset.univ η c (z i)))
    (fun i _ ↦ sub_le_self 1 (colProd_nonneg Finset.univ η c (z i)))

/-- `gordonSmoothIndicator η c z` is nonnegative. -/
theorem gordonSmoothIndicator_nonneg {I J : Type*} [Fintype I] [Fintype J] (η c : ℝ)
    (z : I → J → ℝ) : 0 ≤ gordonSmoothIndicator η c z :=
  rowProd_nonneg Finset.univ η c z

/-- `gordonSmoothIndicator η c z` is at most `1`. -/
theorem gordonSmoothIndicator_le_one {I J : Type*} [Fintype I] [Fintype J] (η c : ℝ)
    (z : I → J → ℝ) : gordonSmoothIndicator η c z ≤ 1 :=
  rowProd_le_one Finset.univ η c z

/-- `gordonSmoothIndicator η c z = 1` whenever every row has an entry `≥ c` (`0 < η`). -/
@[simp, grind =]
theorem gordonSmoothIndicator_eq_one_of {I J : Type*} [Fintype I] [Fintype J] {η c : ℝ}
    (hη : 0 < η) {z : I → J → ℝ} (hz : ∀ i : I, ∃ j : J, c ≤ z i j) :
    gordonSmoothIndicator η c z = 1 := by
  rw [gordonSmoothIndicator_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  obtain ⟨j, hj⟩ := hz i
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (quinticStepScaled_of_ge hη hj), sub_zero]

/-- `gordonSmoothIndicator η c z = 0` whenever some row has all entries `≤ c - η` (`0 < η`). -/
@[simp, grind =]
theorem gordonSmoothIndicator_eq_zero_of {I J : Type*} [Fintype I] [Fintype J] {η c : ℝ}
    (hη : 0 < η) {z : I → J → ℝ} (hz : ∃ i : I, ∀ j : J, z i j ≤ c - η) :
    gordonSmoothIndicator η c z = 0 := by
  rw [gordonSmoothIndicator_def]
  obtain ⟨i, hi⟩ := hz
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Finset.prod_eq_one fun j _ ↦ quinticStepScaled_of_le_sub hη (hi j), sub_self]

/-- `gordonSmoothIndicator η c` is continuous on `I → J → ℝ`. -/
@[fun_prop]
theorem continuous_gordonSmoothIndicator {I J : Type*} [Fintype I] [Fintype J] (η c : ℝ) :
    Continuous (gordonSmoothIndicator (I := I) (J := J) η c) := by
  refine continuous_finsetProd _ fun i _ ↦ continuous_const.sub ?_
  exact continuous_finsetProd _ fun j _ ↦
    (contDiff_quinticStepScaled η c).continuous.comp
      ((continuous_apply j).comp (continuous_apply i))

/-- `quinticStepScaled η c` is antitone when `0 < η`. -/
theorem antitone_quinticStepScaled {η : ℝ} (hη : 0 < η) (c : ℝ) :
    Antitone (quinticStepScaled η c) := fun _ _ hxy ↦
  monotone_quinticStep (div_le_div_of_nonneg_right (sub_le_sub_left hxy c) hη.le)

/-- For `0 < η`, `deriv (quinticStepScaled η c) x ≤ 0` everywhere on `ℝ`. -/
theorem deriv_quinticStepScaled_nonpos {η : ℝ} (hη : 0 < η) (c x : ℝ) :
    deriv (quinticStepScaled η c) x ≤ 0 :=
  (antitone_quinticStepScaled hη c).deriv_nonpos

/-- First partial derivative `∂_{(i, j)} F_{η, c}(z)` of `gordonSmoothIndicator η c`. -/
def gordonSmoothIndicatorPartial {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (η c : ℝ) (i : I) (j : J) (z : I → J → ℝ) : ℝ :=
  (∏ l ∈ Finset.univ.erase i, (1 - ∏ k : J, quinticStepScaled η c (z l k))) *
    (-deriv (quinticStepScaled η c) (z i j) *
      ∏ k ∈ Finset.univ.erase j, quinticStepScaled η c (z i k))

/-- Definitional formula for `ProbabilityTheory.gordonSmoothIndicatorPartial`. -/
theorem gordonSmoothIndicatorPartial_def {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (η c : ℝ) (i : I) (j : J) (z : I → J → ℝ) :
    gordonSmoothIndicatorPartial η c i j z =
      (∏ l ∈ Finset.univ.erase i, (1 - ∏ k : J, quinticStepScaled η c (z l k))) *
        (-deriv (quinticStepScaled η c) (z i j) *
          ∏ k ∈ Finset.univ.erase j, quinticStepScaled η c (z i k)) := rfl

/-- Second partial derivative `∂_{(i, j), (l, k)}^2 F_{η, c}(z)` of `gordonSmoothIndicator η c`. -/
def gordonSmoothIndicatorPartial2 {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (η c : ℝ) (i : I) (j : J) (l : I) (k : J) (z : I → J → ℝ) : ℝ :=
  if i = l then
    if j = k then
      (∏ r ∈ Finset.univ.erase i, (1 - ∏ m : J, quinticStepScaled η c (z r m))) *
        (-iteratedDeriv 2 (quinticStepScaled η c) (z i j) *
          ∏ m ∈ Finset.univ.erase j, quinticStepScaled η c (z i m))
    else
      (∏ r ∈ Finset.univ.erase i, (1 - ∏ m : J, quinticStepScaled η c (z r m))) *
        (-(deriv (quinticStepScaled η c) (z i j) * deriv (quinticStepScaled η c) (z i k)) *
          ∏ m ∈ (Finset.univ.erase j).erase k, quinticStepScaled η c (z i m))
  else
    (∏ r ∈ (Finset.univ.erase i).erase l, (1 - ∏ m : J, quinticStepScaled η c (z r m))) *
      (-deriv (quinticStepScaled η c) (z i j) *
        ∏ m ∈ Finset.univ.erase j, quinticStepScaled η c (z i m)) *
      (-deriv (quinticStepScaled η c) (z l k) *
        ∏ m ∈ Finset.univ.erase k, quinticStepScaled η c (z l m))

/-- Definitional formula for `ProbabilityTheory.gordonSmoothIndicatorPartial2`. -/
theorem gordonSmoothIndicatorPartial2_def {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (η c : ℝ) (i : I) (j : J) (l : I) (k : J) (z : I → J → ℝ) :
    gordonSmoothIndicatorPartial2 η c i j l k z =
      if i = l then
        if j = k then
          (∏ r ∈ Finset.univ.erase i, (1 - ∏ m : J, quinticStepScaled η c (z r m))) *
            (-iteratedDeriv 2 (quinticStepScaled η c) (z i j) *
              ∏ m ∈ Finset.univ.erase j, quinticStepScaled η c (z i m))
        else
          (∏ r ∈ Finset.univ.erase i, (1 - ∏ m : J, quinticStepScaled η c (z r m))) *
            (-(deriv (quinticStepScaled η c) (z i j) * deriv (quinticStepScaled η c) (z i k)) *
              ∏ m ∈ (Finset.univ.erase j).erase k, quinticStepScaled η c (z i m))
      else
        (∏ r ∈ (Finset.univ.erase i).erase l, (1 - ∏ m : J, quinticStepScaled η c (z r m))) *
          (-deriv (quinticStepScaled η c) (z i j) *
            ∏ m ∈ Finset.univ.erase j, quinticStepScaled η c (z i m)) *
          (-deriv (quinticStepScaled η c) (z l k) *
            ∏ m ∈ Finset.univ.erase k, quinticStepScaled η c (z l m)) := rfl

/-- First partial derivatives of `gordonSmoothIndicator` are nonnegative when `0 < η`. -/
theorem gordonSmoothIndicatorPartial_nonneg {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {η : ℝ} (hη : 0 < η) (c : ℝ) (i : I) (j : J) (z : I → J → ℝ) :
    0 ≤ gordonSmoothIndicatorPartial η c i j z :=
  mul_nonneg (rowProd_nonneg _ η c z) <| mul_nonneg
    (neg_nonneg.mpr (deriv_quinticStepScaled_nonpos hη c (z i j))) (colProd_nonneg _ η c (z i))

/-- Uniform first-partial bound `|gordonSmoothIndicatorPartial η c i j z| ≤ 2 * η⁻¹` (`0 < η`). -/
theorem abs_gordonSmoothIndicatorPartial_le {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {η : ℝ} (hη : 0 < η) (c : ℝ) (i : I) (j : J) (z : I → J → ℝ) :
    |gordonSmoothIndicatorPartial η c i j z| ≤ 2 * η⁻¹ := by
  simp only [gordonSmoothIndicatorPartial_def, abs_mul, abs_neg]
  have h1 := (abs_of_nonneg (rowProd_nonneg (Finset.univ.erase i) η c z)).trans_le
    (rowProd_le_one (Finset.univ.erase i) η c z)
  have h2 := (abs_of_nonneg (colProd_nonneg (Finset.univ.erase j) η c (z i))).trans_le
    (colProd_le_one (Finset.univ.erase j) η c (z i))
  calc _ ≤ 1 * ((2 * η⁻¹) * 1) := by gcongr; exact abs_deriv_quinticStepScaled_le hη c (z i j)
    _ = 2 * η⁻¹ := by ring

/-- Mixed second partial derivatives across distinct rows (`i ≠ l`) are nonnegative (`0 < η`). -/
theorem gordonSmoothIndicatorPartial2_nonneg_of_ne {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {η : ℝ} (hη : 0 < η) (c : ℝ) {i l : I} (hil : i ≠ l)
    (j k : J) (z : I → J → ℝ) :
    0 ≤ gordonSmoothIndicatorPartial2 η c i j l k z := by
  rw [gordonSmoothIndicatorPartial2_def]
  split_ifs
  · exact absurd ‹_› hil
  · exact absurd ‹_› hil
  · exact mul_nonneg (mul_nonneg (rowProd_nonneg _ η c z) <|
      mul_nonneg (neg_nonneg.mpr (deriv_quinticStepScaled_nonpos hη c (z i j)))
        (colProd_nonneg _ η c (z i)))
      (mul_nonneg (neg_nonneg.mpr (deriv_quinticStepScaled_nonpos hη c (z l k)))
        (colProd_nonneg _ η c (z l)))

/-- Mixed second partial derivatives within the same row (`i = l`, `j ≠ k`) are nonpositive
(`0 < η`). -/
theorem gordonSmoothIndicatorPartial2_nonpos_of_eq_ne {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {η : ℝ} (hη : 0 < η) (c : ℝ) (i : I) {j k : J} (hjk : j ≠ k)
    (z : I → J → ℝ) :
    gordonSmoothIndicatorPartial2 η c i j i k z ≤ 0 := by
  simp only [gordonSmoothIndicatorPartial2_def, eq_false hjk, ↓reduceIte]
  exact mul_nonpos_of_nonneg_of_nonpos (rowProd_nonneg _ η c z) <|
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos
      (deriv_quinticStepScaled_nonpos hη c (z i j))
      (deriv_quinticStepScaled_nonpos hη c (z i k)))) (colProd_nonneg _ η c (z i))

/-- Uniform second-partial bound `|gordonSmoothIndicatorPartial2 η c i j l k z| ≤ 6 * η⁻¹ ^ 2`
(`0 < η`). -/
theorem abs_gordonSmoothIndicatorPartial2_le {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {η : ℝ} (hη : 0 < η) (c : ℝ) (i : I) (j : J) (l : I) (k : J)
    (z : I → J → ℝ) :
    |gordonSmoothIndicatorPartial2 η c i j l k z| ≤ 6 * η⁻¹ ^ 2 := by
  have hrow (S : Finset I) : |∏ r ∈ S, (1 - ∏ m : J, quinticStepScaled η c (z r m))| ≤ 1 :=
    (abs_of_nonneg (rowProd_nonneg S η c z)).trans_le (rowProd_le_one S η c z)
  have hcol (r : I) (T : Finset J) : |∏ m ∈ T, quinticStepScaled η c (z r m)| ≤ 1 :=
    (abs_of_nonneg (colProd_nonneg T η c (z r))).trans_le (colProd_le_one T η c (z r))
  rw [gordonSmoothIndicatorPartial2_def]
  split_ifs <;> simp only [abs_mul, abs_neg]
  · calc _ ≤ 1 * ((6 * η⁻¹ ^ 2) * 1) := by
          gcongr; exacts [hrow _, abs_iteratedDeriv_two_quinticStepScaled_le η c (z i j), hcol i _]
      _ = 6 * η⁻¹ ^ 2 := by ring
  · calc _ ≤ 1 * ((2 * η⁻¹ * (2 * η⁻¹)) * 1) := by
          gcongr; exacts [hrow _, abs_deriv_quinticStepScaled_le hη c (z i j),
            abs_deriv_quinticStepScaled_le hη c (z i k), hcol i _]
      _ ≤ 6 * η⁻¹ ^ 2 := by nlinarith [sq_nonneg η⁻¹]
  · calc _ ≤ 1 * ((2 * η⁻¹) * 1) * ((2 * η⁻¹) * 1) := by
          gcongr; exacts [hrow _, abs_deriv_quinticStepScaled_le hη c (z i j), hcol i _,
            abs_deriv_quinticStepScaled_le hη c (z l k), hcol l _]
      _ ≤ 6 * η⁻¹ ^ 2 := by nlinarith [sq_nonneg η⁻¹]

/-- Continuity of `gordonSmoothIndicatorPartial η c i j`. -/
@[fun_prop]
theorem continuous_gordonSmoothIndicatorPartial {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (η c : ℝ) (i : I) (j : J) :
    Continuous (gordonSmoothIndicatorPartial (I := I) (J := J) η c i j) := by
  have hc0 : Continuous (quinticStepScaled η c) := (contDiff_quinticStepScaled η c).continuous
  have hd : Continuous (deriv (quinticStepScaled η c)) :=
    (contDiff_quinticStepScaled η c).continuous_deriv (by decide)
  refine (continuous_finsetProd _ fun l _ ↦ continuous_const.sub <| continuous_finsetProd _
    fun k _ ↦ hc0.comp ((continuous_apply k).comp (continuous_apply l))).mul ?_
  exact ((hd.comp ((continuous_apply j).comp (continuous_apply i))).neg).mul
    (continuous_finsetProd _ fun k _ ↦ hc0.comp ((continuous_apply k).comp (continuous_apply i)))

/-- Continuity of `gordonSmoothIndicatorPartial2 η c i j l k`. -/
@[fun_prop]
theorem continuous_gordonSmoothIndicatorPartial2 {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (η c : ℝ) (i : I) (j : J) (l : I) (k : J) :
    Continuous (gordonSmoothIndicatorPartial2 (I := I) (J := J) η c i j l k) := by
  have hc0 := (contDiff_quinticStepScaled η c).continuous
  have hd1 := (contDiff_quinticStepScaled η c).continuous_deriv (by decide)
  have hd2 := (contDiff_quinticStepScaled η c).continuous_iteratedDeriv 2 le_rfl
  have hrowCont (S : Finset I) : Continuous fun z : I → J → ℝ ↦
      ∏ r ∈ S, (1 - ∏ m : J, quinticStepScaled η c (z r m)) :=
    continuous_finsetProd _ fun r _ ↦ continuous_const.sub <| continuous_finsetProd _ fun m _ ↦
      hc0.comp ((continuous_apply m).comp (continuous_apply r))
  have hcolCont (r : I) (T : Finset J) : Continuous fun z : I → J → ℝ ↦
      ∏ m ∈ T, quinticStepScaled η c (z r m) :=
    continuous_finsetProd _ fun m _ ↦ hc0.comp ((continuous_apply m).comp (continuous_apply r))
  change Continuous fun z ↦ gordonSmoothIndicatorPartial2 η c i j l k z
  simp only [gordonSmoothIndicatorPartial2_def]
  split_ifs
  · exact (hrowCont _).mul
      (((hd2.comp ((continuous_apply j).comp (continuous_apply i))).neg).mul (hcolCont i _))
  · exact (hrowCont _).mul ((((hd1.comp ((continuous_apply j).comp (continuous_apply i))).mul
      (hd1.comp ((continuous_apply k).comp (continuous_apply i)))).neg).mul (hcolCont i _))
  · exact ((hrowCont _).mul (((hd1.comp ((continuous_apply j).comp (continuous_apply i))).neg).mul
      (hcolCont i _))).mul (((hd1.comp ((continuous_apply k).comp (continuous_apply l))).neg).mul
        (hcolCont l _))

private lemma hasDerivAt_quinticStepScaled_comp {η c d : ℝ} {γ : ℝ → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ d s) :
    HasDerivAt (fun u ↦ quinticStepScaled η c (γ u))
      (deriv (quinticStepScaled η c) (γ s) * d) s :=
  (((contDiff_quinticStepScaled η c).differentiable (by decide) (γ s)).hasDerivAt).comp s hγ

private lemma hasDerivAt_deriv_quinticStepScaled_comp {η c : ℝ} {γ : ℝ → ℝ} {d s : ℝ}
    (hγ : HasDerivAt γ d s) :
    HasDerivAt (fun u ↦ deriv (quinticStepScaled η c) (γ u))
      (iteratedDeriv 2 (quinticStepScaled η c) (γ s) * d) s := by
  have h1 : ContDiff ℝ 1 (deriv (quinticStepScaled η c)) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (contDiff_quinticStepScaled η c)).2.2
  have hd : HasDerivAt (deriv (quinticStepScaled η c))
      (iteratedDeriv 2 (quinticStepScaled η c) (γ s)) (γ s) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (h1.differentiable (by decide) (γ s)).hasDerivAt
  exact hd.comp s hγ

private lemma hasDerivAt_rowFactor {J : Type*} [Fintype J] [DecidableEq J] (η c : ℝ)
    {γ : ℝ → J → ℝ} {γ' : J → ℝ} {s : ℝ} (hγ : ∀ j, HasDerivAt (fun u ↦ γ u j) (γ' j) s) :
    HasDerivAt (fun u ↦ 1 - ∏ j : J, quinticStepScaled η c (γ u j))
      (∑ j : J, (-deriv (quinticStepScaled η c) (γ s j) *
        ∏ k ∈ Finset.univ.erase j, quinticStepScaled η c (γ s k)) * γ' j) s := by
  refine (hasDerivAt_const s (1 : ℝ) |>.sub (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun j _ ↦ hasDerivAt_quinticStepScaled_comp (hγ j))).congr_deriv ?_
  rw [zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_eq_mul]; ring

/-- Directional derivative of `gordonSmoothIndicator η c` along any differentiable curve. -/
theorem hasDerivAt_gordonSmoothIndicator_comp {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (η c : ℝ) {γ : ℝ → I → J → ℝ} {γ' : I → J → ℝ} {s : ℝ}
    (hγ : ∀ i j, HasDerivAt (fun u ↦ γ u i j) (γ' i j) s) :
    HasDerivAt (fun u ↦ gordonSmoothIndicator η c (γ u))
      (∑ i : I, ∑ j : J, gordonSmoothIndicatorPartial η c i j (γ s) * γ' i j) s := by
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ ↦ hasDerivAt_rowFactor η c (fun j ↦ hγ i j)).congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [gordonSmoothIndicatorPartial_def]; ring

/-- Directional derivative of `gordonSmoothIndicatorPartial η c i j` along any differentiable
curve. -/
theorem hasDerivAt_gordonSmoothIndicatorPartial_comp {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (η c : ℝ) (i : I) (j : J)
    {γ : ℝ → I → J → ℝ} {γ' : I → J → ℝ} {s : ℝ}
    (hγ : ∀ l k, HasDerivAt (fun u ↦ γ u l k) (γ' l k) s) :
    HasDerivAt (fun u ↦ gordonSmoothIndicatorPartial η c i j (γ u))
      (∑ l : I, ∑ k : J, gordonSmoothIndicatorPartial2 η c i j l k (γ s) * γ' l k) s := by
  have hA : HasDerivAt
      (fun u ↦ ∏ l ∈ Finset.univ.erase i, (1 - ∏ k : J, quinticStepScaled η c (γ u l k)))
      (∑ l ∈ Finset.univ.erase i,
        (∏ r ∈ (Finset.univ.erase i).erase l, (1 - ∏ m : J, quinticStepScaled η c (γ s r m))) *
          ∑ k : J, (-deriv (quinticStepScaled η c) (γ s l k) *
            ∏ m ∈ Finset.univ.erase k, quinticStepScaled η c (γ s l m)) * γ' l k) s := by
    refine (HasDerivAt.fun_finsetProd (fun l _ ↦
      hasDerivAt_rowFactor η c (fun k ↦ hγ l k))).congr_deriv ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [smul_eq_mul]
  have hB1 : HasDerivAt (fun u ↦ -deriv (quinticStepScaled η c) (γ u i j))
      (-iteratedDeriv 2 (quinticStepScaled η c) (γ s i j) * γ' i j) s :=
    (hasDerivAt_deriv_quinticStepScaled_comp (hγ i j)).neg.congr_deriv (by ring)
  have hB2 : HasDerivAt (fun u ↦ ∏ k ∈ Finset.univ.erase j, quinticStepScaled η c (γ u i k))
      (∑ k ∈ Finset.univ.erase j, (∏ m ∈ (Finset.univ.erase j).erase k,
        quinticStepScaled η c (γ s i m)) *
        (deriv (quinticStepScaled η c) (γ s i k) * γ' i k)) s := by
    refine (HasDerivAt.fun_finsetProd (fun k _ ↦
      hasDerivAt_quinticStepScaled_comp (hγ i k))).congr_deriv ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_eq_mul]
  refine (hA.mul (hB1.mul hB2)).congr_deriv ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrow_i : (∑ k : J, gordonSmoothIndicatorPartial2 η c i j i k (γ s) * γ' i k) =
      (∏ r ∈ Finset.univ.erase i, (1 - ∏ m : J, quinticStepScaled η c (γ s r m))) *
        ((-iteratedDeriv 2 (quinticStepScaled η c) (γ s i j) * γ' i j) *
          (∏ k ∈ Finset.univ.erase j, quinticStepScaled η c (γ s i k)) +
        (-deriv (quinticStepScaled η c) (γ s i j)) * ∑ k ∈ Finset.univ.erase j,
          (∏ m ∈ (Finset.univ.erase j).erase k, quinticStepScaled η c (γ s i m)) *
            (deriv (quinticStepScaled η c) (γ s i k) * γ' i k)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by simp only [gordonSmoothIndicatorPartial2_def, ↓reduceIte]; ring)
      (Finset.sum_congr rfl fun k hk ↦ by
        simp only [gordonSmoothIndicatorPartial2_def,
          eq_false (Finset.mem_erase.mp hk).1.symm, ↓reduceIte]; ring)
  have hrow_ne : (∑ l ∈ Finset.univ.erase i, ∑ k : J,
        gordonSmoothIndicatorPartial2 η c i j l k (γ s) * γ' l k) =
      (∑ l ∈ Finset.univ.erase i, (∏ r ∈ (Finset.univ.erase i).erase l,
        (1 - ∏ m : J, quinticStepScaled η c (γ s r m))) * ∑ k : J,
          (-deriv (quinticStepScaled η c) (γ s l k) *
            ∏ m ∈ Finset.univ.erase k, quinticStepScaled η c (γ s l m)) * γ' l k) *
        (-deriv (quinticStepScaled η c) (γ s i j) *
          ∏ k ∈ Finset.univ.erase j, quinticStepScaled η c (γ s i k)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gordonSmoothIndicatorPartial2_def,
      eq_false (Finset.mem_erase.mp hl).1.symm, ↓reduceIte]; ring
  simp only [Pi.mul_apply]; rw [hrow_i, hrow_ne, add_comm]

end SmoothIndicator

end ProbabilityTheory

end
