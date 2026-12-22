module

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Modulus of Smoothness, Peetre's $K_2$-Functional, and Steklov Regularization

Reusable real-variable approximation infrastructure on the half-line `[0, ∞)`:
the forward-difference characterization of `Metric.modulusOfContinuity` on `Set.Ici (0 : ℝ)`,
the second-order modulus of smoothness `Metric.secondModulusIci`, the Sobolev-sup space
`BoundedContinuousFunction.IsTwiceBoundedDiffIci` of bounded continuous functions on `[0, ∞)`
with bounded continuous first and second derivatives, Taylor's integral remainder and quadratic
bound on `[0, ∞)`, Peetre's second-order $K$-functional `BoundedContinuousFunction.peetreK2Ici`,
and the DeVore–Lorentz equivalence between `peetreK2Ici f δ` and
`Metric.secondModulusIci f (Real.sqrt δ)` proved via the forward second-order Steklov mean.

## Main declarations
- `Metric.secondModulusIci`, `Metric.secondModulusIci_le_iff`, `Metric.secondModulusIci_mono`,
  `Metric.secondModulusIci_le_four_mul_norm`, `Metric.secondModulusIci_eq_sSup_sSup`.
- `Metric.modulusOfContinuity_Ici_eq_sSup_forward`,
  `Metric.modulusOfContinuity_Ici_eq_sSup_sSup`.
- `BoundedContinuousFunction.derivIci`, `BoundedContinuousFunction.secondDerivIci`,
  `BoundedContinuousFunction.secondDerivSupNormIci`,
  `BoundedContinuousFunction.IsTwiceBoundedDiffIci`.
- `BoundedContinuousFunction.taylor_integral_remainder_of_isTwiceBoundedDiffIci`,
  `BoundedContinuousFunction.taylor_sq_bound_of_isTwiceBoundedDiffIci`,
  `BoundedContinuousFunction.secondModulusIci_le_sq_mul_secondDerivSupNormIci`.
- `BoundedContinuousFunction.peetreK2Ici`,
  `BoundedContinuousFunction.peetreK2Ici_le_ten_mul_secondModulusIci`,
  `BoundedContinuousFunction.secondModulusIci_le_four_mul_peetreK2Ici`.
- `BoundedContinuousFunction.invOneAddSqIci`,
  `BoundedContinuousFunction.isTwiceBoundedDiffIci_invOneAddSqIci`,
  `BoundedContinuousFunction.secondModulusIci_invOneAddSqIci_pos`,
  `BoundedContinuousFunction.peetreK2Ici_invOneAddSqIci_pos`,
  `BoundedContinuousFunction.secondModulusIci_one`,
  `BoundedContinuousFunction.peetreK2Ici_one`.

## References

* Prashantkumar Patel, *Some Approximation Properties of New Families of Positive Linear
  Operators*, arXiv:1904.08635 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set MeasureTheory
open scoped BoundedContinuousFunction

namespace Metric

/-! ### Second-order modulus of smoothness on `[0, ∞)` -/

/-- Second-order forward-difference modulus of smoothness `ω₂(f, δ)` on `[0, ∞)`. -/
noncomputable def secondModulusIci (f : Set.Ici (0 : ℝ) → ℝ) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ ∧
    r = |f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
      2 * f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + f x|}

/-- Definitional equation for `Metric.secondModulusIci`. -/
lemma secondModulusIci_def (f : Set.Ici (0 : ℝ) → ℝ) (δ : ℝ) :
    secondModulusIci f δ =
      sSup {r : ℝ | ∃ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ ∧
        r = |f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
          2 * f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + f x|} := rfl

/-- The second-order modulus of smoothness `secondModulusIci f δ` is always nonnegative. -/
theorem secondModulusIci_nonneg (f : Set.Ici (0 : ℝ) → ℝ) (δ : ℝ) :
    0 ≤ secondModulusIci f δ :=
  Real.sSup_nonneg <| by rintro _ ⟨_, _, _, -, rfl⟩; exact abs_nonneg _

/-- For nonpositive step bound `δ ≤ 0`, `secondModulusIci f δ = 0`. -/
@[simp, grind =]
theorem secondModulusIci_of_nonpos (f : Set.Ici (0 : ℝ) → ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    secondModulusIci f δ = 0 := by
  have hempty : {r : ℝ | ∃ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ ∧
      r = |f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
        2 * f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + f x|} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hh, hle, -⟩; linarith
  rw [secondModulusIci_def, hempty, Real.sSup_empty]

/-- Constant functions have identically zero second-order modulus of smoothness on `[0, ∞)`. -/
@[simp]
theorem secondModulusIci_const (c : ℝ) (δ : ℝ) :
    secondModulusIci (fun _ : Set.Ici (0 : ℝ) ↦ c) δ = 0 :=
  le_antisymm
    (Real.sSup_le (by rintro _ ⟨_, _, _, -, rfl⟩; simp [show c - 2 * c + c = 0 by ring]) le_rfl)
    (secondModulusIci_nonneg _ δ)

/-- The zero function has identically zero second-order modulus of smoothness on `[0, ∞)`. -/
@[simp, grind =]
theorem secondModulusIci_zero_fun (δ : ℝ) :
    secondModulusIci (0 : Set.Ici (0 : ℝ) → ℝ) δ = 0 :=
  secondModulusIci_const 0 δ

private lemma abs_secondDiff_tri (a b c : ℝ) :
    |a - 2 * b + c| ≤ |a| + 2 * |b| + |c| := by
  calc
    |a - 2 * b + c| ≤ |a - 2 * b| + |c| := abs_add_le _ _
    _ ≤ (|a| + |2 * b|) + |c| := add_le_add (abs_sub _ _) le_rfl
    _ = |a| + 2 * |b| + |c| := by rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]

private lemma bddAbove_secondDiff_set {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ ∧
      r = |f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
        2 * f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + f x|} := by
  obtain ⟨M, hM⟩ := hf.subset_closedBall 0
  refine ⟨4 * max 0 M, ?_⟩
  have hpt : ∀ y : Set.Ici (0 : ℝ), |f y| ≤ max 0 M := fun y ↦ by
    have hy := mem_closedBall_zero_iff.mp (hM (mem_range_self y))
    rw [Real.norm_eq_abs] at hy
    exact hy.trans (le_max_right 0 M)
  rintro _ ⟨x, h, hh, -, rfl⟩
  linarith [abs_secondDiff_tri
      (f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩)
      (f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩) (f x),
    hpt ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩,
    hpt ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩, hpt x]

/-- Pointwise second-difference domination by `secondModulusIci` for bounded `f`. -/
theorem abs_secondDiff_le_secondModulusIci {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (x : Set.Ici (0 : ℝ)) {h δ : ℝ}
    (hh : 0 < h) (hδ : h ≤ δ) :
    |f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
      2 * f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + f x| ≤ secondModulusIci f δ :=
  le_csSup (bddAbove_secondDiff_set hf δ) ⟨x, h, hh, hδ, rfl⟩

/-- Upper-bound characterization of `secondModulusIci f δ` for bounded `f` and `0 ≤ C`. -/
theorem secondModulusIci_le_iff {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) {δ C : ℝ} (hC : 0 ≤ C) :
    secondModulusIci f δ ≤ C ↔
      ∀ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ →
        |f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
          2 * f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + f x| ≤ C :=
  ⟨fun hle x h hh hδ ↦ (abs_secondDiff_le_secondModulusIci hf x hh hδ).trans hle,
    fun hle ↦ Real.sSup_le (by rintro _ ⟨x, h, hh, hδ, rfl⟩; exact hle x h hh hδ) hC⟩

/-- Scale monotonicity of `secondModulusIci f` when `f` is bounded. -/
theorem secondModulusIci_mono {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) :
    Monotone (secondModulusIci f) := fun _ δ₂ hδ ↦
  (secondModulusIci_le_iff hf (secondModulusIci_nonneg f δ₂)).mpr fun x _ hh hle ↦
    abs_secondDiff_le_secondModulusIci hf x hh (hle.trans hδ)

/-- Subadditivity of `secondModulusIci` under pointwise addition of bounded functions. -/
theorem secondModulusIci_add_le {f g : Set.Ici (0 : ℝ) → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (hg : Bornology.IsBounded (Set.range g)) (δ : ℝ) :
    secondModulusIci (f + g) δ ≤ secondModulusIci f δ + secondModulusIci g δ := by
  refine Real.sSup_le ?_ (add_nonneg (secondModulusIci_nonneg f δ) (secondModulusIci_nonneg g δ))
  rintro _ ⟨x, h, hh, hle, rfl⟩
  have hsplit : (f + g) ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
      2 * (f + g) ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + (f + g) x =
      (f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
        2 * f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + f x) +
      (g ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩ -
        2 * g ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ + g x) := by
    simp only [Pi.add_apply]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_secondDiff_le_secondModulusIci hf x hh hle)
    (abs_secondDiff_le_secondModulusIci hg x hh hle))

/-- Uniform supremum bound `secondModulusIci f δ ≤ 4 * ‖f‖` for `f : Set.Ici (0 : ℝ) →ᵇ ℝ`. -/
theorem secondModulusIci_le_four_mul_norm (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (δ : ℝ) :
    secondModulusIci f δ ≤ 4 * ‖f‖ := by
  refine Real.sSup_le ?_ (mul_nonneg (by norm_num) (norm_nonneg f))
  rintro _ ⟨x, h, hh, -, rfl⟩
  have h1 : |f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm
      ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩
  have h2 : |f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩
  have h3 : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  linarith [abs_secondDiff_tri
    (f ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩)
    (f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩) (f x)]

/-- Nested supremum representation of `secondModulusIci f δ` over `h ∈ (0, δ]` and `x ∈ [0, ∞)`
for bounded `f` and `0 < δ`. -/
theorem secondModulusIci_eq_sSup_sSup {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) {δ : ℝ} (hδ : 0 < δ) :
    secondModulusIci f δ =
      sSup (Set.range fun h : Set.Ioc (0 : ℝ) δ ↦
        sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦
          |f ⟨(x : ℝ) + 2 * (h : ℝ), add_nonneg x.property
              (mul_nonneg zero_le_two h.property.1.le)⟩ -
            2 * f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ + f x|)) := by
  have hb : ∀ h : Set.Ioc (0 : ℝ) δ,
      BddAbove (Set.range fun x : Set.Ici (0 : ℝ) ↦
        |f ⟨(x : ℝ) + 2 * (h : ℝ), add_nonneg x.property (mul_nonneg zero_le_two h.property.1.le)⟩ -
          2 * f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ + f x|) := fun h ↦
    ⟨secondModulusIci f δ, by
      rintro _ ⟨x, rfl⟩
      exact abs_secondDiff_le_secondModulusIci hf x h.property.1 h.property.2⟩
  have houter_bdd : BddAbove (Set.range fun h : Set.Ioc (0 : ℝ) δ ↦
      sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦
        |f ⟨(x : ℝ) + 2 * (h : ℝ), add_nonneg x.property (mul_nonneg zero_le_two h.property.1.le)⟩ -
          2 * f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ + f x|)) :=
    ⟨secondModulusIci f δ, by
      rintro _ ⟨h, rfl⟩
      exact Real.sSup_le
        (by
          rintro _ ⟨x, rfl⟩
          exact abs_secondDiff_le_secondModulusIci hf x h.property.1 h.property.2)
        (secondModulusIci_nonneg f δ)⟩
  have houter_nn : 0 ≤ sSup (Set.range fun h : Set.Ioc (0 : ℝ) δ ↦
      sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦
        |f ⟨(x : ℝ) + 2 * (h : ℝ), add_nonneg x.property (mul_nonneg zero_le_two h.property.1.le)⟩ -
          2 * f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ + f x|)) :=
    Real.sSup_nonneg <| by
      rintro _ ⟨h, rfl⟩
      exact Real.sSup_nonneg <| by rintro _ ⟨x, rfl⟩; exact abs_nonneg _
  refine le_antisymm ?_ ?_
  · rw [secondModulusIci_le_iff hf houter_nn]
    intro x h hh hle
    let h' : Set.Ioc (0 : ℝ) δ := ⟨h, hh, hle⟩
    exact (le_csSup (hb h') ⟨x, rfl⟩).trans (le_csSup houter_bdd ⟨h', rfl⟩)
  · exact csSup_le ⟨_, ⟨⟨δ, hδ, le_rfl⟩, rfl⟩⟩ <| by
      rintro _ ⟨h, rfl⟩
      exact Real.sSup_le
        (by
          rintro _ ⟨x, rfl⟩
          exact abs_secondDiff_le_secondModulusIci hf x h.property.1 h.property.2)
        (secondModulusIci_nonneg f δ)

/-! ### First-order forward-difference bridge on `[0, ∞)` -/

private lemma isBounded_range_bcf (f : Set.Ici (0 : ℝ) →ᵇ ℝ) :
    Bornology.IsBounded (Set.range (f : Set.Ici (0 : ℝ) → ℝ)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm x)⟩

/-- Bridge equating `Metric.modulusOfContinuity f δ` for `f : Set.Ici (0 : ℝ) →ᵇ ℝ` with the
forward-difference supremum over `x ∈ [0, ∞)` and `0 < h ≤ δ`. -/
theorem modulusOfContinuity_Ici_eq_sSup_forward (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (δ : ℝ) :
    modulusOfContinuity f δ =
      sSup {r : ℝ | ∃ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ ∧
        r = |f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ - f x|} := by
  by_cases hδ : δ ≤ 0
  · rw [modulusOfContinuity_of_nonpos f hδ]
    have hempty : {r : ℝ | ∃ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ ∧
        r = |f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ - f x|} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hh, hle, -⟩; linarith
    rw [hempty, Real.sSup_empty]
  · push Not at hδ
    have hf_bdd : Bornology.IsBounded (f '' Set.univ) := by
      simpa [image_univ] using isBounded_range_bcf f
    have hpt : ∀ (x : Set.Ici (0 : ℝ)) {h : ℝ} (hh : 0 < h), h ≤ δ →
        |f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ - f x| ≤ modulusOfContinuity f δ :=
      fun x h hh hle ↦ by
        have hdist : dist (⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ : Set.Ici (0 : ℝ)) x ≤ δ := by
          rw [Subtype.dist_eq, Real.dist_eq]; simpa [abs_of_pos hh] using hle
        simpa [Real.norm_eq_abs, modulusOfContinuity_apply] using
          norm_sub_le_modulusOfContinuityOn hf_bdd (mem_univ _) (mem_univ _) hdist
    have hfwd_bdd : BddAbove {r : ℝ | ∃ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ ∧
        r = |f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ - f x|} :=
      ⟨modulusOfContinuity f δ, by rintro _ ⟨x, h, hh, hle, rfl⟩; exact hpt x hh hle⟩
    have hfwd_nn : 0 ≤ sSup {r : ℝ | ∃ (x : Set.Ici (0 : ℝ)) (h : ℝ) (hh : 0 < h), h ≤ δ ∧
        r = |f ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩ - f x|} :=
      Real.sSup_nonneg <| by rintro _ ⟨_, _, _, -, rfl⟩; exact abs_nonneg _
    refine le_antisymm ?_
      (Real.sSup_le (by rintro _ ⟨x, h, hh, hle, rfl⟩; exact hpt x hh hle)
        (modulusOfContinuity_nonneg f δ))
    rw [modulusOfContinuity_apply, modulusOfContinuityOn_le_iff hf_bdd hfwd_nn,
      max_eq_right hδ.le]
    intro x _ y _ hxy
    rw [Subtype.dist_eq, Real.dist_eq] at hxy
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy (x : ℝ) (y : ℝ) with hlt | heq | hgt
    · have hh : 0 < (y : ℝ) - (x : ℝ) := sub_pos.mpr hlt
      have hle : (y : ℝ) - (x : ℝ) ≤ δ := by rwa [abs_sub_comm, abs_of_pos hh] at hxy
      have hy_eq : (⟨(x : ℝ) +
          ((y : ℝ) - (x : ℝ)), add_nonneg x.property hh.le⟩ : Set.Ici (0 : ℝ)) = y :=
        Subtype.ext (by ring)
      rw [abs_sub_comm]
      exact le_csSup hfwd_bdd ⟨x, (y : ℝ) - (x : ℝ), hh, hle, by rw [hy_eq]⟩
    · rw [Subtype.ext heq, sub_self, abs_zero]; exact hfwd_nn
    · have hh : 0 < (x : ℝ) - (y : ℝ) := sub_pos.mpr hgt
      have hle : (x : ℝ) - (y : ℝ) ≤ δ := by rwa [abs_of_pos hh] at hxy
      have hx_eq : (⟨(y : ℝ) +
          ((x : ℝ) - (y : ℝ)), add_nonneg y.property hh.le⟩ : Set.Ici (0 : ℝ)) = x :=
        Subtype.ext (by ring)
      exact le_csSup hfwd_bdd ⟨y, (x : ℝ) - (y : ℝ), hh, hle, by rw [hx_eq]⟩

/-- Nested supremum representation of `Metric.modulusOfContinuity f δ` over `h ∈ (0, δ]` and
`x ∈ [0, ∞)` for `f : Set.Ici (0 : ℝ) →ᵇ ℝ` and `0 < δ`. -/
theorem modulusOfContinuity_Ici_eq_sSup_sSup (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    modulusOfContinuity f δ =
      sSup (Set.range fun h : Set.Ioc (0 : ℝ) δ ↦
        sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦
          |f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ - f x|)) := by
  have hf_bdd : Bornology.IsBounded (f '' Set.univ) := by
    simpa [image_univ] using isBounded_range_bcf f
  have hpt : ∀ (h : Set.Ioc (0 : ℝ) δ) (x : Set.Ici (0 : ℝ)),
      |f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ - f x| ≤
          modulusOfContinuity f δ :=
    fun h x ↦ by
      have hdist : dist (⟨(x : ℝ) +
          (h : ℝ), add_nonneg x.property h.property.1.le⟩ : Set.Ici (0 : ℝ)) x ≤ δ := by
        rw [Subtype.dist_eq, Real.dist_eq]; simpa [abs_of_pos h.property.1] using h.property.2
      simpa [Real.norm_eq_abs, modulusOfContinuity_apply] using
        norm_sub_le_modulusOfContinuityOn hf_bdd (mem_univ _) (mem_univ _) hdist
  have hb : ∀ h : Set.Ioc (0 : ℝ) δ,
      BddAbove (Set.range fun x : Set.Ici (0 : ℝ) ↦
        |f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ - f x|) := fun h ↦
    ⟨modulusOfContinuity f δ, by rintro _ ⟨x, rfl⟩; exact hpt h x⟩
  have houter_bdd : BddAbove (Set.range fun h : Set.Ioc (0 : ℝ) δ ↦
      sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦
        |f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ - f x|)) :=
    ⟨modulusOfContinuity f δ, by
      rintro _ ⟨h, rfl⟩
      exact Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact hpt h x) (modulusOfContinuity_nonneg f δ)⟩
  have houter_nn : 0 ≤ sSup (Set.range fun h : Set.Ioc (0 : ℝ) δ ↦
      sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦
        |f ⟨(x : ℝ) + (h : ℝ), add_nonneg x.property h.property.1.le⟩ - f x|)) :=
    Real.sSup_nonneg <| by
      rintro _ ⟨h, rfl⟩
      exact Real.sSup_nonneg <| by rintro _ ⟨x, rfl⟩; exact abs_nonneg _
  rw [modulusOfContinuity_Ici_eq_sSup_forward f δ]
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ houter_nn
    rintro _ ⟨x, h, hh, hle, rfl⟩
    exact (le_csSup (hb ⟨h, hh, hle⟩) ⟨x, rfl⟩).trans (le_csSup houter_bdd ⟨⟨h, hh, hle⟩, rfl⟩)
  · rw [← modulusOfContinuity_Ici_eq_sSup_forward f δ]
    exact csSup_le ⟨_, ⟨⟨δ, hδ, le_rfl⟩, rfl⟩⟩ <| by
      rintro _ ⟨h, rfl⟩
      exact Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact hpt h x) (modulusOfContinuity_nonneg f δ)

end Metric

namespace BoundedContinuousFunction

/-! ### The Sobolev-sup space `W²[0, ∞)` and canonical derivatives -/

/-- Canonical first derivative of `g : Set.Ici (0 : ℝ) →ᵇ ℝ` along `[0, ∞)`, defined via
`derivWithin` on `Set.Ici (0 : ℝ)`. -/
noncomputable def derivIci (g : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) : ℝ :=
  derivWithin (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩) (Set.Ici (0 : ℝ)) (x : ℝ)

/-- Definitional equation for `BoundedContinuousFunction.derivIci`. -/
lemma derivIci_def (g : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) :
    g.derivIci x =
      derivWithin (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩) (Set.Ici (0 : ℝ)) (x : ℝ) := rfl

/-- Canonical second derivative of `g : Set.Ici (0 : ℝ) →ᵇ ℝ` along `[0, ∞)`, defined via
iterated `derivWithin` on `Set.Ici (0 : ℝ)`. -/
noncomputable def secondDerivIci (g : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) : ℝ :=
  derivWithin (fun t : ℝ ↦ g.derivIci ⟨max t 0, le_max_right t 0⟩) (Set.Ici (0 : ℝ)) (x : ℝ)

/-- Definitional equation for `BoundedContinuousFunction.secondDerivIci`. -/
lemma secondDerivIci_def (g : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) :
    g.secondDerivIci x =
      derivWithin (fun t : ℝ ↦ g.derivIci ⟨max t 0, le_max_right t 0⟩)
        (Set.Ici (0 : ℝ)) (x : ℝ) := rfl

/-- Supremum norm `‖g''‖_∞` of the canonical second derivative on `[0, ∞)`. -/
noncomputable def secondDerivSupNormIci (g : Set.Ici (0 : ℝ) →ᵇ ℝ) : ℝ :=
  sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦ |g.secondDerivIci x|)

/-- Definitional equation for `BoundedContinuousFunction.secondDerivSupNormIci`. -/
lemma secondDerivSupNormIci_def (g : Set.Ici (0 : ℝ) →ᵇ ℝ) :
    g.secondDerivSupNormIci =
      sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦ |g.secondDerivIci x|) := rfl

/-- Nonnegativity of `secondDerivSupNormIci g`. -/
theorem secondDerivSupNormIci_nonneg (g : Set.Ici (0 : ℝ) →ᵇ ℝ) :
    0 ≤ g.secondDerivSupNormIci :=
  Real.sSup_nonneg <| by rintro _ ⟨_, rfl⟩; exact abs_nonneg _

/-- Membership predicate for `W²[0, ∞)`: `g : Set.Ici (0 : ℝ) →ᵇ ℝ` admits bounded continuous
first and second derivatives along `Set.Ici (0 : ℝ)`. -/
def IsTwiceBoundedDiffIci (g : Set.Ici (0 : ℝ) →ᵇ ℝ) : Prop :=
  ∃ (g' g'' : Set.Ici (0 : ℝ) →ᵇ ℝ),
    (∀ x : Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩)
        (g' x) (Set.Ici (0 : ℝ)) (x : ℝ)) ∧
    (∀ x : Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ g' ⟨max t 0, le_max_right t 0⟩)
        (g'' x) (Set.Ici (0 : ℝ)) (x : ℝ))

/-- Definitional equation for `BoundedContinuousFunction.IsTwiceBoundedDiffIci`. -/
lemma isTwiceBoundedDiffIci_def (g : Set.Ici (0 : ℝ) →ᵇ ℝ) :
    g.IsTwiceBoundedDiffIci =
      ∃ (g' g'' : Set.Ici (0 : ℝ) →ᵇ ℝ),
        (∀ x : Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩)
            (g' x) (Set.Ici (0 : ℝ)) (x : ℝ)) ∧
        (∀ x : Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun t : ℝ ↦ g' ⟨max t 0, le_max_right t 0⟩)
            (g'' x) (Set.Ici (0 : ℝ)) (x : ℝ)) := rfl

/-- Characterization of `IsTwiceBoundedDiffIci g`. -/
theorem isTwiceBoundedDiffIci_iff {g : Set.Ici (0 : ℝ) →ᵇ ℝ} :
    g.IsTwiceBoundedDiffIci ↔
      ∃ (g' g'' : Set.Ici (0 : ℝ) →ᵇ ℝ),
        (∀ x : Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩)
            (g' x) (Set.Ici (0 : ℝ)) (x : ℝ)) ∧
        (∀ x : Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun t : ℝ ↦ g' ⟨max t 0, le_max_right t 0⟩)
            (g'' x) (Set.Ici (0 : ℝ)) (x : ℝ)) := Iff.rfl

/-- If `g` has derivative `v` within `Set.Ici (0 : ℝ)` at `x`, then `g.derivIci x = v`. -/
theorem derivIci_eq_of_hasDerivWithinAt {g : Set.Ici (0 : ℝ) →ᵇ ℝ} {x : Set.Ici (0 : ℝ)} {v : ℝ}
    (h : HasDerivWithinAt (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩)
      v (Set.Ici (0 : ℝ)) (x : ℝ)) : g.derivIci x = v :=
  h.derivWithin (uniqueDiffOn_Ici (0 : ℝ) (x : ℝ) x.property)

/-- If `g.derivIci` has derivative `v` within `Set.Ici (0 : ℝ)` at `x`, then
`g.secondDerivIci x = v`. -/
theorem secondDerivIci_eq_of_hasDerivWithinAt {g : Set.Ici (0 : ℝ) →ᵇ ℝ} {x : Set.Ici (0 : ℝ)}
    {v : ℝ} (h : HasDerivWithinAt (fun t : ℝ ↦ g.derivIci ⟨max t 0, le_max_right t 0⟩)
      v (Set.Ici (0 : ℝ)) (x : ℝ)) : g.secondDerivIci x = v :=
  h.derivWithin (uniqueDiffOn_Ici (0 : ℝ) (x : ℝ) x.property)

/-- Every `g` satisfying `IsTwiceBoundedDiffIci` has first derivative `g.derivIci` along
`Set.Ici (0 : ℝ)`. -/
theorem IsTwiceBoundedDiffIci.hasDerivWithinAt_derivIci {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (x : Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩)
      (g.derivIci x) (Set.Ici (0 : ℝ)) (x : ℝ) := by
  obtain ⟨g', _, hg', _⟩ := hg
  rw [derivIci_eq_of_hasDerivWithinAt (hg' x)]
  exact hg' x

/-- Every `g` satisfying `IsTwiceBoundedDiffIci` has second derivative `g.secondDerivIci` along
`Set.Ici (0 : ℝ)`. -/
theorem IsTwiceBoundedDiffIci.hasDerivWithinAt_secondDerivIci {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (x : Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ g.derivIci ⟨max t 0, le_max_right t 0⟩)
      (g.secondDerivIci x) (Set.Ici (0 : ℝ)) (x : ℝ) := by
  obtain ⟨g', g'', hg', hg''⟩ := hg
  have hfun : (fun t : ℝ ↦ g.derivIci ⟨max t 0, le_max_right t 0⟩) =
      (fun t : ℝ ↦ g' ⟨max t 0, le_max_right t 0⟩) := by
    ext t; exact derivIci_eq_of_hasDerivWithinAt (hg' ⟨max t 0, le_max_right t 0⟩)
  have hd : HasDerivWithinAt (fun t : ℝ ↦ g.derivIci ⟨max t 0, le_max_right t 0⟩)
      (g'' x) (Set.Ici (0 : ℝ)) (x : ℝ) := by rw [hfun]; exact hg'' x
  rw [secondDerivIci_eq_of_hasDerivWithinAt hd]
  exact hd

/-- Continuity of `g.derivIci` for `g` in `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.continuous_derivIci {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) : Continuous g.derivIci := by
  obtain ⟨g', _, hg', _⟩ := hg
  have hEq : g.derivIci = g' := by ext x; exact derivIci_eq_of_hasDerivWithinAt (hg' x)
  rw [hEq]; exact g'.continuous

/-- Continuity of `g.secondDerivIci` for `g` in `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.continuous_secondDerivIci {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) : Continuous g.secondDerivIci := by
  obtain ⟨g', g'', hg', hg''⟩ := hg
  have hfun : (fun t : ℝ ↦ g.derivIci ⟨max t 0, le_max_right t 0⟩) =
      (fun t : ℝ ↦ g' ⟨max t 0, le_max_right t 0⟩) := by
    ext t; exact derivIci_eq_of_hasDerivWithinAt (hg' ⟨max t 0, le_max_right t 0⟩)
  have hEq : g.secondDerivIci = g'' := by
    ext x; refine secondDerivIci_eq_of_hasDerivWithinAt ?_; rw [hfun]; exact hg'' x
  rw [hEq]; exact g''.continuous

private lemma IsTwiceBoundedDiffIci.bddAbove_abs_secondDerivIci {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) :
    BddAbove (Set.range fun x : Set.Ici (0 : ℝ) ↦ |g.secondDerivIci x|) := by
  obtain ⟨g', g'', hg', hg''⟩ := hg
  have hfun : (fun t : ℝ ↦ g.derivIci ⟨max t 0, le_max_right t 0⟩) =
      (fun t : ℝ ↦ g' ⟨max t 0, le_max_right t 0⟩) := by
    ext t; exact derivIci_eq_of_hasDerivWithinAt (hg' ⟨max t 0, le_max_right t 0⟩)
  refine ⟨‖g''‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  have hx : g.secondDerivIci x = g'' x := by
    refine secondDerivIci_eq_of_hasDerivWithinAt ?_; rw [hfun]; exact hg'' x
  rw [hx]; simpa [Real.norm_eq_abs] using g''.norm_coe_le_norm x

/-- Pointwise bound `|g.secondDerivIci x| ≤ g.secondDerivSupNormIci` for `g` in `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.abs_secondDerivIci_le {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (x : Set.Ici (0 : ℝ)) :
    |g.secondDerivIci x| ≤ g.secondDerivSupNormIci :=
  le_csSup hg.bddAbove_abs_secondDerivIci ⟨x, rfl⟩

/-- Upper-bound characterization of `g.secondDerivSupNormIci` for `g` in `W²[0, ∞)` and `0 ≤ C`. -/
theorem IsTwiceBoundedDiffIci.secondDerivSupNormIci_le_iff {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) {C : ℝ} (hC : 0 ≤ C) :
    g.secondDerivSupNormIci ≤ C ↔ ∀ x : Set.Ici (0 : ℝ), |g.secondDerivIci x| ≤ C :=
  ⟨fun h x ↦ (hg.abs_secondDerivIci_le x).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hC⟩

/-- The canonical first derivative of a constant function on `[0, ∞)` vanishes. -/
@[simp, grind =]
theorem derivIci_const (c : ℝ) (x : Set.Ici (0 : ℝ)) :
    (BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) c).derivIci x = 0 :=
  derivIci_eq_of_hasDerivWithinAt (hasDerivWithinAt_const (x : ℝ) (Set.Ici (0 : ℝ)) c)

/-- The canonical first derivative of the zero function on `[0, ∞)` vanishes. -/
@[simp, grind =]
theorem derivIci_zero (x : Set.Ici (0 : ℝ)) :
    (0 : Set.Ici (0 : ℝ) →ᵇ ℝ).derivIci x = 0 :=
  derivIci_eq_of_hasDerivWithinAt (hasDerivWithinAt_const (x : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ))

/-- The canonical second derivative of a constant function on `[0, ∞)` vanishes. -/
@[simp, grind =]
theorem secondDerivIci_const (c : ℝ) (x : Set.Ici (0 : ℝ)) :
    (BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) c).secondDerivIci x = 0 := by
  refine secondDerivIci_eq_of_hasDerivWithinAt ?_
  have hfun : (fun t : ℝ ↦ (BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) c).derivIci
      ⟨max t 0, le_max_right t 0⟩) = fun _ ↦ (0 : ℝ) := by
    ext t; exact derivIci_const c ⟨max t 0, le_max_right t 0⟩
  rw [hfun]; exact hasDerivWithinAt_const (x : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)

/-- The canonical second derivative of the zero function on `[0, ∞)` vanishes. -/
@[simp, grind =]
theorem secondDerivIci_zero (x : Set.Ici (0 : ℝ)) :
    (0 : Set.Ici (0 : ℝ) →ᵇ ℝ).secondDerivIci x = 0 := by
  refine secondDerivIci_eq_of_hasDerivWithinAt ?_
  have hfun : (fun t : ℝ ↦ (0 : Set.Ici (0 : ℝ) →ᵇ ℝ).derivIci
      ⟨max t 0, le_max_right t 0⟩) = fun _ ↦ (0 : ℝ) := by
    ext t; exact derivIci_zero ⟨max t 0, le_max_right t 0⟩
  rw [hfun]; exact hasDerivWithinAt_const (x : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)

/-- The second-derivative supremum norm of a constant function vanishes. -/
@[simp, grind =]
theorem secondDerivSupNormIci_const (c : ℝ) :
    (BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) c).secondDerivSupNormIci = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨x, rfl⟩; simp) le_rfl) (secondDerivSupNormIci_nonneg _)

/-- The second-derivative supremum norm of the zero function vanishes. -/
@[simp, grind =]
theorem secondDerivSupNormIci_zero :
    (0 : Set.Ici (0 : ℝ) →ᵇ ℝ).secondDerivSupNormIci = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨x, rfl⟩; simp) le_rfl) (secondDerivSupNormIci_nonneg _)

/-- Constant functions belong to `W²[0, ∞)`. -/
@[simp]
theorem isTwiceBoundedDiffIci_const (c : ℝ) :
    (BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) c).IsTwiceBoundedDiffIci :=
  ⟨0, 0, fun x ↦ hasDerivWithinAt_const (x : ℝ) (Set.Ici (0 : ℝ)) c,
    fun x ↦ hasDerivWithinAt_const (x : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)⟩

/-- The zero function belongs to `W²[0, ∞)`. -/
@[simp]
theorem isTwiceBoundedDiffIci_zero :
    (0 : Set.Ici (0 : ℝ) →ᵇ ℝ).IsTwiceBoundedDiffIci :=
  ⟨0, 0, fun x ↦ hasDerivWithinAt_const (x : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ),
    fun x ↦ hasDerivWithinAt_const (x : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)⟩

/-- Addition closure of `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.add {g₁ g₂ : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (h₁ : g₁.IsTwiceBoundedDiffIci) (h₂ : g₂.IsTwiceBoundedDiffIci) :
    (g₁ + g₂).IsTwiceBoundedDiffIci := by
  obtain ⟨g₁', g₁'', hg₁', hg₁''⟩ := h₁
  obtain ⟨g₂', g₂'', hg₂', hg₂''⟩ := h₂
  exact ⟨g₁' + g₂', g₁'' + g₂'', fun x ↦ (hg₁' x).add (hg₂' x), fun x ↦ (hg₁'' x).add (hg₂'' x)⟩

/-- Scalar-multiplication closure of `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.smul {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (c : ℝ) :
    (c • g).IsTwiceBoundedDiffIci := by
  obtain ⟨g', g'', hg', hg''⟩ := hg
  exact ⟨c • g', c • g'', fun x ↦ (hg' x).const_mul c, fun x ↦ (hg'' x).const_mul c⟩

/-- Subtraction closure of `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.sub {g₁ g₂ : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (h₁ : g₁.IsTwiceBoundedDiffIci) (h₂ : g₂.IsTwiceBoundedDiffIci) :
    (g₁ - g₂).IsTwiceBoundedDiffIci := by
  obtain ⟨g₁', g₁'', hg₁', hg₁''⟩ := h₁
  obtain ⟨g₂', g₂'', hg₂', hg₂''⟩ := h₂
  exact ⟨g₁' - g₂', g₁'' - g₂'', fun x ↦ (hg₁' x).sub (hg₂' x), fun x ↦ (hg₁'' x).sub (hg₂'' x)⟩

/-- Additivity of `derivIci` on `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.derivIci_add {g₁ g₂ : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (h₁ : g₁.IsTwiceBoundedDiffIci) (h₂ : g₂.IsTwiceBoundedDiffIci) (x : Set.Ici (0 : ℝ)) :
    (g₁ + g₂).derivIci x = g₁.derivIci x + g₂.derivIci x :=
  derivIci_eq_of_hasDerivWithinAt
    ((h₁.hasDerivWithinAt_derivIci x).add (h₂.hasDerivWithinAt_derivIci x))

/-- Additivity of `secondDerivIci` on `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.secondDerivIci_add {g₁ g₂ : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (h₁ : g₁.IsTwiceBoundedDiffIci) (h₂ : g₂.IsTwiceBoundedDiffIci) (x : Set.Ici (0 : ℝ)) :
    (g₁ + g₂).secondDerivIci x = g₁.secondDerivIci x + g₂.secondDerivIci x := by
  refine secondDerivIci_eq_of_hasDerivWithinAt ?_
  have hfun : (fun t : ℝ ↦ (g₁ + g₂).derivIci ⟨max t 0, le_max_right t 0⟩) =
      (fun t : ℝ ↦ g₁.derivIci ⟨max t 0, le_max_right t 0⟩ +
        g₂.derivIci ⟨max t 0, le_max_right t 0⟩) := by
    ext t; exact h₁.derivIci_add h₂ ⟨max t 0, le_max_right t 0⟩
  rw [hfun]
  exact (h₁.hasDerivWithinAt_secondDerivIci x).add (h₂.hasDerivWithinAt_secondDerivIci x)

/-- Subadditivity of `secondDerivSupNormIci` on `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.secondDerivSupNormIci_add_le {g₁ g₂ : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (h₁ : g₁.IsTwiceBoundedDiffIci) (h₂ : g₂.IsTwiceBoundedDiffIci) :
    (g₁ + g₂).secondDerivSupNormIci ≤ g₁.secondDerivSupNormIci + g₂.secondDerivSupNormIci := by
  rw [(h₁.add h₂).secondDerivSupNormIci_le_iff
    (add_nonneg (secondDerivSupNormIci_nonneg g₁) (secondDerivSupNormIci_nonneg g₂))]
  intro x; rw [h₁.secondDerivIci_add h₂ x]
  exact (abs_add_le _ _).trans
    (add_le_add (h₁.abs_secondDerivIci_le x) (h₂.abs_secondDerivIci_le x))

/-- Homogeneity of `derivIci` under scalar multiplication on `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.derivIci_smul {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (c : ℝ) (x : Set.Ici (0 : ℝ)) :
    (c • g).derivIci x = c * g.derivIci x :=
  derivIci_eq_of_hasDerivWithinAt ((hg.hasDerivWithinAt_derivIci x).const_mul c)

/-- Homogeneity of `secondDerivIci` under scalar multiplication on `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.secondDerivIci_smul {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (c : ℝ) (x : Set.Ici (0 : ℝ)) :
    (c • g).secondDerivIci x = c * g.secondDerivIci x := by
  refine secondDerivIci_eq_of_hasDerivWithinAt ?_
  have hfun : (fun t : ℝ ↦ (c • g).derivIci ⟨max t 0, le_max_right t 0⟩) =
      (fun t : ℝ ↦ c * g.derivIci ⟨max t 0, le_max_right t 0⟩) := by
    ext t; exact hg.derivIci_smul c ⟨max t 0, le_max_right t 0⟩
  rw [hfun]; exact (hg.hasDerivWithinAt_secondDerivIci x).const_mul c

/-- Absolute homogeneity of `secondDerivSupNormIci` under scalar multiplication on `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.secondDerivSupNormIci_smul {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (c : ℝ) :
    (c • g).secondDerivSupNormIci = |c| * g.secondDerivSupNormIci := by
  rw [secondDerivSupNormIci_def, secondDerivSupNormIci_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext r
  simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨|g.secondDerivIci x|, ⟨x, rfl⟩,
      hx ▸ by rw [hg.secondDerivIci_smul c x, abs_mul]⟩,
    fun ⟨_, ⟨x, rfl⟩, hr⟩ ↦ ⟨x, hr ▸ by rw [hg.secondDerivIci_smul c x, abs_mul]⟩⟩

/-- Subtraction linearity of `derivIci` on `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.derivIci_sub {g₁ g₂ : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (h₁ : g₁.IsTwiceBoundedDiffIci) (h₂ : g₂.IsTwiceBoundedDiffIci) (x : Set.Ici (0 : ℝ)) :
    (g₁ - g₂).derivIci x = g₁.derivIci x - g₂.derivIci x :=
  derivIci_eq_of_hasDerivWithinAt
    ((h₁.hasDerivWithinAt_derivIci x).sub (h₂.hasDerivWithinAt_derivIci x))

/-- Subtraction linearity of `secondDerivIci` on `W²[0, ∞)`. -/
theorem IsTwiceBoundedDiffIci.secondDerivIci_sub {g₁ g₂ : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (h₁ : g₁.IsTwiceBoundedDiffIci) (h₂ : g₂.IsTwiceBoundedDiffIci) (x : Set.Ici (0 : ℝ)) :
    (g₁ - g₂).secondDerivIci x = g₁.secondDerivIci x - g₂.secondDerivIci x := by
  refine secondDerivIci_eq_of_hasDerivWithinAt ?_
  have hfun : (fun t : ℝ ↦ (g₁ - g₂).derivIci ⟨max t 0, le_max_right t 0⟩) =
      (fun t : ℝ ↦ g₁.derivIci ⟨max t 0, le_max_right t 0⟩ -
        g₂.derivIci ⟨max t 0, le_max_right t 0⟩) := by
    ext t; exact h₁.derivIci_sub h₂ ⟨max t 0, le_max_right t 0⟩
  rw [hfun]
  exact (h₁.hasDerivWithinAt_secondDerivIci x).sub (h₂.hasDerivWithinAt_secondDerivIci x)

/-! ### Taylor integral remainder, quadratic bound, and second-modulus bound -/

/-- First-order Taylor formula with integral remainder on `[0, ∞)` for `g` in `W²[0, ∞)`. -/
theorem taylor_integral_remainder_of_isTwiceBoundedDiffIci {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (x t : Set.Ici (0 : ℝ)) :
    g t - g x - g.derivIci x * ((t : ℝ) - x) =
      ∫ s in (x : ℝ)..(t : ℝ),
        ((t : ℝ) - s) * g.secondDerivIci ⟨max s 0, le_max_right s 0⟩ := by
  let extG : ℝ → ℝ := fun s ↦ g ⟨max s 0, le_max_right s 0⟩
  let extG' : ℝ → ℝ := fun s ↦ g.derivIci ⟨max s 0, le_max_right s 0⟩
  let extG'' : ℝ → ℝ := fun s ↦ g.secondDerivIci ⟨max s 0, le_max_right s 0⟩
  let φ : ℝ → ℝ := fun s ↦ extG s + extG' s * ((t : ℝ) - s)
  have hcont_clamp : Continuous (fun s : ℝ ↦ (⟨max s 0, le_max_right s 0⟩ : Set.Ici (0 : ℝ))) :=
    Continuous.subtype_mk (continuous_id.max continuous_const) _
  have hcont_φ : Continuous φ :=
    (g.continuous.comp hcont_clamp).add
      ((hg.continuous_derivIci.comp hcont_clamp).mul (continuous_const.sub continuous_id))
  have hcont_integrand : Continuous (fun s : ℝ ↦ ((t : ℝ) - s) * extG'' s) :=
    (continuous_const.sub continuous_id).mul (hg.continuous_secondDerivIci.comp hcont_clamp)
  have hderiv : ∀ s ∈ Set.Ioo (min (x : ℝ) (t : ℝ)) (max (x : ℝ) (t : ℝ)),
      HasDerivWithinAt φ (((t : ℝ) - s) * extG'' s) (Set.Ioi s) s := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans (le_min x.property t.property) hs.1.le
    have hd1 : HasDerivWithinAt extG (extG' s) (Set.Ici (0 : ℝ)) s := by
      simpa [extG, extG', max_eq_left hs0] using hg.hasDerivWithinAt_derivIci ⟨s, hs0⟩
    have hd2 : HasDerivWithinAt extG' (extG'' s) (Set.Ici (0 : ℝ)) s := by
      simpa [extG', extG'', max_eq_left hs0] using hg.hasDerivWithinAt_secondDerivIci ⟨s, hs0⟩
    have hd3 : HasDerivWithinAt (fun u : ℝ ↦ (t : ℝ) - u) (-1) (Set.Ici (0 : ℝ)) s :=
      ((hasDerivAt_id s).const_sub (t : ℝ)).hasDerivWithinAt
    have hsum := hd1.add (hd2.mul hd3)
    have hval : extG' s + (extG'' s * ((t : ℝ) - s) + extG' s * -1) = ((t : ℝ) - s) * extG'' s := by
      ring
    rw [hval] at hsum
    exact hsum.mono (fun u hu ↦ le_trans hs0 (le_of_lt hu))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_φ.continuousOn hderiv
    (hcont_integrand.intervalIntegrable (x : ℝ) (t : ℝ))
  have hφt : φ (t : ℝ) = g t := by simp [φ, extG, max_eq_left t.property]
  have hφx : φ (x : ℝ) = g x + g.derivIci x * ((t : ℝ) - x) := by
    simp [φ, extG, extG', max_eq_left x.property]
  rw [hftc, hφt, hφx]; ring

/-- Quadratic Taylor remainder bound on `[0, ∞)` for `g` in `W²[0, ∞)`. -/
theorem taylor_sq_bound_of_isTwiceBoundedDiffIci {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) (x t : Set.Ici (0 : ℝ)) :
    |g t - g x - g.derivIci x * ((t : ℝ) - x)| ≤
      (g.secondDerivSupNormIci / 2) * ((t : ℝ) - x) ^ 2 := by
  rw [taylor_integral_remainder_of_isTwiceBoundedDiffIci hg x t]
  let M : ℝ := g.secondDerivSupNormIci
  have hcont_clamp : Continuous (fun s : ℝ ↦ (⟨max s 0, le_max_right s 0⟩ : Set.Ici (0 : ℝ))) :=
    Continuous.subtype_mk (continuous_id.max continuous_const) _
  have hcont_integrand : Continuous (fun s : ℝ ↦
      ((t : ℝ) - s) * g.secondDerivIci ⟨max s 0, le_max_right s 0⟩) :=
    (continuous_const.sub continuous_id).mul (hg.continuous_secondDerivIci.comp hcont_clamp)
  rcases le_total (x : ℝ) (t : ℝ) with hxt | htx
  · have hbound : ∀ s ∈ Set.Icc (x : ℝ) (t : ℝ),
        |((t : ℝ) - s) * g.secondDerivIci ⟨max s 0, le_max_right s 0⟩| ≤
          ((t : ℝ) - s) * M := fun s hs ↦ by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (hg.abs_secondDerivIci_le _) (sub_nonneg.mpr hs.2)
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (f := fun s ↦ ((t : ℝ) - s) * g.secondDerivIci ⟨max s 0, le_max_right s 0⟩) (μ := volume) hxt
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hxt
      (hcont_integrand.abs.intervalIntegrable (x : ℝ) (t : ℝ))
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
        (x : ℝ) (t : ℝ))
      hbound
    have heval : ∫ s in (x : ℝ)..(t : ℝ), ((t : ℝ) - s) * M = (M / 2) * ((t : ℝ) - x) ^ 2 := by
      have hd : ∀ s ∈ Set.uIcc (x : ℝ) (t : ℝ),
          HasDerivAt (fun u : ℝ ↦ -(M / 2) * ((t : ℝ) - u) ^ 2) (((t : ℝ) - s) * M) s := by
        intro s _
        have hsub : HasDerivAt (fun u : ℝ ↦ (t : ℝ) - u) (-1) s :=
          (hasDerivAt_id s).const_sub (t : ℝ)
        convert (hsub.pow 2).const_mul (-(M / 2)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)]
      ring
    exact h1.trans (h2.trans_eq heval)
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hbound : ∀ s ∈ Set.Icc (t : ℝ) (x : ℝ),
        |((t : ℝ) - s) * g.secondDerivIci ⟨max s 0, le_max_right s 0⟩| ≤
          (s - (t : ℝ)) * M := fun s hs ↦ by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact mul_le_mul_of_nonneg_left (hg.abs_secondDerivIci_le _) (sub_nonneg.mpr hs.1)
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (f := fun s ↦ ((t : ℝ) - s) * g.secondDerivIci ⟨max s 0, le_max_right s 0⟩) (μ := volume) htx
    have h2 := intervalIntegral.integral_mono_on (μ := volume) htx
      (hcont_integrand.abs.intervalIntegrable (t : ℝ) (x : ℝ))
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable
        (t : ℝ) (x : ℝ))
      hbound
    have heval : ∫ s in (t : ℝ)..(x : ℝ), (s - (t : ℝ)) * M = (M / 2) * ((t : ℝ) - x) ^ 2 := by
      have hd : ∀ s ∈ Set.uIcc (t : ℝ) (x : ℝ),
          HasDerivAt (fun u : ℝ ↦ (M / 2) * (u - (t : ℝ)) ^ 2) ((s - (t : ℝ)) * M) s := by
        intro s _
        have hsub : HasDerivAt (fun u : ℝ ↦ u - (t : ℝ)) 1 s :=
          (hasDerivAt_id s).sub_const (t : ℝ)
        convert (hsub.pow 2).const_mul (M / 2) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)]
      ring
    exact h1.trans (h2.trans_eq heval)

private lemma isBounded_range_coe (f : Set.Ici (0 : ℝ) →ᵇ ℝ) :
    Bornology.IsBounded (Set.range (f : Set.Ici (0 : ℝ) → ℝ)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨‖f‖, by rintro _ ⟨y, rfl⟩; exact mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm y)⟩

/-- Second-order modulus bound `ω₂(g, δ) ≤ δ² ‖g''‖_∞` for `g` in `W²[0, ∞)` and `0 ≤ δ`. -/
theorem secondModulusIci_le_sq_mul_secondDerivSupNormIci {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.secondModulusIci g δ ≤ δ ^ 2 * g.secondDerivSupNormIci := by
  rw [Metric.secondModulusIci_le_iff (isBounded_range_coe g)
    (mul_nonneg (sq_nonneg δ) (secondDerivSupNormIci_nonneg g))]
  intro x h hh hle
  let y : Set.Ici (0 : ℝ) := ⟨(x : ℝ) + h, add_nonneg x.property hh.le⟩
  let z : Set.Ici (0 : ℝ) := ⟨(x : ℝ) + 2 * h, add_nonneg x.property (mul_nonneg zero_le_two hh.le)⟩
  have h1 := taylor_sq_bound_of_isTwiceBoundedDiffIci hg y z
  have h2 := taylor_sq_bound_of_isTwiceBoundedDiffIci hg y x
  rw [show (z : ℝ) - (y : ℝ) = h by dsimp [y, z]; ring] at h1
  rw [show (x : ℝ) - (y : ℝ) = -h by dsimp [y]; ring, neg_sq] at h2
  have hcomb : g z - 2 * g y + g x =
      (g z - g y - g.derivIci y * h) + (g x - g y - g.derivIci y * -h) := by ring
  have hstep : |g z - 2 * g y + g x| ≤ h ^ 2 * g.secondDerivSupNormIci := by
    rw [hcomb]; linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
  have hsq : h ^ 2 ≤ δ ^ 2 := by
    simpa only [sq] using mul_le_mul hle hle hh.le hδ
  exact hstep.trans (mul_le_mul_of_nonneg_right hsq (secondDerivSupNormIci_nonneg g))

/-! ### Peetre's second-order $K$-functional on `[0, ∞)` -/

/-- Peetre's second-order $K$-functional
`K₂(f, δ) = inf_{g ∈ W²[0, ∞)} (‖f - g‖_∞ + δ ‖g''‖_∞)` on `Set.Ici (0 : ℝ) →ᵇ ℝ`. -/
noncomputable def peetreK2Ici (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (δ : ℝ) : ℝ :=
  sInf (Set.range fun g : {g : Set.Ici (0 : ℝ) →ᵇ ℝ // g.IsTwiceBoundedDiffIci} ↦
    ‖f - g.val‖ + δ * g.val.secondDerivSupNormIci)

/-- Definitional equation for `BoundedContinuousFunction.peetreK2Ici`. -/
lemma peetreK2Ici_def (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (δ : ℝ) :
    peetreK2Ici f δ =
      sInf (Set.range fun g : {g : Set.Ici (0 : ℝ) →ᵇ ℝ // g.IsTwiceBoundedDiffIci} ↦
        ‖f - g.val‖ + δ * g.val.secondDerivSupNormIci) := rfl

private lemma bddBelow_peetreK2Ici_set (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    BddBelow (Set.range fun g : {g : Set.Ici (0 : ℝ) →ᵇ ℝ // g.IsTwiceBoundedDiffIci} ↦
      ‖f - g.val‖ + δ * g.val.secondDerivSupNormIci) :=
  ⟨0, by
    rintro _ ⟨g, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg hδ (secondDerivSupNormIci_nonneg g.val))⟩

/-- Nonnegativity of `peetreK2Ici f δ` for `0 ≤ δ`. -/
theorem peetreK2Ici_nonneg (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ peetreK2Ici f δ :=
  Real.sInf_nonneg <| by
    rintro _ ⟨g, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg hδ (secondDerivSupNormIci_nonneg g.val))

/-- Upper bound `peetreK2Ici f δ ≤ ‖f - g‖ + δ * g.secondDerivSupNormIci` for any `g` in
`W²[0, ∞)` and `0 ≤ δ`. -/
theorem peetreK2Ici_le (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {g : Set.Ici (0 : ℝ) →ᵇ ℝ}
    (hg : g.IsTwiceBoundedDiffIci) {δ : ℝ} (hδ : 0 ≤ δ) :
    peetreK2Ici f δ ≤ ‖f - g‖ + δ * g.secondDerivSupNormIci :=
  csInf_le (bddBelow_peetreK2Ici_set f hδ) ⟨⟨g, hg⟩, rfl⟩

/-- Bound `peetreK2Ici f δ ≤ ‖f‖` obtained by testing `g = 0` for `0 ≤ δ`. -/
theorem peetreK2Ici_le_norm (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    peetreK2Ici f δ ≤ ‖f‖ := by
  simpa using peetreK2Ici_le f isTwiceBoundedDiffIci_zero hδ

/-- Peetre's $K_2$-functional vanishes on the zero function for `0 ≤ δ`. -/
@[simp, grind =]
theorem peetreK2Ici_zero_fun {δ : ℝ} (hδ : 0 ≤ δ) :
    peetreK2Ici (0 : Set.Ici (0 : ℝ) →ᵇ ℝ) δ = 0 :=
  le_antisymm (by simpa using peetreK2Ici_le_norm (0 : Set.Ici (0 : ℝ) →ᵇ ℝ) hδ)
    (peetreK2Ici_nonneg 0 hδ)

/-- Peetre's $K_2$-functional vanishes on constant functions for `0 ≤ δ`. -/
@[simp, grind =]
theorem peetreK2Ici_const (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    peetreK2Ici (BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) c) δ = 0 := by
  refine le_antisymm ?_ (peetreK2Ici_nonneg _ hδ)
  simpa using peetreK2Ici_le (BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) c)
    (isTwiceBoundedDiffIci_const c) hδ

/-! ### Forward second-order Steklov mean and DeVore–Lorentz equivalence -/

private noncomputable def extendIci (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (s : ℝ) : ℝ :=
  f ⟨max s 0, le_max_right s 0⟩

private lemma continuous_extendIci (f : Set.Ici (0 : ℝ) →ᵇ ℝ) : Continuous (extendIci f) :=
  f.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)

private lemma abs_extendIci_le (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (s : ℝ) : |extendIci f s| ≤ ‖f‖ := by
  simpa [extendIci, Real.norm_eq_abs] using f.norm_coe_le_norm ⟨max s 0, le_max_right s 0⟩

private noncomputable def antideriv1 (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, extendIci f s

private lemma hasDerivAt_antideriv1 (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (y : ℝ) :
    HasDerivAt (antideriv1 f) (extendIci f y) y :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_extendIci f).intervalIntegrable 0 y)
    ((continuous_extendIci f).stronglyMeasurableAtFilter volume (nhds y))
    (continuous_extendIci f).continuousAt

private lemma continuous_antideriv1 (f : Set.Ici (0 : ℝ) →ᵇ ℝ) : Continuous (antideriv1 f) :=
  Differentiable.continuous fun y ↦ (hasDerivAt_antideriv1 f y).differentiableAt

private lemma antideriv1_add_sub (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (a r : ℝ) :
    antideriv1 f (a + r) - antideriv1 f a = ∫ v in (0 : ℝ)..r, extendIci f (a + v) := by
  have h1 : antideriv1 f a + ∫ s in a..(a + r), extendIci f s = antideriv1 f (a + r) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_extendIci f).intervalIntegrable 0 a)
      ((continuous_extendIci f).intervalIntegrable a (a + r))
  have h2 : ∫ v in (0 : ℝ)..r, extendIci f (a + v) = ∫ s in a..(a + r), extendIci f s := by
    have h := intervalIntegral.integral_comp_add_left (extendIci f) a (a := 0) (b := r)
    rwa [add_zero] at h
  linarith

private noncomputable def antideriv2 (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, antideriv1 f s

private lemma hasDerivAt_antideriv2 (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (y : ℝ) :
    HasDerivAt (antideriv2 f) (antideriv1 f y) y :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_antideriv1 f).intervalIntegrable 0 y)
    ((continuous_antideriv1 f).stronglyMeasurableAtFilter volume (nhds y))
    (continuous_antideriv1 f).continuousAt

private lemma antideriv2_add_sub (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (a r : ℝ) :
    antideriv2 f (a + r) - antideriv2 f a = ∫ u in (0 : ℝ)..r, antideriv1 f (a + u) := by
  have h1 : antideriv2 f a + ∫ s in a..(a + r), antideriv1 f s = antideriv2 f (a + r) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_antideriv1 f).intervalIntegrable 0 a)
      ((continuous_antideriv1 f).intervalIntegrable a (a + r))
  have h2 : ∫ u in (0 : ℝ)..r, antideriv1 f (a + u) = ∫ s in a..(a + r), antideriv1 f s := by
    have h := intervalIntegral.integral_comp_add_left (antideriv1 f) a (a := 0) (b := r)
    rwa [add_zero] at h
  linarith

private noncomputable def steklovAvgFun (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (r x : ℝ) : ℝ :=
  r⁻¹ ^ 2 * (antideriv2 f (x + 2 * r) - 2 * antideriv2 f (x + r) + antideriv2 f x)

private noncomputable def steklovAvgDerivFun (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (r x : ℝ) : ℝ :=
  r⁻¹ ^ 2 * (antideriv1 f (x + 2 * r) - 2 * antideriv1 f (x + r) + antideriv1 f x)

private noncomputable def steklovAvgSecondDerivFun (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (r x : ℝ) : ℝ :=
  r⁻¹ ^ 2 * (extendIci f (x + 2 * r) - 2 * extendIci f (x + r) + extendIci f x)

private lemma hasDerivAt_comp_add_const {φ : ℝ → ℝ} {v c x : ℝ} (h : HasDerivAt φ v (x + c)) :
    HasDerivAt (fun t : ℝ ↦ φ (t + c)) v x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 x := (hasDerivAt_id x).add_const c
  simpa only [Function.comp_def, mul_one] using h.comp x h1

private lemma hasDerivAt_steklovAvgFun (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (r x : ℝ) :
    HasDerivAt (steklovAvgFun f r) (steklovAvgDerivFun f r x) x :=
  (((hasDerivAt_comp_add_const (hasDerivAt_antideriv2 f (x + 2 * r))).sub
    ((hasDerivAt_comp_add_const (hasDerivAt_antideriv2 f (x + r))).const_mul 2)).add
    (hasDerivAt_antideriv2 f x)).const_mul (r⁻¹ ^ 2)

private lemma hasDerivAt_steklovAvgDerivFun (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (r x : ℝ) :
    HasDerivAt (steklovAvgDerivFun f r) (steklovAvgSecondDerivFun f r x) x :=
  (((hasDerivAt_comp_add_const (hasDerivAt_antideriv1 f (x + 2 * r))).sub
    ((hasDerivAt_comp_add_const (hasDerivAt_antideriv1 f (x + r))).const_mul 2)).add
    (hasDerivAt_antideriv1 f x)).const_mul (r⁻¹ ^ 2)

private lemma steklovAvgFun_eq_double_integral (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (r x : ℝ) :
    steklovAvgFun f r x =
      r⁻¹ ^ 2 * ∫ u in (0 : ℝ)..r, ∫ v in (0 : ℝ)..r, extendIci f (x + u + v) := by
  unfold steklovAvgFun
  congr 1
  have hrew : antideriv2 f (x + 2 * r) - 2 * antideriv2 f (x + r) + antideriv2 f x =
      (antideriv2 f ((x + r) + r) - antideriv2 f (x + r)) -
        (antideriv2 f (x + r) - antideriv2 f x) := by
    rw [show x + 2 * r = (x + r) + r by ring]; ring
  rw [hrew, antideriv2_add_sub, antideriv2_add_sub]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ antideriv1 f (x + r + u)) volume 0 r :=
    ((continuous_antideriv1 f).comp (continuous_const.add continuous_id)).intervalIntegrable 0 r
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ antideriv1 f (x + u)) volume 0 r :=
    ((continuous_antideriv1 f).comp (continuous_const.add continuous_id)).intervalIntegrable 0 r
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show x + r + u = (x + u) + r by ring, antideriv1_add_sub]

private lemma abs_steklovAvgFun_le (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |steklovAvgFun f r x| ≤ ‖f‖ := by
  rw [steklovAvgFun_eq_double_integral, abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
  have hinner : ∀ u : ℝ, ‖∫ v in (0 : ℝ)..r, extendIci f (x + u + v)‖ ≤ ‖f‖ * r := fun u ↦ by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := ‖f‖)
      (f := fun v ↦ extendIci f (x + u + v))
      (fun v _ ↦ by rw [Real.norm_eq_abs]; exact abs_extendIci_le f _)
    simpa [abs_of_pos hr] using h
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
    (C := ‖f‖ * r) (f := fun u ↦ ∫ v in (0 : ℝ)..r, extendIci f (x + u + v)) (fun u _ ↦ hinner u)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr] at houter
  exact (mul_le_mul_of_nonneg_left houter (sq_nonneg r⁻¹)).trans_eq (by field_simp)

private lemma abs_steklovAvgDerivFun_le (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |steklovAvgDerivFun f r x| ≤ (2 / r) * ‖f‖ := by
  unfold steklovAvgDerivFun
  have hrew : antideriv1 f (x + 2 * r) - 2 * antideriv1 f (x + r) + antideriv1 f x =
      (antideriv1 f ((x + r) + r) - antideriv1 f (x + r)) -
        (antideriv1 f (x + r) - antideriv1 f x) := by
    rw [show x + 2 * r = (x + r) + r by ring]; ring
  rw [hrew, antideriv1_add_sub, antideriv1_add_sub, abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
  have hb : ∀ a : ℝ, |∫ v in (0 : ℝ)..r, extendIci f (a + v)| ≤ ‖f‖ * r := fun a ↦ by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := ‖f‖)
      (f := fun v ↦ extendIci f (a + v))
      (fun v _ ↦ by rw [Real.norm_eq_abs]; exact abs_extendIci_le f _)
    simpa [Real.norm_eq_abs, abs_of_pos hr] using h
  have hsub : |(∫ v in (0 : ℝ)..r, extendIci f (x + r + v)) -
      (∫ v in (0 : ℝ)..r, extendIci f (x + v))| ≤ 2 * (‖f‖ * r) := by
    linarith [abs_sub (∫ v in (0 : ℝ)..r, extendIci f (x + r + v))
      (∫ v in (0 : ℝ)..r, extendIci f (x + v)), hb (x + r), hb x]
  exact (mul_le_mul_of_nonneg_left hsub (sq_nonneg r⁻¹)).trans_eq (by field_simp)

private lemma abs_steklovAvgSecondDerivFun_le (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {r : ℝ} (hr : 0 < r)
    (x : ℝ) : |steklovAvgSecondDerivFun f r x| ≤ (4 / r ^ 2) * ‖f‖ := by
  unfold steklovAvgSecondDerivFun
  rw [abs_mul, abs_of_nonneg (sq_nonneg r⁻¹)]
  have htri : |extendIci f (x + 2 * r) - 2 * extendIci f (x + r) + extendIci f x| ≤ 4 * ‖f‖ := by
    have h1 := abs_extendIci_le f (x + 2 * r)
    have h2 := abs_extendIci_le f (x + r)
    have h3 := abs_extendIci_le f x
    have h4 : |extendIci f (x + 2 * r) - 2 * extendIci f (x + r) + extendIci f x| ≤
        |extendIci f (x + 2 * r)| + 2 * |extendIci f (x + r)| + |extendIci f x| := by
      calc
        |extendIci f (x + 2 * r) - 2 * extendIci f (x + r) + extendIci f x|
          ≤ |extendIci f (x + 2 * r) - 2 * extendIci f (x + r)| + |extendIci f x| := abs_add_le _ _
        _ ≤ (|extendIci f (x + 2 * r)| + |2 * extendIci f (x + r)|) + |extendIci f x| :=
          add_le_add (abs_sub _ _) le_rfl
        _ = |extendIci f (x + 2 * r)| + 2 * |extendIci f (x + r)| + |extendIci f x| := by
          rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    linarith
  exact (mul_le_mul_of_nonneg_left htri (sq_nonneg r⁻¹)).trans_eq (by field_simp)

private lemma hasDerivWithinAt_extend_of_hasDerivAt {g g' : Set.Ici (0 : ℝ) →ᵇ ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x : Set.Ici (0 : ℝ), g x = φ x)
    (hd : ∀ x : Set.Ici (0 : ℝ), HasDerivAt φ (g' x) (x : ℝ)) (x : Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ g ⟨max t 0, le_max_right t 0⟩)
      (g' x) (Set.Ici (0 : ℝ)) (x : ℝ) :=
  (hd x).hasDerivWithinAt.congr
    (fun t ht ↦ by rw [hφ]; exact congrArg φ (max_eq_left ht))
    (by rw [hφ]; exact congrArg φ (max_eq_left x.property))

private noncomputable def steklovAvgBcf (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {r : ℝ} (hr : 0 < r) :
    Set.Ici (0 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Set.Ici (0 : ℝ) ↦ steklovAvgFun f r x)
    ((Differentiable.continuous fun x ↦ (hasDerivAt_steklovAvgFun f r x).differentiableAt).comp
      continuous_subtypeVal)
    ‖f‖
    (fun x ↦ by rw [Real.norm_eq_abs]; exact abs_steklovAvgFun_le f hr x)

private lemma isTwiceBoundedDiffIci_steklovAvgBcf (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {r : ℝ} (hr : 0 < r) :
    (steklovAvgBcf f hr).IsTwiceBoundedDiffIci := by
  let g' : Set.Ici (0 : ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Set.Ici (0 : ℝ) ↦ steklovAvgDerivFun f r x)
      ((Differentiable.continuous fun x ↦
        (hasDerivAt_steklovAvgDerivFun f r x).differentiableAt).comp continuous_subtypeVal)
      ((2 / r) * ‖f‖)
      (fun x ↦ by rw [Real.norm_eq_abs]; exact abs_steklovAvgDerivFun_le f hr x)
  let g'' : Set.Ici (0 : ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Set.Ici (0 : ℝ) ↦ steklovAvgSecondDerivFun f r x)
      ((((continuous_extendIci f).comp (continuous_id.add continuous_const)).sub
        (continuous_const.mul ((continuous_extendIci f).comp (continuous_id.add continuous_const)))
        |>.add (continuous_extendIci f)
        |>.const_mul (r⁻¹ ^ 2)).comp continuous_subtypeVal)
      ((4 / r ^ 2) * ‖f‖)
      (fun x ↦ by rw [Real.norm_eq_abs]; exact abs_steklovAvgSecondDerivFun_le f hr x)
  exact ⟨g', g'',
    fun x ↦ hasDerivWithinAt_extend_of_hasDerivAt (fun _ ↦ rfl)
      (fun y ↦ hasDerivAt_steklovAvgFun f r y) x,
    fun x ↦ hasDerivWithinAt_extend_of_hasDerivAt (fun _ ↦ rfl)
      (fun y ↦ hasDerivAt_steklovAvgDerivFun f r y) x⟩

private lemma secondDerivIci_steklovAvgBcf (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {r : ℝ} (hr : 0 < r)
    (x : Set.Ici (0 : ℝ)) :
    (steklovAvgBcf f hr).secondDerivIci x = steklovAvgSecondDerivFun f r x := by
  have hd1 : ∀ y : Set.Ici (0 : ℝ),
      (steklovAvgBcf f hr).derivIci y = steklovAvgDerivFun f r y := fun y ↦
    derivIci_eq_of_hasDerivWithinAt
      ((hasDerivAt_steklovAvgFun f r y).hasDerivWithinAt.congr
        (fun t ht ↦ congrArg (steklovAvgFun f r) (max_eq_left ht))
        (congrArg (steklovAvgFun f r) (max_eq_left y.property)))
  refine secondDerivIci_eq_of_hasDerivWithinAt ?_
  have hfun : (fun t : ℝ ↦ (steklovAvgBcf f hr).derivIci ⟨max t 0, le_max_right t 0⟩) =
      (fun t : ℝ ↦ steklovAvgDerivFun f r (max t 0)) := by
    ext t; exact hd1 ⟨max t 0, le_max_right t 0⟩
  rw [hfun]
  exact (hasDerivAt_steklovAvgDerivFun f r x).hasDerivWithinAt.congr
    (fun t ht ↦ congrArg (steklovAvgDerivFun f r) (max_eq_left ht))
    (congrArg (steklovAvgDerivFun f r) (max_eq_left x.property))

private lemma abs_secondDerivIci_steklovAvgBcf_le (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {r : ℝ} (hr : 0 < r)
    (x : Set.Ici (0 : ℝ)) :
    |(steklovAvgBcf f hr).secondDerivIci x| ≤ r⁻¹ ^ 2 * Metric.secondModulusIci f r := by
  rw [secondDerivIci_steklovAvgBcf, steklovAvgSecondDerivFun, abs_mul,
    abs_of_nonneg (sq_nonneg r⁻¹)]
  have hdiff := Metric.abs_secondDiff_le_secondModulusIci (isBounded_range_coe f) x hr le_rfl
  have hx2 : max ((x : ℝ) + 2 * r) 0 = (x : ℝ) + 2 * r :=
    max_eq_left (add_nonneg x.property (mul_nonneg zero_le_two hr.le))
  have hx1 : max ((x : ℝ) + r) 0 = (x : ℝ) + r := max_eq_left (add_nonneg x.property hr.le)
  have hx0 : max (x : ℝ) 0 = (x : ℝ) := max_eq_left x.property
  simp only [extendIci, hx2, hx1, hx0]
  exact mul_le_mul_of_nonneg_left hdiff (sq_nonneg r⁻¹)

private lemma steklovAvgFun_rescale_half (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {h : ℝ} (hh : 0 < h)
    (x : ℝ) :
    steklovAvgFun f h x =
      (4 / h ^ 2) * ∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2),
        extendIci f (x + 2 * (u + v)) := by
  rw [steklovAvgFun_eq_double_integral]
  have hinner : ∀ u : ℝ,
      ∫ v in (0 : ℝ)..h, extendIci f (x + u + v) =
        2 * ∫ v in (0 : ℝ)..(h / 2), extendIci f (x + u + 2 * v) := fun u ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun v ↦ extendIci f (x + u + v)) (c := (2 : ℝ)) (by norm_num) (a := 0) (b := h / 2)
    rw [mul_zero, show (2 : ℝ) * (h / 2) = h by ring, smul_eq_mul] at hcomp
    linarith
  have hstep1 : ∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..h, extendIci f (x + u + v) =
      2 * ∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..(h / 2), extendIci f (x + u + 2 * v) := by
    simp_rw [hinner]; exact intervalIntegral.integral_const_mul 2 _
  have hcomp_outer := intervalIntegral.integral_comp_mul_left
    (f := fun u ↦ ∫ v in (0 : ℝ)..(h / 2), extendIci f (x + u + 2 * v))
    (c := (2 : ℝ)) (by norm_num) (a := 0) (b := h / 2)
  rw [mul_zero, show (2 : ℝ) * (h / 2) = h by ring, smul_eq_mul] at hcomp_outer
  have hstep2 : ∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..(h / 2), extendIci f (x + u + 2 * v) =
      2 * ∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2), extendIci f (x + 2 * (u + v)) := by
    have hcongr : ∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2),
          extendIci f (x + 2 * u + 2 * v) =
        ∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2), extendIci f (x + 2 * (u + v)) :=
      intervalIntegral.integral_congr fun u _ ↦
        intervalIntegral.integral_congr fun v _ ↦ congrArg (extendIci f) (by ring)
    rw [← hcongr]; linarith
  rw [hstep1, hstep2]
  have hh0 : h ≠ 0 := hh.ne'
  field_simp; ring

private lemma abs_sub_steklovMean_le (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {h : ℝ} (hh : 0 < h)
    (x : Set.Ici (0 : ℝ)) :
    |f x - (2 * steklovAvgFun f (h / 2) x - steklovAvgFun f h x)| ≤
      Metric.secondModulusIci f h := by
  have hh2 : 0 < h / 2 := half_pos hh
  have hh0 : h ≠ 0 := hh.ne'
  have hconst_int : f x =
      (4 / h ^ 2) * ∫ _u in (0 : ℝ)..(h / 2), ∫ _v in (0 : ℝ)..(h / 2), extendIci f (x : ℝ) := by
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, extendIci, max_eq_left x.property]
    field_simp; ring
  have hhalf_int : steklovAvgFun f (h / 2) x =
      (4 / h ^ 2) * ∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2),
        extendIci f ((x : ℝ) + (u + v)) := by
    rw [steklovAvgFun_eq_double_integral, show (h / 2)⁻¹ ^ 2 = 4 / h ^ 2 by field_simp; ring]
    congr 1
    exact intervalIntegral.integral_congr fun u _ ↦
      intervalIntegral.integral_congr fun v _ ↦ congrArg (extendIci f) (by ring)
  have hfull_int := steklovAvgFun_rescale_half f hh (x : ℝ)
  have hint_const : IntervalIntegrable
      (fun _u : ℝ ↦ ∫ _v in (0 : ℝ)..(h / 2), extendIci f (x : ℝ)) volume 0 (h / 2) :=
    continuous_const.intervalIntegrable 0 (h / 2)
  have hint_half : IntervalIntegrable
      (fun u : ℝ ↦ ∫ v in (0 : ℝ)..(h / 2), extendIci f ((x : ℝ) + (u + v))) volume 0 (h / 2) := by
    have hEq : (fun u : ℝ ↦ ∫ v in (0 : ℝ)..(h / 2), extendIci f ((x : ℝ) + (u + v))) =
        (fun u : ℝ ↦ antideriv1 f ((x : ℝ) + u + h / 2) - antideriv1 f ((x : ℝ) + u)) := by
      ext u; rw [antideriv1_add_sub]
      exact intervalIntegral.integral_congr fun v _ ↦ congrArg (extendIci f) (by ring)
    rw [hEq]
    exact (((continuous_antideriv1 f).comp
        ((continuous_const.add continuous_id).add continuous_const))
      |>.sub ((continuous_antideriv1 f).comp (continuous_const.add continuous_id)))
      |>.intervalIntegrable 0 (h / 2)
  have hint_full : IntervalIntegrable
      (fun u : ℝ ↦ ∫ v in (0 : ℝ)..(h / 2), extendIci f ((x : ℝ) + 2 * (u + v)))
      volume 0 (h / 2) := by
    have hEq : (fun u : ℝ ↦ ∫ v in (0 : ℝ)..(h / 2), extendIci f ((x : ℝ) + 2 * (u + v))) =
        (fun u : ℝ ↦ (2 : ℝ)⁻¹ * (antideriv1 f ((x : ℝ) + 2 * u + h) -
          antideriv1 f ((x : ℝ) + 2 * u))) := by
      ext u
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun v ↦ extendIci f ((x : ℝ) + 2 * u + v))
        (c := (2 : ℝ)) (by norm_num) (a := 0) (b := h / 2)
      rw [mul_zero, show (2 : ℝ) * (h / 2) = h by ring, smul_eq_mul, ← antideriv1_add_sub] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun v _ ↦ congrArg (extendIci f) (by ring)
    rw [hEq]
    exact ((((continuous_antideriv1 f).comp
        ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const))
      |>.sub ((continuous_antideriv1 f).comp
        (continuous_const.add (continuous_const.mul continuous_id))))
      |>.const_mul (2 : ℝ)⁻¹).intervalIntegrable 0 (h / 2)
  have hcomb : f x - (2 * steklovAvgFun f (h / 2) x - steklovAvgFun f h x) =
      (4 / h ^ 2) * ∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2),
        (extendIci f ((x : ℝ) + 2 * (u + v)) - 2 * extendIci f ((x : ℝ) + (u + v)) +
          extendIci f (x : ℝ)) := by
    have halg : f x - (2 * steklovAvgFun f (h / 2) x - steklovAvgFun f h x) =
        (4 / h ^ 2) *
          ((∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2),
              extendIci f ((x : ℝ) + 2 * (u + v))) -
            2 * (∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2),
              extendIci f ((x : ℝ) + (u + v))) +
            (∫ _u in (0 : ℝ)..(h / 2), ∫ _v in (0 : ℝ)..(h / 2), extendIci f (x : ℝ))) := by
      conv_lhs => rw [hconst_int, hhalf_int, hfull_int]
      ring
    rw [halg]; congr 1
    rw [← intervalIntegral.integral_const_mul 2,
      ← intervalIntegral.integral_sub hint_full (hint_half.const_mul 2),
      ← intervalIntegral.integral_add (hint_full.sub (hint_half.const_mul 2)) hint_const]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hi_full : IntervalIntegrable
        (fun v ↦ extendIci f ((x : ℝ) + 2 * (u + v))) volume 0 (h / 2) :=
      ((continuous_extendIci f).comp
        (continuous_const.add (continuous_const.mul (continuous_const.add continuous_id))))
        |>.intervalIntegrable 0 (h / 2)
    have hi_half : IntervalIntegrable
        (fun v ↦ extendIci f ((x : ℝ) + (u + v))) volume 0 (h / 2) :=
      ((continuous_extendIci f).comp
        (continuous_const.add (continuous_const.add continuous_id)))
        |>.intervalIntegrable 0 (h / 2)
    have hi_const : IntervalIntegrable (fun _v : ℝ ↦ extendIci f (x : ℝ)) volume 0 (h / 2) :=
      continuous_const.intervalIntegrable 0 (h / 2)
    rw [← intervalIntegral.integral_const_mul 2,
      ← intervalIntegral.integral_sub hi_full (hi_half.const_mul 2),
      ← intervalIntegral.integral_add (hi_full.sub (hi_half.const_mul 2)) hi_const]
  rw [hcomb, abs_mul, abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg h))]
  have hinner_pt : ∀ u ∈ Set.uIoc (0 : ℝ) (h / 2), ∀ v ∈ Set.uIoc (0 : ℝ) (h / 2),
      ‖extendIci f ((x : ℝ) + 2 * (u + v)) - 2 * extendIci f ((x : ℝ) + (u + v)) +
        extendIci f (x : ℝ)‖ ≤ Metric.secondModulusIci f h := by
    intro u hu v hv
    rw [Set.uIoc_of_le hh2.le] at hu hv
    have hs_pos : 0 < u + v := add_pos hu.1 hv.1
    have hs_le : u + v ≤ h := by linarith [hu.2, hv.2]
    have hx2 : max ((x : ℝ) + 2 * (u + v)) 0 = (x : ℝ) + 2 * (u + v) :=
      max_eq_left (add_nonneg x.property (mul_nonneg zero_le_two hs_pos.le))
    have hx1 : max ((x : ℝ) + (u + v)) 0 = (x : ℝ) + (u + v) :=
      max_eq_left (add_nonneg x.property hs_pos.le)
    have hx0 : max (x : ℝ) 0 = (x : ℝ) := max_eq_left x.property
    rw [Real.norm_eq_abs]
    simpa only [extendIci, hx2, hx1, hx0] using
      Metric.abs_secondDiff_le_secondModulusIci (isBounded_range_coe f) x hs_pos hs_le
  have hinner : ∀ u ∈ Set.uIoc (0 : ℝ) (h / 2),
      ‖∫ v in (0 : ℝ)..(h / 2),
        (extendIci f ((x : ℝ) + 2 * (u + v)) - 2 * extendIci f ((x : ℝ) + (u + v)) +
          extendIci f (x : ℝ))‖ ≤ Metric.secondModulusIci f h * (h / 2) := fun u hu ↦ by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (hinner_pt u hu)
    simpa [abs_of_pos hh2] using hbd
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const hinner
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh2] at houter
  have hmul : (4 / h ^ 2) * |∫ u in (0 : ℝ)..(h / 2), ∫ v in (0 : ℝ)..(h / 2),
      (extendIci f ((x : ℝ) + 2 * (u + v)) - 2 * extendIci f ((x : ℝ) + (u + v)) +
        extendIci f (x : ℝ))| ≤ (4 / h ^ 2) * (Metric.secondModulusIci f h * (h / 2) * (h / 2)) :=
    mul_le_mul_of_nonneg_left houter (div_nonneg (by norm_num) (sq_nonneg h))
  exact hmul.trans_eq (by field_simp; ring)

/-- DeVore–Lorentz direct inequality on `[0, ∞)`: `K₂(f, δ) ≤ 10 ω₂(f, √δ)` for `0 < δ`,
proved via the forward second-order Steklov mean `g_h = 2 A_{h/2} - A_h` at `h = √δ`. -/
theorem peetreK2Ici_le_ten_mul_secondModulusIci (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    peetreK2Ici f δ ≤ 10 * Metric.secondModulusIci f (Real.sqrt δ) := by
  let h : ℝ := Real.sqrt δ
  have hh : 0 < h := Real.sqrt_pos.mpr hδ
  have hh2 : 0 < h / 2 := half_pos hh
  have hh0 : h ≠ 0 := hh.ne'
  have hsq : h ^ 2 = δ := Real.sq_sqrt hδ.le
  let g : Set.Ici (0 : ℝ) →ᵇ ℝ := (2 : ℝ) • steklovAvgBcf f hh2 - steklovAvgBcf f hh
  have hg_half : (steklovAvgBcf f hh2).IsTwiceBoundedDiffIci :=
    isTwiceBoundedDiffIci_steklovAvgBcf f hh2
  have hg_full : (steklovAvgBcf f hh).IsTwiceBoundedDiffIci :=
    isTwiceBoundedDiffIci_steklovAvgBcf f hh
  have hg : g.IsTwiceBoundedDiffIci := (hg_half.smul 2).sub hg_full
  have hnorm : ‖f - g‖ ≤ Metric.secondModulusIci f h := by
    rw [BoundedContinuousFunction.norm_le (Metric.secondModulusIci_nonneg f h)]
    intro x; rw [Real.norm_eq_abs]
    simpa [g, steklovAvgBcf] using abs_sub_steklovMean_le f hh x
  have hmono : Metric.secondModulusIci f (h / 2) ≤ Metric.secondModulusIci f h :=
    Metric.secondModulusIci_mono (isBounded_range_coe f) (by linarith)
  have hderiv2 : g.secondDerivSupNormIci ≤ (9 / δ) * Metric.secondModulusIci f h := by
    rw [hg.secondDerivSupNormIci_le_iff
      (mul_nonneg (div_nonneg (by norm_num) hδ.le) (Metric.secondModulusIci_nonneg f h))]
    intro x
    have hpt : g.secondDerivIci x =
        2 * (steklovAvgBcf f hh2).secondDerivIci x - (steklovAvgBcf f hh).secondDerivIci x := by
      dsimp [g]
      rw [(hg_half.smul 2).secondDerivIci_sub hg_full x, hg_half.secondDerivIci_smul 2 x]
    rw [hpt]
    have hb1 := abs_secondDerivIci_steklovAvgBcf_le f hh2 x
    have hb2 := abs_secondDerivIci_steklovAvgBcf_le f hh x
    have hb1' : |(steklovAvgBcf f hh2).secondDerivIci x| ≤
        (4 / δ) * Metric.secondModulusIci f h := by
      rw [show (h / 2)⁻¹ ^ 2 = 4 / δ by rw [← hsq]; field_simp; ring] at hb1
      exact hb1.trans (mul_le_mul_of_nonneg_left hmono (div_nonneg (by norm_num) hδ.le))
    have hb2' : |(steklovAvgBcf f hh).secondDerivIci x| ≤
        (1 / δ) * Metric.secondModulusIci f h := by
      rwa [show h⁻¹ ^ 2 = 1 / δ by rw [← hsq]; field_simp] at hb2
    calc
      |2 * (steklovAvgBcf f hh2).secondDerivIci x - (steklovAvgBcf f hh).secondDerivIci x|
        ≤ |2 * (steklovAvgBcf f hh2).secondDerivIci x| +
          |(steklovAvgBcf f hh).secondDerivIci x| := abs_sub _ _
      _ = 2 * |(steklovAvgBcf f hh2).secondDerivIci x| +
          |(steklovAvgBcf f hh).secondDerivIci x| := by
        rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * ((4 / δ) * Metric.secondModulusIci f h) +
          (1 / δ) * Metric.secondModulusIci f h := by linarith
      _ = (9 / δ) * Metric.secondModulusIci f h := by ring
  have hK := peetreK2Ici_le f hg hδ.le
  have hmul : δ * g.secondDerivSupNormIci ≤ 9 * Metric.secondModulusIci f h :=
    (mul_le_mul_of_nonneg_left hderiv2 hδ.le).trans_eq (by field_simp)
  linarith

/-- DeVore–Lorentz converse inequality on `[0, ∞)`: `ω₂(f, √δ) ≤ 4 K₂(f, δ)` for `0 < δ`. -/
theorem secondModulusIci_le_four_mul_peetreK2Ici (f : Set.Ici (0 : ℝ) →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Metric.secondModulusIci f (Real.sqrt δ) ≤ 4 * peetreK2Ici f δ := by
  have hle : Metric.secondModulusIci f (Real.sqrt δ) / 4 ≤ peetreK2Ici f δ := by
    refine le_csInf ⟨_, ⟨⟨0, isTwiceBoundedDiffIci_zero⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    dsimp only
    have hfun : (f : Set.Ici (0 : ℝ) → ℝ) =
        ((f - g : Set.Ici (0 : ℝ) →ᵇ ℝ) : Set.Ici (0 : ℝ) → ℝ) + (g : Set.Ici (0 : ℝ) → ℝ) := by
      ext x; simp
    have hadd : Metric.secondModulusIci f (Real.sqrt δ) ≤
        Metric.secondModulusIci ((f - g : Set.Ici (0 : ℝ) →ᵇ ℝ) : Set.Ici (0 : ℝ) → ℝ)
            (Real.sqrt δ) +
          Metric.secondModulusIci g (Real.sqrt δ) := by
      conv_lhs => rw [hfun]
      exact Metric.secondModulusIci_add_le
        (isBounded_range_coe (f - g)) (isBounded_range_coe g) (Real.sqrt δ)
    have h1 := Metric.secondModulusIci_le_four_mul_norm (f - g) (Real.sqrt δ)
    have h2 := secondModulusIci_le_sq_mul_secondDerivSupNormIci hg (Real.sqrt_nonneg δ)
    rw [Real.sq_sqrt hδ.le] at h2
    have hnn : 0 ≤ δ * g.secondDerivSupNormIci :=
      mul_nonneg hδ.le (secondDerivSupNormIci_nonneg g)
    linarith
  linarith

/-! ### Benchmark positive and vanishing witnesses -/

/-- Benchmark smooth bounded function `x ↦ (1 + x ^ 2)⁻¹` on `[0, ∞)`. -/
noncomputable def invOneAddSqIci : Set.Ici (0 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Set.Ici (0 : ℝ) ↦ (1 + (x : ℝ) ^ 2)⁻¹)
    ((continuous_const.add (continuous_subtypeVal.pow 2)).inv₀ fun x ↦ by
      change (1 : ℝ) + (x : ℝ) ^ 2 ≠ 0
      nlinarith [sq_nonneg (x : ℝ)])
    1
    (fun x ↦ by
      have hpos : 0 < 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (x : ℝ)]))

/-- Pointwise evaluation of `invOneAddSqIci`. -/
@[simp, grind =]
theorem invOneAddSqIci_apply (x : Set.Ici (0 : ℝ)) :
    invOneAddSqIci x = (1 + (x : ℝ) ^ 2)⁻¹ := rfl

/-- The benchmark function `x ↦ (1 + x ^ 2)⁻¹` belongs to `W²[0, ∞)`. -/
theorem isTwiceBoundedDiffIci_invOneAddSqIci : invOneAddSqIci.IsTwiceBoundedDiffIci := by
  let g' : Set.Ici (0 : ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Set.Ici (0 : ℝ) ↦ -(2 * (x : ℝ)) / (1 + (x : ℝ) ^ 2) ^ 2)
      ((continuous_const.mul continuous_subtypeVal).neg.div
        ((continuous_const.add (continuous_subtypeVal.pow 2)).pow 2)
        fun x ↦ by
          change ((1 : ℝ) + (x : ℝ) ^ 2) ^ 2 ≠ 0
          have hpos : 0 < (1 : ℝ) + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
          positivity)
      1
      (fun x ↦ by
        have hx0 : 0 ≤ (x : ℝ) := x.property
        have hden : 0 < (1 + (x : ℝ) ^ 2) ^ 2 := by
          have hpos : 0 < (1 : ℝ) + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
          positivity
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two hx0),
          abs_of_pos hden, div_le_one hden]
        nlinarith [sq_nonneg ((x : ℝ) - 1), sq_nonneg (x : ℝ)])
  let g'' : Set.Ici (0 : ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Set.Ici (0 : ℝ) ↦ (6 * (x : ℝ) ^ 2 - 2) / (1 + (x : ℝ) ^ 2) ^ 3)
      (((continuous_const.mul (continuous_subtypeVal.pow 2)).sub continuous_const).div
        ((continuous_const.add (continuous_subtypeVal.pow 2)).pow 3)
        fun x ↦ by
          change ((1 : ℝ) + (x : ℝ) ^ 2) ^ 3 ≠ 0
          have hpos : 0 < (1 : ℝ) + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
          positivity)
      6
      (fun x ↦ by
        have hbase : 1 ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
        have hden : 0 < (1 + (x : ℝ) ^ 2) ^ 3 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
        have habs : |6 * (x : ℝ) ^ 2 - 2| ≤ 6 * (1 + (x : ℝ) ^ 2) := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x : ℝ)]
        have hsq : 1 ≤ (1 + (x : ℝ) ^ 2) ^ 2 := by nlinarith
        have hcube : 1 + (x : ℝ) ^ 2 ≤ (1 + (x : ℝ) ^ 2) ^ 3 := by
          have : (1 + (x : ℝ) ^ 2) * 1 ≤ (1 + (x : ℝ) ^ 2) * (1 + (x : ℝ) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by linarith)
          linarith
        linarith)
  have hden_deriv : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := fun y ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      have h := hasDerivAt_pow 2 y
      simpa using h
    simpa using hsq.const_add (1 : ℝ)
  refine ⟨g', g'', ?_, ?_⟩
  · intro x
    refine hasDerivWithinAt_extend_of_hasDerivAt (φ := fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
      (fun _ ↦ rfl) (fun y ↦ ?_) x
    have hne : (1 + (y : ℝ) ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg (y : ℝ)]
    exact (hden_deriv (y : ℝ)).inv hne
  · intro x
    refine hasDerivWithinAt_extend_of_hasDerivAt
      (φ := fun t : ℝ ↦ -(2 * t) / (1 + t ^ 2) ^ 2) (fun _ ↦ rfl) (fun y ↦ ?_) x
    have hnum : HasDerivAt (fun t : ℝ ↦ -(2 * t)) (-2) (y : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 (y : ℝ) := by
        simpa using (hasDerivAt_id (y : ℝ)).const_mul (2 : ℝ)
      exact h1.neg
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2)
        (2 * (1 + (y : ℝ) ^ 2) * (2 * (y : ℝ))) (y : ℝ) := by
      convert (hden_deriv (y : ℝ)).pow 2 using 1; ring
    have hne : ((1 + (y : ℝ) ^ 2) ^ 2 : ℝ) ≠ 0 := by
      have hpos : 0 < (1 : ℝ) + (y : ℝ) ^ 2 := by nlinarith [sq_nonneg (y : ℝ)]
      positivity
    convert hnum.div hden hne using 1
    change (6 * (y : ℝ) ^ 2 - 2) / (1 + (y : ℝ) ^ 2) ^ 3 = _
    have hpos : (1 + (y : ℝ) ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg (y : ℝ)]
    field_simp; ring

/-- The benchmark function `x ↦ (1 + x ^ 2)⁻¹` has strictly positive second-order modulus of
smoothness at every scale `δ > 0`. -/
theorem secondModulusIci_invOneAddSqIci_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < Metric.secondModulusIci invOneAddSqIci δ := by
  let h : ℝ := min δ (1 / 2)
  have hh_pos : 0 < h := lt_min hδ (by norm_num)
  have hh_le_δ : h ≤ δ := min_le_left δ (1 / 2)
  have hh_le_half : h ≤ 1 / 2 := min_le_right δ (1 / 2)
  have hle := Metric.abs_secondDiff_le_secondModulusIci (isBounded_range_coe invOneAddSqIci)
    (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) hh_pos hh_le_δ
  have hval : invOneAddSqIci ⟨0 + 2 * h, add_nonneg le_rfl (mul_nonneg zero_le_two hh_pos.le)⟩ -
      2 * invOneAddSqIci ⟨0 + h, add_nonneg le_rfl hh_pos.le⟩ + invOneAddSqIci ⟨0, le_rfl⟩ =
      2 * h ^ 2 * (2 * h ^ 2 - 1) / ((1 + 4 * h ^ 2) * (1 + h ^ 2)) := by
    simp only [invOneAddSqIci_apply, zero_add]
    have h1 : (1 + (2 * h) ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg h]
    have h2 : (1 + h ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg h]
    have h3 : (1 + 4 * h ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg h]
    field_simp; ring
  have hneg : 2 * h ^ 2 * (2 * h ^ 2 - 1) / ((1 + 4 * h ^ 2) * (1 + h ^ 2)) < 0 := by
    refine div_neg_of_neg_of_pos ?_ (by nlinarith [sq_nonneg h])
    have hsq : h ^ 2 ≤ 1 / 4 := by nlinarith
    have hsq_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
    nlinarith
  have hpos :
      0 < |invOneAddSqIci ⟨0 + 2 * h, add_nonneg le_rfl (mul_nonneg zero_le_two hh_pos.le)⟩ -
        2 * invOneAddSqIci ⟨0 + h, add_nonneg le_rfl hh_pos.le⟩ + invOneAddSqIci ⟨0, le_rfl⟩| := by
    rw [hval, abs_of_neg hneg]; linarith
  exact hpos.trans_le hle

/-- The benchmark function `x ↦ (1 + x ^ 2)⁻¹` has strictly positive Peetre $K_2$-functional at
every scale `δ > 0`. -/
theorem peetreK2Ici_invOneAddSqIci_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < peetreK2Ici invOneAddSqIci δ := by
  have h1 := secondModulusIci_invOneAddSqIci_pos (Real.sqrt_pos.mpr hδ)
  have h2 := secondModulusIci_le_four_mul_peetreK2Ici invOneAddSqIci hδ
  linarith

/-- The constant-one function on `[0, ∞)` has vanishing second-order modulus of smoothness. -/
theorem secondModulusIci_one (δ : ℝ) :
    Metric.secondModulusIci (1 : Set.Ici (0 : ℝ) →ᵇ ℝ) δ = 0 := by
  have hfun : ((1 : Set.Ici (0 : ℝ) →ᵇ ℝ) : Set.Ici (0 : ℝ) → ℝ) = fun _ ↦ (1 : ℝ) := by
    ext x; rfl
  rw [hfun]; exact Metric.secondModulusIci_const 1 δ

/-- The constant-one function on `[0, ∞)` has vanishing Peetre $K_2$-functional for `0 ≤ δ`. -/
theorem peetreK2Ici_one {δ : ℝ} (hδ : 0 ≤ δ) :
    peetreK2Ici (1 : Set.Ici (0 : ℝ) →ᵇ ℝ) δ = 0 := by
  have h1 : (1 : Set.Ici (0 : ℝ) →ᵇ ℝ) = BoundedContinuousFunction.const (Set.Ici (0 : ℝ)) 1 := by
    ext x; rfl
  rw [h1]; exact peetreK2Ici_const 1 hδ

end BoundedContinuousFunction
