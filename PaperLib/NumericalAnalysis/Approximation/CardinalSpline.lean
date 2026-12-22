module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Shift-Invariant Cardinal Expansions, Difference Models, and Cardinal Cubic Splines

Develops constant-coefficient linear difference models on discrete lattices and Euclidean domains,
compactly supported integer-shift cardinal expansions, and centered cardinal cubic and bicubic
B-splines:

1. **Constant-coefficient linear difference models (`SatisfiesSeqModel`, `SatisfiesFunModel`,
   `SatisfiesFunModel1D`, `SatisfiesFunModel2D`)**: discrete and continuous stencil equations over
   `ℝ`, linear solution submodules (`seqModelSubmodule`, `funModelSubmodule`,
   `funModel1DSubmodule`, `funModel2DSubmodule`), and arbitrary translation invariance.
2. **Shift expansions and model reflection (`shiftSeries`, `shiftSeries1D`, `shiftSeries2D`)**:
   local finiteness and unconditional summability under `HasCompactSupport φ`, linearity in
   coefficients, commutation of difference stencils with shift expansions
   (`sum_shiftSeries_eq_shiftSeries`, `sum_shiftSeries1D_eq_shiftSeries1D`,
   `sum_shiftSeries2D_eq_shiftSeries2D`), forward model preservation, converse reflection under
   `HasLinearlyIndependentShifts`, tensor-product shift independence, and sharpness via
   `doubleBox`.
3. **Centered cardinal cubic and bicubic B-splines (`cardinalCubic`, `cardinalBicubic`)**:
   definition via `BSpline.basis`, piecewise cubic formulas, radial symmetry and evenness, nodal
   values, nonnegativity, compact support, partition of unity, Schoenberg's truncated-cube
   formula (`cardinalCubic_eq_truncated_pow`), global `C^2` regularity and sharp non-`C^3` at `-2`,
   active-index truncation on `[0, N]` and `[0, N]²`, linear independence of integer shifts in 1D
   and 2D, model equivalence, and nontrivial discrete-harmonic witnesses.

## Main declarations

* `CardinalSpline.SatisfiesSeqModel`, `CardinalSpline.SatisfiesFunModel`,
  `CardinalSpline.SatisfiesFunModel1D`, `CardinalSpline.SatisfiesFunModel2D`,
  `CardinalSpline.seqModelSubmodule`, `CardinalSpline.funModelSubmodule`,
  `CardinalSpline.funModel1DSubmodule`, `CardinalSpline.funModel2DSubmodule`
* `CardinalSpline.shiftSeries`, `CardinalSpline.shiftSeries1D`, `CardinalSpline.shiftSeries2D`,
  `CardinalSpline.finite_support_shift`, `CardinalSpline.finite_support_shift1D`,
  `CardinalSpline.finite_support_shift2D`, `CardinalSpline.summable_shift`,
  `CardinalSpline.summable_shift1D`, `CardinalSpline.summable_shift2D`
* `CardinalSpline.HasLinearlyIndependentShifts`, `CardinalSpline.HasLinearlyIndependentShifts1D`,
  `CardinalSpline.HasLinearlyIndependentShifts2D`, `CardinalSpline.sum_shiftSeries_eq_shiftSeries`,
  `CardinalSpline.sum_shiftSeries1D_eq_shiftSeries1D`,
  `CardinalSpline.sum_shiftSeries2D_eq_shiftSeries2D`,
  `CardinalSpline.satisfiesFunModel_shiftSeries`,
  `CardinalSpline.satisfiesSeqModel_of_satisfiesFunModel`,
  `CardinalSpline.hasLinearlyIndependentShifts2D_mul`,
  `CardinalSpline.doubleBox`, `CardinalSpline.not_hasLinearlyIndependentShifts1D_doubleBox`,
  `CardinalSpline.exists_doubleBox_model_not_seqModel`
* `CardinalSpline.cardinalCubic`, `CardinalSpline.hasCompactSupport_cardinalCubic`,
  `CardinalSpline.cardinalCubic_neg`, `CardinalSpline.cardinalCubic_nonneg`,
  `CardinalSpline.cardinalCubic_pos`, `CardinalSpline.tsum_cardinalCubic`,
  `CardinalSpline.cardinalCubic_eq_truncated_pow`, `CardinalSpline.contDiff_cardinalCubic`,
  `CardinalSpline.not_contDiffAt_cardinalCubic_three_neg_two`,
  `CardinalSpline.shiftSeries1D_cardinalCubic_eq_sum`,
  `CardinalSpline.hasLinearlyIndependentShifts1D_cardinalCubic`
* `CardinalSpline.cardinalBicubic`, `CardinalSpline.hasCompactSupport_cardinalBicubic`,
  `CardinalSpline.contDiff_cardinalBicubic`, `CardinalSpline.tsum_cardinalBicubic`,
  `CardinalSpline.shiftSeries2D_cardinalBicubic_eq_sum`,
  `CardinalSpline.hasLinearlyIndependentShifts2D_cardinalBicubic`,
  `CardinalSpline.exists_cardinalCubic_discrete_harmonic_witness`,
  `CardinalSpline.exists_cardinalBicubic_discrete_harmonic_witness`

## References

* David Levin, *Behaviour Preserving Extensions of Univariate and Bivariate Functions*,
  arXiv:2410.09423 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CardinalSpline

/-! ### 1. Constant-Coefficient Linear Difference Models -/

section DifferenceModels

/-- Discrete constant-coefficient linear difference model `∑ k ∈ K, p k * c (g + k) = 0`. -/
def SatisfiesSeqModel {G : Type*} [Add G] (K : Finset G) (p : G → ℝ) (c : G → ℝ) : Prop :=
  ∀ g : G, ∑ k ∈ K, p k * c (g + k) = 0

/-- Definitional formula for `CardinalSpline.SatisfiesSeqModel`. -/
theorem satisfiesSeqModel_def {G : Type*} [Add G] (K : Finset G) (p c : G → ℝ) :
    SatisfiesSeqModel K p c = ∀ g : G, ∑ k ∈ K, p k * c (g + k) = 0 := rfl

/-- Pointwise equivalence for `CardinalSpline.SatisfiesSeqModel`. -/
theorem satisfiesSeqModel_iff {G : Type*} [Add G] (K : Finset G) (p c : G → ℝ) :
    SatisfiesSeqModel K p c ↔ ∀ g : G, ∑ k ∈ K, p k * c (g + k) = 0 := Iff.rfl

section SeqLinearity

variable {G : Type*} [Add G] {K : Finset G} {p : G → ℝ}

/-- Zero sequence satisfies every discrete linear difference model. -/
theorem satisfiesSeqModel_zero (K : Finset G) (p : G → ℝ) :
    SatisfiesSeqModel K p (0 : G → ℝ) := fun _ ↦ by simp

/-- Closure of `SatisfiesSeqModel` under addition. -/
theorem SatisfiesSeqModel.add {c₁ c₂ : G → ℝ} (hc₁ : SatisfiesSeqModel K p c₁)
    (hc₂ : SatisfiesSeqModel K p c₂) : SatisfiesSeqModel K p (c₁ + c₂) := fun g ↦ by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hc₁ g, hc₂ g, add_zero]

/-- Closure of `SatisfiesSeqModel` under negation. -/
theorem SatisfiesSeqModel.neg {c : G → ℝ} (hc : SatisfiesSeqModel K p c) :
    SatisfiesSeqModel K p (-c) := fun g ↦ by
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hc g, neg_zero]

/-- Closure of `SatisfiesSeqModel` under subtraction. -/
theorem SatisfiesSeqModel.sub {c₁ c₂ : G → ℝ} (hc₁ : SatisfiesSeqModel K p c₁)
    (hc₂ : SatisfiesSeqModel K p c₂) : SatisfiesSeqModel K p (c₁ - c₂) := by
  simpa only [sub_eq_add_neg] using hc₁.add hc₂.neg

/-- Closure of `SatisfiesSeqModel` under scalar multiplication. -/
theorem SatisfiesSeqModel.smul {c : G → ℝ} (r : ℝ) (hc : SatisfiesSeqModel K p c) :
    SatisfiesSeqModel K p (r • c) := fun g ↦ by
  have hs : ∑ k ∈ K, p k * (r * c (g + k)) = r * ∑ k ∈ K, p k * c (g + k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul, hs, hc g, mul_zero]

/-- Linear subspace of discrete sequences `G → ℝ` solving `(K, p)`. -/
def seqModelSubmodule (K : Finset G) (p : G → ℝ) : Submodule ℝ (G → ℝ) where
  carrier := {c | SatisfiesSeqModel K p c}
  zero_mem' := satisfiesSeqModel_zero K p
  add_mem' := SatisfiesSeqModel.add
  smul_mem' r _ hc := hc.smul r

/-- Membership in `CardinalSpline.seqModelSubmodule` is equivalent to `SatisfiesSeqModel`. -/
@[simp, grind =]
theorem mem_seqModelSubmodule (K : Finset G) (p c : G → ℝ) :
    c ∈ seqModelSubmodule K p ↔ SatisfiesSeqModel K p c := Iff.rfl

end SeqLinearity

/-- Shift invariance of `SatisfiesSeqModel` under `g ↦ c (g + t)`. -/
theorem SatisfiesSeqModel.shift {G : Type*} [AddCommSemigroup G] {K : Finset G} {p c : G → ℝ}
    (hc : SatisfiesSeqModel K p c) (t : G) :
    SatisfiesSeqModel K p (fun g ↦ c (g + t)) := fun g ↦ by
  simpa only [add_right_comm] using hc (g + t)

/-- Translation invariance of `SatisfiesSeqModel` under `g ↦ c (g - t)`. -/
theorem SatisfiesSeqModel.translate {G : Type*} [AddCommGroup G] {K : Finset G} {p c : G → ℝ}
    (hc : SatisfiesSeqModel K p c) (t : G) :
    SatisfiesSeqModel K p (fun g ↦ c (g - t)) := fun g ↦ by
  simpa only [sub_add_eq_add_sub] using hc (g - t)

/-- Continuous constant-coefficient linear difference model on `ι → ℝ`. -/
def SatisfiesFunModel {ι : Type*} (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ)
    (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, ∑ k ∈ K, p k * f (fun a ↦ x a + (k a : ℝ)) = 0

/-- Definitional formula for `CardinalSpline.SatisfiesFunModel`. -/
theorem satisfiesFunModel_def {ι : Type*} (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ)
    (f : (ι → ℝ) → ℝ) :
    SatisfiesFunModel K p f =
      ∀ x : ι → ℝ, ∑ k ∈ K, p k * f (fun a ↦ x a + (k a : ℝ)) = 0 := rfl

/-- Pointwise equivalence for `CardinalSpline.SatisfiesFunModel`. -/
theorem satisfiesFunModel_iff {ι : Type*} (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ)
    (f : (ι → ℝ) → ℝ) :
    SatisfiesFunModel K p f ↔
      ∀ x : ι → ℝ, ∑ k ∈ K, p k * f (fun a ↦ x a + (k a : ℝ)) = 0 := Iff.rfl

section FunLinearity

variable {ι : Type*} {K : Finset (ι → ℤ)} {p : (ι → ℤ) → ℝ}

/-- Zero function satisfies every continuous difference model on `ι → ℝ`. -/
theorem satisfiesFunModel_zero (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ) :
    SatisfiesFunModel K p (0 : (ι → ℝ) → ℝ) := fun _ ↦ by simp

/-- Closure of `SatisfiesFunModel` under addition. -/
theorem SatisfiesFunModel.add {f₁ f₂ : (ι → ℝ) → ℝ} (hf₁ : SatisfiesFunModel K p f₁)
    (hf₂ : SatisfiesFunModel K p f₂) : SatisfiesFunModel K p (f₁ + f₂) := fun x ↦ by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf₁ x, hf₂ x, add_zero]

/-- Closure of `SatisfiesFunModel` under negation. -/
theorem SatisfiesFunModel.neg {f : (ι → ℝ) → ℝ} (hf : SatisfiesFunModel K p f) :
    SatisfiesFunModel K p (-f) := fun x ↦ by
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hf x, neg_zero]

/-- Closure of `SatisfiesFunModel` under subtraction. -/
theorem SatisfiesFunModel.sub {f₁ f₂ : (ι → ℝ) → ℝ} (hf₁ : SatisfiesFunModel K p f₁)
    (hf₂ : SatisfiesFunModel K p f₂) : SatisfiesFunModel K p (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Closure of `SatisfiesFunModel` under scalar multiplication. -/
theorem SatisfiesFunModel.smul {f : (ι → ℝ) → ℝ} (r : ℝ) (hf : SatisfiesFunModel K p f) :
    SatisfiesFunModel K p (r • f) := fun x ↦ by
  have hs : ∑ k ∈ K, p k * (r * f (fun a ↦ x a + (k a : ℝ))) =
      r * ∑ k ∈ K, p k * f (fun a ↦ x a + (k a : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul, hs, hf x, mul_zero]

/-- Linear subspace of functions `(ι → ℝ) → ℝ` solving `(K, p)`. -/
def funModelSubmodule (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ) : Submodule ℝ ((ι → ℝ) → ℝ) where
  carrier := {f | SatisfiesFunModel K p f}
  zero_mem' := satisfiesFunModel_zero K p
  add_mem' := SatisfiesFunModel.add
  smul_mem' r _ hf := hf.smul r

/-- Membership in `CardinalSpline.funModelSubmodule` is equivalent to `SatisfiesFunModel`. -/
@[simp, grind =]
theorem mem_funModelSubmodule (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ) (f : (ι → ℝ) → ℝ) :
    f ∈ funModelSubmodule K p ↔ SatisfiesFunModel K p f := Iff.rfl

end FunLinearity

/-- Arbitrary real translation invariance of `SatisfiesFunModel` under `x ↦ f (x - t)`. -/
theorem SatisfiesFunModel.translate {ι : Type*} {K : Finset (ι → ℤ)} {p : (ι → ℤ) → ℝ}
    {f : (ι → ℝ) → ℝ} (hf : SatisfiesFunModel K p f) (t : ι → ℝ) :
    SatisfiesFunModel K p (fun x ↦ f (x - t)) := fun x ↦ by
  have heq : (fun k : ι → ℤ ↦ p k * f ((fun a ↦ x a + (k a : ℝ)) - t)) =
      fun k ↦ p k * f (fun a ↦ (x - t) a + (k a : ℝ)) :=
    funext fun k ↦ congrArg (p k * f ·) (funext fun a ↦ by simp [sub_add_eq_add_sub])
  rw [heq]; exact hf (x - t)

/-- Arbitrary real translation invariance of `SatisfiesFunModel` under `x ↦ f (x + t)`. -/
theorem SatisfiesFunModel.translate_add {ι : Type*} {K : Finset (ι → ℤ)} {p : (ι → ℤ) → ℝ}
    {f : (ι → ℝ) → ℝ} (hf : SatisfiesFunModel K p f) (t : ι → ℝ) :
    SatisfiesFunModel K p (fun x ↦ f (x + t)) := fun x ↦ by
  have heq : (fun k : ι → ℤ ↦ p k * f ((fun a ↦ x a + (k a : ℝ)) + t)) =
      fun k ↦ p k * f (fun a ↦ (x + t) a + (k a : ℝ)) :=
    funext fun k ↦ congrArg (p k * f ·) (funext fun a ↦ by simp [add_right_comm])
  rw [heq]; exact hf (x + t)

/-- Univariate continuous constant-coefficient linear difference model on `ℝ`. -/
def SatisfiesFunModel1D (K : Finset ℤ) (p : ℤ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∑ k ∈ K, p k * f (x + (k : ℝ)) = 0

/-- Definitional formula for `CardinalSpline.SatisfiesFunModel1D`. -/
theorem satisfiesFunModel1D_def (K : Finset ℤ) (p : ℤ → ℝ) (f : ℝ → ℝ) :
    SatisfiesFunModel1D K p f = ∀ x : ℝ, ∑ k ∈ K, p k * f (x + (k : ℝ)) = 0 := rfl

/-- Pointwise equivalence for `CardinalSpline.SatisfiesFunModel1D`. -/
theorem satisfiesFunModel1D_iff (K : Finset ℤ) (p : ℤ → ℝ) (f : ℝ → ℝ) :
    SatisfiesFunModel1D K p f ↔ ∀ x : ℝ, ∑ k ∈ K, p k * f (x + (k : ℝ)) = 0 := Iff.rfl

section Fun1DLinearity

variable {K : Finset ℤ} {p : ℤ → ℝ}

/-- Zero function satisfies every univariate continuous difference model. -/
theorem satisfiesFunModel1D_zero (K : Finset ℤ) (p : ℤ → ℝ) :
    SatisfiesFunModel1D K p (0 : ℝ → ℝ) := fun _ ↦ by simp

/-- Closure of `SatisfiesFunModel1D` under addition. -/
theorem SatisfiesFunModel1D.add {f₁ f₂ : ℝ → ℝ} (hf₁ : SatisfiesFunModel1D K p f₁)
    (hf₂ : SatisfiesFunModel1D K p f₂) : SatisfiesFunModel1D K p (f₁ + f₂) := fun x ↦ by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf₁ x, hf₂ x, add_zero]

/-- Closure of `SatisfiesFunModel1D` under negation. -/
theorem SatisfiesFunModel1D.neg {f : ℝ → ℝ} (hf : SatisfiesFunModel1D K p f) :
    SatisfiesFunModel1D K p (-f) := fun x ↦ by
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hf x, neg_zero]

/-- Closure of `SatisfiesFunModel1D` under subtraction. -/
theorem SatisfiesFunModel1D.sub {f₁ f₂ : ℝ → ℝ} (hf₁ : SatisfiesFunModel1D K p f₁)
    (hf₂ : SatisfiesFunModel1D K p f₂) : SatisfiesFunModel1D K p (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Closure of `SatisfiesFunModel1D` under scalar multiplication. -/
theorem SatisfiesFunModel1D.smul {f : ℝ → ℝ} (r : ℝ) (hf : SatisfiesFunModel1D K p f) :
    SatisfiesFunModel1D K p (r • f) := fun x ↦ by
  have hs : ∑ k ∈ K, p k * (r * f (x + (k : ℝ))) = r * ∑ k ∈ K, p k * f (x + (k : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul, hs, hf x, mul_zero]

/-- Linear subspace of functions `ℝ → ℝ` solving `(K, p)`. -/
def funModel1DSubmodule (K : Finset ℤ) (p : ℤ → ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | SatisfiesFunModel1D K p f}
  zero_mem' := satisfiesFunModel1D_zero K p
  add_mem' := SatisfiesFunModel1D.add
  smul_mem' r _ hf := hf.smul r

/-- Membership in `CardinalSpline.funModel1DSubmodule` is equivalent to `SatisfiesFunModel1D`. -/
@[simp, grind =]
theorem mem_funModel1DSubmodule (K : Finset ℤ) (p : ℤ → ℝ) (f : ℝ → ℝ) :
    f ∈ funModel1DSubmodule K p ↔ SatisfiesFunModel1D K p f := Iff.rfl

end Fun1DLinearity

/-- Arbitrary real translation invariance of `SatisfiesFunModel1D` under `x ↦ f (x - t)`. -/
theorem SatisfiesFunModel1D.translate {K : Finset ℤ} {p : ℤ → ℝ} {f : ℝ → ℝ}
    (hf : SatisfiesFunModel1D K p f) (t : ℝ) : SatisfiesFunModel1D K p (fun x ↦ f (x - t)) :=
  fun x ↦ by simpa only [sub_add_eq_add_sub] using hf (x - t)

/-- Arbitrary real translation invariance of `SatisfiesFunModel1D` under `x ↦ f (x + t)`. -/
theorem SatisfiesFunModel1D.translate_add {K : Finset ℤ} {p : ℤ → ℝ} {f : ℝ → ℝ}
    (hf : SatisfiesFunModel1D K p f) (t : ℝ) : SatisfiesFunModel1D K p (fun x ↦ f (x + t)) :=
  fun x ↦ by simpa only [add_right_comm] using hf (x + t)

/-- Bivariate continuous constant-coefficient linear difference model on `ℝ × ℝ`. -/
def SatisfiesFunModel2D (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ × ℝ, ∑ k ∈ K, p k * f (x.1 + (k.1 : ℝ), x.2 + (k.2 : ℝ)) = 0

/-- Definitional formula for `CardinalSpline.SatisfiesFunModel2D`. -/
theorem satisfiesFunModel2D_def (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) (f : ℝ × ℝ → ℝ) :
    SatisfiesFunModel2D K p f =
      ∀ x : ℝ × ℝ, ∑ k ∈ K, p k * f (x.1 + (k.1 : ℝ), x.2 + (k.2 : ℝ)) = 0 := rfl

/-- Pointwise equivalence for `CardinalSpline.SatisfiesFunModel2D`. -/
theorem satisfiesFunModel2D_iff (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) (f : ℝ × ℝ → ℝ) :
    SatisfiesFunModel2D K p f ↔
      ∀ x : ℝ × ℝ, ∑ k ∈ K, p k * f (x.1 + (k.1 : ℝ), x.2 + (k.2 : ℝ)) = 0 := Iff.rfl

section Fun2DLinearity

variable {K : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℝ}

/-- Zero function satisfies every bivariate continuous difference model. -/
theorem satisfiesFunModel2D_zero (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) :
    SatisfiesFunModel2D K p (0 : ℝ × ℝ → ℝ) := fun _ ↦ by simp

/-- Closure of `SatisfiesFunModel2D` under addition. -/
theorem SatisfiesFunModel2D.add {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : SatisfiesFunModel2D K p f₁)
    (hf₂ : SatisfiesFunModel2D K p f₂) : SatisfiesFunModel2D K p (f₁ + f₂) := fun x ↦ by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf₁ x, hf₂ x, add_zero]

/-- Closure of `SatisfiesFunModel2D` under negation. -/
theorem SatisfiesFunModel2D.neg {f : ℝ × ℝ → ℝ} (hf : SatisfiesFunModel2D K p f) :
    SatisfiesFunModel2D K p (-f) := fun x ↦ by
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hf x, neg_zero]

/-- Closure of `SatisfiesFunModel2D` under subtraction. -/
theorem SatisfiesFunModel2D.sub {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : SatisfiesFunModel2D K p f₁)
    (hf₂ : SatisfiesFunModel2D K p f₂) : SatisfiesFunModel2D K p (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- Closure of `SatisfiesFunModel2D` under scalar multiplication. -/
theorem SatisfiesFunModel2D.smul {f : ℝ × ℝ → ℝ} (r : ℝ) (hf : SatisfiesFunModel2D K p f) :
    SatisfiesFunModel2D K p (r • f) := fun x ↦ by
  have hs : ∑ k ∈ K, p k * (r * f (x.1 + (k.1 : ℝ), x.2 + (k.2 : ℝ))) =
      r * ∑ k ∈ K, p k * f (x.1 + (k.1 : ℝ), x.2 + (k.2 : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul, hs, hf x, mul_zero]

/-- Linear subspace of functions `ℝ × ℝ → ℝ` solving `(K, p)`. -/
def funModel2DSubmodule (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {f | SatisfiesFunModel2D K p f}
  zero_mem' := satisfiesFunModel2D_zero K p
  add_mem' := SatisfiesFunModel2D.add
  smul_mem' r _ hf := hf.smul r

/-- Membership in `CardinalSpline.funModel2DSubmodule` is equivalent to `SatisfiesFunModel2D`. -/
@[simp, grind =]
theorem mem_funModel2DSubmodule (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) (f : ℝ × ℝ → ℝ) :
    f ∈ funModel2DSubmodule K p ↔ SatisfiesFunModel2D K p f := Iff.rfl

end Fun2DLinearity

/-- Arbitrary real translation invariance of `SatisfiesFunModel2D` under `x ↦ f (x - t)`. -/
theorem SatisfiesFunModel2D.translate {K : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℝ} {f : ℝ × ℝ → ℝ}
    (hf : SatisfiesFunModel2D K p f) (t : ℝ × ℝ) :
    SatisfiesFunModel2D K p (fun x ↦ f (x - t)) := fun x ↦ by
  have heq : (fun k : ℤ × ℤ ↦ p k * f ((x.1 + (k.1 : ℝ), x.2 + (k.2 : ℝ)) - t)) =
      fun k ↦ p k * f ((x - t).1 + (k.1 : ℝ), (x - t).2 + (k.2 : ℝ)) :=
    funext fun k ↦ congrArg (p k * f ·)
      (Prod.ext (by simp [sub_add_eq_add_sub]) (by simp [sub_add_eq_add_sub]))
  rw [heq]; exact hf (x - t)

/-- Coordinatewise translation invariance of `SatisfiesFunModel2D`. -/
theorem SatisfiesFunModel2D.translate_pair {K : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℝ} {f : ℝ × ℝ → ℝ}
    (hf : SatisfiesFunModel2D K p f) (t₁ t₂ : ℝ) :
    SatisfiesFunModel2D K p (fun x ↦ f (x.1 - t₁, x.2 - t₂)) := fun x ↦ by
  simpa only [sub_add_eq_add_sub] using hf (x.1 - t₁, x.2 - t₂)

end DifferenceModels

/-! ### 2. Integer-Shift Series, Local Finiteness, and Model Reflection -/

section ShiftExpansions

/-- Integer-shift series `∑' i : ι → ℤ, c i * φ (fun a ↦ x a - (i a : ℝ))`. -/
noncomputable def shiftSeries {ι : Type*} (φ : (ι → ℝ) → ℝ) (c : (ι → ℤ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑' i : ι → ℤ, c i * φ (fun a ↦ x a - (i a : ℝ))

/-- Definitional formula for `CardinalSpline.shiftSeries`. -/
theorem shiftSeries_def {ι : Type*} (φ : (ι → ℝ) → ℝ) (c : (ι → ℤ) → ℝ) :
    shiftSeries φ c = fun x ↦ ∑' i : ι → ℤ, c i * φ (fun a ↦ x a - (i a : ℝ)) := rfl

/-- Pointwise evaluation of `CardinalSpline.shiftSeries`. -/
theorem shiftSeries_apply {ι : Type*} (φ : (ι → ℝ) → ℝ) (c : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    shiftSeries φ c x = ∑' i : ι → ℤ, c i * φ (fun a ↦ x a - (i a : ℝ)) := rfl

/-- Zero coefficients yield the zero shift series. -/
@[simp, grind =]
theorem shiftSeries_zero_coeff {ι : Type*} (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    shiftSeries φ (0 : (ι → ℤ) → ℝ) x = 0 := by simp [shiftSeries_apply]

/-- Zero generator yields the zero shift series. -/
@[simp, grind =]
theorem shiftSeries_zero_gen {ι : Type*} (c : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    shiftSeries (0 : (ι → ℝ) → ℝ) c x = 0 := by simp [shiftSeries_apply]

/-- Univariate integer-shift series `∑' i : ℤ, c i * φ (x - (i : ℝ))`. -/
noncomputable def shiftSeries1D (φ : ℝ → ℝ) (c : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑' i : ℤ, c i * φ (x - (i : ℝ))

/-- Definitional formula for `CardinalSpline.shiftSeries1D`. -/
theorem shiftSeries1D_def (φ : ℝ → ℝ) (c : ℤ → ℝ) :
    shiftSeries1D φ c = fun x ↦ ∑' i : ℤ, c i * φ (x - (i : ℝ)) := rfl

/-- Pointwise evaluation of `CardinalSpline.shiftSeries1D`. -/
theorem shiftSeries1D_apply (φ : ℝ → ℝ) (c : ℤ → ℝ) (x : ℝ) :
    shiftSeries1D φ c x = ∑' i : ℤ, c i * φ (x - (i : ℝ)) := rfl

/-- Zero coefficients yield the zero 1D shift series. -/
@[simp, grind =]
theorem shiftSeries1D_zero_coeff (φ : ℝ → ℝ) (x : ℝ) :
    shiftSeries1D φ (0 : ℤ → ℝ) x = 0 := by simp [shiftSeries1D_apply]

/-- Zero generator yields the zero 1D shift series. -/
@[simp, grind =]
theorem shiftSeries1D_zero_gen (c : ℤ → ℝ) (x : ℝ) :
    shiftSeries1D (0 : ℝ → ℝ) c x = 0 := by simp [shiftSeries1D_apply]

/-- Bivariate integer-shift series `∑' ij : ℤ × ℤ, c ij * φ (p.1 - ij.1, p.2 - ij.2)`. -/
noncomputable def shiftSeries2D (φ : ℝ × ℝ → ℝ) (c : ℤ × ℤ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' ij : ℤ × ℤ, c ij * φ (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ))

/-- Definitional formula for `CardinalSpline.shiftSeries2D`. -/
theorem shiftSeries2D_def (φ : ℝ × ℝ → ℝ) (c : ℤ × ℤ → ℝ) :
    shiftSeries2D φ c = fun p ↦ ∑' ij : ℤ × ℤ, c ij * φ (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ)) := rfl

/-- Pointwise evaluation of `CardinalSpline.shiftSeries2D`. -/
theorem shiftSeries2D_apply (φ : ℝ × ℝ → ℝ) (c : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    shiftSeries2D φ c p = ∑' ij : ℤ × ℤ, c ij * φ (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ)) := rfl

/-- Zero coefficients yield the zero 2D shift series. -/
@[simp, grind =]
theorem shiftSeries2D_zero_coeff (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    shiftSeries2D φ (0 : ℤ × ℤ → ℝ) p = 0 := by simp [shiftSeries2D_apply]

/-- Zero generator yields the zero 2D shift series. -/
@[simp, grind =]
theorem shiftSeries2D_zero_gen (c : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    shiftSeries2D (0 : ℝ × ℝ → ℝ) c p = 0 := by simp [shiftSeries2D_apply]

private lemma exists_finset_Icc_of_isCompact_support1D {φ : ℝ → ℝ} (hφ : HasCompactSupport φ)
    (x : ℝ) : ∃ S : Finset ℤ, ∀ i : ℤ, i ∉ S → φ (x - (i : ℝ)) = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hφ.isCompact.isBounded
  refine ⟨Finset.Icc ⌈x - R⌉ ⌊x + R⌋, fun i hi ↦ ?_⟩
  by_contra hne
  have hmem : x - (i : ℝ) ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport φ hne)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
  exact hi (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩)

private lemma exists_finset_shift {ι : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ}
    (hφ : HasCompactSupport φ) (x : ι → ℝ) :
    ∃ S : Finset (ι → ℤ), ∀ i : ι → ℤ, i ∉ S → φ (fun a ↦ x a - (i a : ℝ)) = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hbound : ∀ a : ι, ∃ R : ℝ, ∀ y ∈ tsupport φ, |y a| ≤ R := fun a ↦ by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp
      (hφ.isCompact.image (continuous_apply a)).isBounded
    exact ⟨R, fun y hy ↦ by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hR (Set.mem_image_of_mem _ hy)⟩
  choose R hR using hbound
  refine ⟨Fintype.piFinset fun a ↦ Finset.Icc ⌈x a - R a⌉ ⌊x a + R a⌋, fun i hi ↦ ?_⟩
  by_contra hne
  refine hi (Fintype.mem_piFinset.mpr fun a ↦ Finset.mem_Icc.mpr ?_)
  have hle : |x a - (i a : ℝ)| ≤ R a := hR a _ (subset_tsupport φ hne)
  rw [abs_le] at hle
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

private lemma exists_finset_shift2D {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) (p : ℝ × ℝ) :
    ∃ S : Finset (ℤ × ℤ), ∀ ij : ℤ × ℤ, ij ∉ S → φ (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ)) = 0 := by
  obtain ⟨R₁, hR₁⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp
    (hφ.isCompact.image continuous_fst).isBounded
  obtain ⟨R₂, hR₂⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp
    (hφ.isCompact.image continuous_snd).isBounded
  refine ⟨Finset.Icc ⌈p.1 - R₁⌉ ⌊p.1 + R₁⌋ ×ˢ Finset.Icc ⌈p.2 - R₂⌉ ⌊p.2 + R₂⌋, fun ij hij ↦ ?_⟩
  by_contra hne
  have hmem := subset_tsupport φ hne
  have h1 : |p.1 - (ij.1 : ℝ)| ≤ R₁ := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR₁ (Set.mem_image_of_mem _ hmem)
  have h2 : |p.2 - (ij.2 : ℝ)| ≤ R₂ := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR₂ (Set.mem_image_of_mem _ hmem)
  rw [abs_le] at h1 h2
  exact hij (Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩,
      Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩⟩)

/-- **Local finiteness (general dimension)** under `HasCompactSupport φ`. -/
theorem finite_support_shift {ι : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ}
    (hφ : HasCompactSupport φ) (x : ι → ℝ) :
    {i : ι → ℤ | φ (fun a ↦ x a - (i a : ℝ)) ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset_shift hφ x
  exact S.finite_toSet.subset fun i hi ↦ by_contra fun hnot ↦ hi (hS i hnot)

/-- **Local finiteness (1D)** under `HasCompactSupport φ`. -/
theorem finite_support_shift1D {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) (x : ℝ) :
    {i : ℤ | φ (x - (i : ℝ)) ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset_Icc_of_isCompact_support1D hφ x
  exact S.finite_toSet.subset fun i hi ↦ by_contra fun hnot ↦ hi (hS i hnot)

/-- **Local finiteness (2D)** under `HasCompactSupport φ`. -/
theorem finite_support_shift2D {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) (p : ℝ × ℝ) :
    {ij : ℤ × ℤ | φ (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ)) ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset_shift2D hφ p
  exact S.finite_toSet.subset fun ij hij ↦ by_contra fun hnot ↦ hij (hS ij hnot)

/-- **Unconditional summability (general dimension)** under `HasCompactSupport φ`. -/
theorem summable_shift {ι : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ}
    (hφ : HasCompactSupport φ) (c : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    Summable (fun i : ι → ℤ ↦ c i * φ (fun a ↦ x a - (i a : ℝ))) := by
  obtain ⟨S, hS⟩ := exists_finset_shift hφ x
  exact summable_of_ne_finset_zero fun i hi ↦ by rw [hS i hi, mul_zero]

/-- **Unconditional summability (1D)** under `HasCompactSupport φ`. -/
theorem summable_shift1D {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) (c : ℤ → ℝ) (x : ℝ) :
    Summable (fun i : ℤ ↦ c i * φ (x - (i : ℝ))) := by
  obtain ⟨S, hS⟩ := exists_finset_Icc_of_isCompact_support1D hφ x
  exact summable_of_ne_finset_zero fun i hi ↦ by rw [hS i hi, mul_zero]

/-- **Unconditional summability (2D)** under `HasCompactSupport φ`. -/
theorem summable_shift2D {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) (c : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    Summable (fun ij : ℤ × ℤ ↦ c ij * φ (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ))) := by
  obtain ⟨S, hS⟩ := exists_finset_shift2D hφ p
  exact summable_of_ne_finset_zero fun ij hij ↦ by rw [hS ij hij, mul_zero]

/-- Additivity of `CardinalSpline.shiftSeries` under compact support. -/
theorem shiftSeries_add {ι : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ} (hφ : HasCompactSupport φ)
    (c₁ c₂ : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    shiftSeries φ (c₁ + c₂) x = shiftSeries φ c₁ x + shiftSeries φ c₂ x := by
  simp only [shiftSeries_apply, Pi.add_apply, add_mul]
  exact (summable_shift hφ c₁ x).tsum_add (summable_shift hφ c₂ x)

/-- Scalar homogeneity of `CardinalSpline.shiftSeries`. -/
theorem shiftSeries_smul {ι : Type*} (φ : (ι → ℝ) → ℝ) (r : ℝ)
    (c : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    shiftSeries φ (r • c) x = r * shiftSeries φ c x := by
  simp only [shiftSeries_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Finite-sum linearity of `CardinalSpline.shiftSeries` under compact support. -/
theorem shiftSeries_finset_sum {ι α : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ}
    (hφ : HasCompactSupport φ) (s : Finset α) (c : α → (ι → ℤ) → ℝ) (x : ι → ℝ) :
    shiftSeries φ (∑ j ∈ s, c j) x = ∑ j ∈ s, shiftSeries φ (c j) x := by
  simp only [shiftSeries_apply, Finset.sum_apply, Finset.sum_mul]
  exact Summable.tsum_finsetSum fun j _ ↦ summable_shift hφ (c j) x

/-- Additivity of `CardinalSpline.shiftSeries1D` under compact support. -/
theorem shiftSeries1D_add {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) (c₁ c₂ : ℤ → ℝ) (x : ℝ) :
    shiftSeries1D φ (c₁ + c₂) x = shiftSeries1D φ c₁ x + shiftSeries1D φ c₂ x := by
  simp only [shiftSeries1D_apply, Pi.add_apply, add_mul]
  exact (summable_shift1D hφ c₁ x).tsum_add (summable_shift1D hφ c₂ x)

/-- Scalar homogeneity of `CardinalSpline.shiftSeries1D`. -/
theorem shiftSeries1D_smul (φ : ℝ → ℝ) (r : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    shiftSeries1D φ (r • c) x = r * shiftSeries1D φ c x := by
  simp only [shiftSeries1D_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Finite-sum linearity of `CardinalSpline.shiftSeries1D` under compact support. -/
theorem shiftSeries1D_finset_sum {α : Type*} {φ : ℝ → ℝ} (hφ : HasCompactSupport φ)
    (s : Finset α) (c : α → ℤ → ℝ) (x : ℝ) :
    shiftSeries1D φ (∑ j ∈ s, c j) x = ∑ j ∈ s, shiftSeries1D φ (c j) x := by
  simp only [shiftSeries1D_apply, Finset.sum_apply, Finset.sum_mul]
  exact Summable.tsum_finsetSum fun j _ ↦ summable_shift1D hφ (c j) x

/-- Additivity of `CardinalSpline.shiftSeries2D` under compact support. -/
theorem shiftSeries2D_add {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) (c₁ c₂ : ℤ × ℤ → ℝ)
    (p : ℝ × ℝ) : shiftSeries2D φ (c₁ + c₂) p = shiftSeries2D φ c₁ p + shiftSeries2D φ c₂ p := by
  simp only [shiftSeries2D_apply, Pi.add_apply, add_mul]
  exact (summable_shift2D hφ c₁ p).tsum_add (summable_shift2D hφ c₂ p)

/-- Scalar homogeneity of `CardinalSpline.shiftSeries2D`. -/
theorem shiftSeries2D_smul (φ : ℝ × ℝ → ℝ) (r : ℝ) (c : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    shiftSeries2D φ (r • c) p = r * shiftSeries2D φ c p := by
  simp only [shiftSeries2D_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Finite-sum linearity of `CardinalSpline.shiftSeries2D` under compact support. -/
theorem shiftSeries2D_finset_sum {α : Type*} {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ)
    (s : Finset α) (c : α → ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    shiftSeries2D φ (∑ j ∈ s, c j) p = ∑ j ∈ s, shiftSeries2D φ (c j) p := by
  simp only [shiftSeries2D_apply, Finset.sum_apply, Finset.sum_mul]
  exact Summable.tsum_finsetSum fun j _ ↦ summable_shift2D hφ (c j) p

/-- Global linear independence of integer shifts on `ι → ℝ`. -/
def HasLinearlyIndependentShifts {ι : Type*} (φ : (ι → ℝ) → ℝ) : Prop :=
  ∀ c : (ι → ℤ) → ℝ, (∀ x : ι → ℝ, shiftSeries φ c x = 0) → c = 0

/-- Definitional formula for `CardinalSpline.HasLinearlyIndependentShifts`. -/
theorem hasLinearlyIndependentShifts_def {ι : Type*} (φ : (ι → ℝ) → ℝ) :
    HasLinearlyIndependentShifts φ =
      ∀ c : (ι → ℤ) → ℝ, (∀ x : ι → ℝ, shiftSeries φ c x = 0) → c = 0 := rfl

/-- Univariate global linear independence of integer shifts. -/
def HasLinearlyIndependentShifts1D (φ : ℝ → ℝ) : Prop :=
  ∀ c : ℤ → ℝ, (∀ x : ℝ, shiftSeries1D φ c x = 0) → c = 0

/-- Definitional formula for `CardinalSpline.HasLinearlyIndependentShifts1D`. -/
theorem hasLinearlyIndependentShifts1D_def (φ : ℝ → ℝ) :
    HasLinearlyIndependentShifts1D φ =
      ∀ c : ℤ → ℝ, (∀ x : ℝ, shiftSeries1D φ c x = 0) → c = 0 := rfl

/-- Bivariate global linear independence of integer shifts. -/
def HasLinearlyIndependentShifts2D (φ : ℝ × ℝ → ℝ) : Prop :=
  ∀ c : ℤ × ℤ → ℝ, (∀ p : ℝ × ℝ, shiftSeries2D φ c p = 0) → c = 0

/-- Definitional formula for `CardinalSpline.HasLinearlyIndependentShifts2D`. -/
theorem hasLinearlyIndependentShifts2D_def (φ : ℝ × ℝ → ℝ) :
    HasLinearlyIndependentShifts2D φ =
      ∀ c : ℤ × ℤ → ℝ, (∀ p : ℝ × ℝ, shiftSeries2D φ c p = 0) → c = 0 := rfl

/-- **Key commutation identity (general dimension)**: applying a finite constant-coefficient
difference stencil to `shiftSeries φ c` commutes into `shiftSeries` of the stencil residual. -/
theorem sum_shiftSeries_eq_shiftSeries {ι : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ}
    (hφ : HasCompactSupport φ) (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ) (c : (ι → ℤ) → ℝ)
    (x : ι → ℝ) :
    ∑ k ∈ K, p k * shiftSeries φ c (fun a ↦ x a + (k a : ℝ)) =
      shiftSeries φ (fun i ↦ ∑ k ∈ K, p k * c (i + k)) x := by
  have hreidx : ∀ k ∈ K,
      p k * shiftSeries φ c (fun a ↦ x a + (k a : ℝ)) =
        ∑' i : ι → ℤ, (p k * c (i + k)) * φ (fun a ↦ x a - (i a : ℝ)) := fun k _ ↦ by
    rw [shiftSeries_apply, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq]
    refine tsum_congr fun i ↦ ?_
    change p k * (c (i + k) * φ (fun a ↦ x a + (k a : ℝ) - ((i + k) a : ℝ))) =
      p k * c (i + k) * φ (fun a ↦ x a - (i a : ℝ))
    rw [mul_assoc, show (fun a ↦ x a + (k a : ℝ) - ((i + k) a : ℝ)) =
      fun a ↦ x a - (i a : ℝ) from funext fun a ↦ by simp only [Pi.add_apply, Int.cast_add]; ring]
  rw [Finset.sum_congr rfl hreidx, ← Summable.tsum_finsetSum fun k _ ↦
    summable_shift hφ (fun i ↦ p k * c (i + k)) x]
  exact tsum_congr fun i ↦ by rw [Finset.sum_mul]

/-- **Key commutation identity (1D)**. -/
theorem sum_shiftSeries1D_eq_shiftSeries1D {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) (K : Finset ℤ)
    (p : ℤ → ℝ) (c : ℤ → ℝ) (x : ℝ) :
    ∑ k ∈ K, p k * shiftSeries1D φ c (x + (k : ℝ)) =
      shiftSeries1D φ (fun i ↦ ∑ k ∈ K, p k * c (i + k)) x := by
  have hreidx : ∀ k ∈ K,
      p k * shiftSeries1D φ c (x + (k : ℝ)) =
        ∑' i : ℤ, (p k * c (i + k)) * φ (x - (i : ℝ)) := fun k _ ↦ by
    rw [shiftSeries1D_apply, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq]
    refine tsum_congr fun i ↦ ?_
    change p k * (c (i + k) * φ (x + (k : ℝ) - ((i + k : ℤ) : ℝ))) =
      p k * c (i + k) * φ (x - (i : ℝ))
    rw [Int.cast_add, show x + (k : ℝ) - ((i : ℝ) + (k : ℝ)) = x - (i : ℝ) by ring, mul_assoc]
  rw [Finset.sum_congr rfl hreidx, ← Summable.tsum_finsetSum fun k _ ↦
    summable_shift1D hφ (fun i ↦ p k * c (i + k)) x]
  exact tsum_congr fun i ↦ by rw [Finset.sum_mul]

/-- **Key commutation identity (2D)**. -/
theorem sum_shiftSeries2D_eq_shiftSeries2D {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ)
    (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) (c : ℤ × ℤ → ℝ) (pt : ℝ × ℝ) :
    ∑ k ∈ K, p k * shiftSeries2D φ c (pt.1 + (k.1 : ℝ), pt.2 + (k.2 : ℝ)) =
      shiftSeries2D φ (fun ij ↦ ∑ k ∈ K, p k * c (ij + k)) pt := by
  have hreidx : ∀ k ∈ K,
      p k * shiftSeries2D φ c (pt.1 + (k.1 : ℝ), pt.2 + (k.2 : ℝ)) =
        ∑' ij : ℤ × ℤ, (p k * c (ij + k)) * φ (pt.1 - (ij.1 : ℝ), pt.2 - (ij.2 : ℝ)) :=
    fun k _ ↦ by
      rw [shiftSeries2D_apply, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq]
      refine tsum_congr fun ij ↦ ?_
      change p k * (c (ij + k) * φ (pt.1 + (k.1 : ℝ) - ((ij + k).1 : ℝ),
        pt.2 + (k.2 : ℝ) - ((ij + k).2 : ℝ))) =
          p k * c (ij + k) * φ (pt.1 - (ij.1 : ℝ), pt.2 - (ij.2 : ℝ))
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
      rw [show pt.1 + (k.1 : ℝ) - ((ij.1 : ℝ) + (k.1 : ℝ)) = pt.1 - (ij.1 : ℝ) by ring,
        show pt.2 + (k.2 : ℝ) - ((ij.2 : ℝ) + (k.2 : ℝ)) = pt.2 - (ij.2 : ℝ) by ring, mul_assoc]
  rw [Finset.sum_congr rfl hreidx, ← Summable.tsum_finsetSum fun k _ ↦
    summable_shift2D hφ (fun ij ↦ p k * c (ij + k)) pt]
  exact tsum_congr fun ij ↦ by rw [Finset.sum_mul]

/-- **Forward model preservation (general dimension)**. -/
theorem satisfiesFunModel_shiftSeries {ι : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ}
    (hφ : HasCompactSupport φ) {K : Finset (ι → ℤ)} {p : (ι → ℤ) → ℝ} {c : (ι → ℤ) → ℝ}
    (hc : SatisfiesSeqModel K p c) : SatisfiesFunModel K p (shiftSeries φ c) := fun x ↦ by
  rw [sum_shiftSeries_eq_shiftSeries hφ K p c x,
    show (fun i : ι → ℤ ↦ ∑ k ∈ K, p k * c (i + k)) = 0 from funext hc, shiftSeries_zero_coeff]

/-- **Converse model reflection (general dimension)**. -/
theorem satisfiesSeqModel_of_satisfiesFunModel {ι : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ}
    (hφ : HasCompactSupport φ) (hind : HasLinearlyIndependentShifts φ) {K : Finset (ι → ℤ)}
    {p : (ι → ℤ) → ℝ} {c : (ι → ℤ) → ℝ} (hf : SatisfiesFunModel K p (shiftSeries φ c)) :
    SatisfiesSeqModel K p c :=
  congrFun (hind _ fun x ↦ by rw [← sum_shiftSeries_eq_shiftSeries hφ K p c x]; exact hf x)

/-- **Forward model preservation (1D)**. -/
theorem satisfiesFunModel1D_shiftSeries1D {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) {K : Finset ℤ}
    {p : ℤ → ℝ} {c : ℤ → ℝ} (hc : SatisfiesSeqModel K p c) :
    SatisfiesFunModel1D K p (shiftSeries1D φ c) := fun x ↦ by
  rw [sum_shiftSeries1D_eq_shiftSeries1D hφ K p c x,
    show (fun i : ℤ ↦ ∑ k ∈ K, p k * c (i + k)) = 0 from funext hc, shiftSeries1D_zero_coeff]

/-- **Converse model reflection (1D)**. -/
theorem satisfiesSeqModel_of_satisfiesFunModel1D {φ : ℝ → ℝ} (hφ : HasCompactSupport φ)
    (hind : HasLinearlyIndependentShifts1D φ) {K : Finset ℤ} {p : ℤ → ℝ} {c : ℤ → ℝ}
    (hf : SatisfiesFunModel1D K p (shiftSeries1D φ c)) : SatisfiesSeqModel K p c :=
  congrFun (hind _ fun x ↦ by rw [← sum_shiftSeries1D_eq_shiftSeries1D hφ K p c x]; exact hf x)

/-- **Forward model preservation (2D)**. -/
theorem satisfiesFunModel2D_shiftSeries2D {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ)
    {K : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℝ} {c : ℤ × ℤ → ℝ} (hc : SatisfiesSeqModel K p c) :
    SatisfiesFunModel2D K p (shiftSeries2D φ c) := fun pt ↦ by
  rw [sum_shiftSeries2D_eq_shiftSeries2D hφ K p c pt,
    show (fun ij : ℤ × ℤ ↦ ∑ k ∈ K, p k * c (ij + k)) = 0 from funext hc, shiftSeries2D_zero_coeff]

/-- **Converse model reflection (2D)**. -/
theorem satisfiesSeqModel_of_satisfiesFunModel2D {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ)
    (hind : HasLinearlyIndependentShifts2D φ) {K : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℝ}
    {c : ℤ × ℤ → ℝ} (hf : SatisfiesFunModel2D K p (shiftSeries2D φ c)) :
    SatisfiesSeqModel K p c :=
  congrFun (hind _ fun pt ↦ by rw [← sum_shiftSeries2D_eq_shiftSeries2D hφ K p c pt]; exact hf pt)

/-- **Model equivalence (general dimension)** under compact support and shift independence. -/
theorem satisfiesFunModel_shiftSeries_iff {ι : Type*} [Finite ι] {φ : (ι → ℝ) → ℝ}
    (hφ : HasCompactSupport φ) (hind : HasLinearlyIndependentShifts φ) (K : Finset (ι → ℤ))
    (p : (ι → ℤ) → ℝ) (c : (ι → ℤ) → ℝ) :
    SatisfiesFunModel K p (shiftSeries φ c) ↔ SatisfiesSeqModel K p c :=
  ⟨satisfiesSeqModel_of_satisfiesFunModel hφ hind, satisfiesFunModel_shiftSeries hφ⟩

/-- **Model equivalence (1D)** under compact support and shift independence. -/
theorem satisfiesFunModel1D_shiftSeries1D_iff {φ : ℝ → ℝ} (hφ : HasCompactSupport φ)
    (hind : HasLinearlyIndependentShifts1D φ) (K : Finset ℤ) (p : ℤ → ℝ) (c : ℤ → ℝ) :
    SatisfiesFunModel1D K p (shiftSeries1D φ c) ↔ SatisfiesSeqModel K p c :=
  ⟨satisfiesSeqModel_of_satisfiesFunModel1D hφ hind, satisfiesFunModel1D_shiftSeries1D hφ⟩

/-- **Model equivalence (2D)** under compact support and shift independence. -/
theorem satisfiesFunModel2D_shiftSeries2D_iff {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ)
    (hind : HasLinearlyIndependentShifts2D φ) (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ)
    (c : ℤ × ℤ → ℝ) :
    SatisfiesFunModel2D K p (shiftSeries2D φ c) ↔ SatisfiesSeqModel K p c :=
  ⟨satisfiesSeqModel_of_satisfiesFunModel2D hφ hind, satisfiesFunModel2D_shiftSeries2D hφ⟩

/-- **Fubini factorization for product generators** under compact support. -/
theorem shiftSeries2D_mul {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : HasCompactSupport φ₁)
    (hφ₂ : HasCompactSupport φ₂) (c : ℤ × ℤ → ℝ) (x y : ℝ) :
    shiftSeries2D (fun p ↦ φ₁ p.1 * φ₂ p.2) c (x, y) =
      shiftSeries1D φ₁ (fun i ↦ shiftSeries1D φ₂ (fun j ↦ c (i, j)) y) x := by
  obtain ⟨S₁, hS₁⟩ := exists_finset_Icc_of_isCompact_support1D hφ₁ x
  obtain ⟨S₂, hS₂⟩ := exists_finset_Icc_of_isCompact_support1D hφ₂ y
  rw [shiftSeries2D_apply, tsum_eq_sum (s := S₁ ×ˢ S₂)]
  · rw [Finset.sum_product, shiftSeries1D_apply, tsum_eq_sum (s := S₁)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [shiftSeries1D_apply, tsum_eq_sum (s := S₂), Finset.sum_mul]
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · intro j hj; rw [hS₂ j hj, mul_zero]
    · intro i hi; rw [hS₁ i hi, mul_zero]
  · intro ij hij
    rw [Finset.mem_product] at hij
    by_cases h1 : ij.1 ∈ S₁
    · simp [hS₂ ij.2 fun h2 ↦ hij ⟨h1, h2⟩]
    · simp [hS₁ ij.1 h1]

/-- **Tensor-product preservation of shift independence**. -/
theorem hasLinearlyIndependentShifts2D_mul {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : HasCompactSupport φ₁)
    (hφ₂ : HasCompactSupport φ₂) (hind₁ : HasLinearlyIndependentShifts1D φ₁)
    (hind₂ : HasLinearlyIndependentShifts1D φ₂) :
    HasLinearlyIndependentShifts2D (fun p ↦ φ₁ p.1 * φ₂ p.2) := by
  intro c hc
  have hcol : ∀ y : ℝ, ∀ i : ℤ, shiftSeries1D φ₂ (fun j ↦ c (i, j)) y = 0 := fun y ↦
    congrFun (hind₁ (fun i ↦ shiftSeries1D φ₂ (fun j ↦ c (i, j)) y) fun x ↦ by
      rw [← shiftSeries2D_mul hφ₁ hφ₂ c x y]; exact hc (x, y))
  ext ⟨i, j⟩
  exact congrFun (hind₂ (fun j ↦ c (i, j)) fun y ↦ hcol y i) j

/-- Double-width unit box indicator `Set.indicator (Set.Ico 0 2) 1`. -/
noncomputable def doubleBox : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 2) 1

/-- Definitional formula for `CardinalSpline.doubleBox`. -/
theorem doubleBox_def : doubleBox = Set.indicator (Set.Ico (0 : ℝ) 2) 1 := rfl

/-- `CardinalSpline.doubleBox` has compact support contained in `[0, 2]`. -/
theorem hasCompactSupport_doubleBox : HasCompactSupport doubleBox :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 2))
    fun _ hx ↦ Set.Ico_subset_Icc_self (Set.support_indicator_subset hx)

/-- Exact two-term evaluation `shiftSeries1D doubleBox c x = c (⌊x⌋ - 1) + c ⌊x⌋`. -/
theorem shiftSeries1D_doubleBox_eq (c : ℤ → ℝ) (x : ℝ) :
    shiftSeries1D doubleBox c x = c (⌊x⌋ - 1) + c ⌊x⌋ := by
  rw [shiftSeries1D_apply, tsum_eq_sum (s := {⌊x⌋ - 1, ⌊x⌋})]
  · rw [Finset.sum_pair (by omega)]
    have h1 : x - ((⌊x⌋ - 1 : ℤ) : ℝ) ∈ Set.Ico (0 : ℝ) 2 := by
      push_cast; exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
    have h2 : x - (⌊x⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 2 :=
      ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
    rw [doubleBox_def, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    simp only [Pi.one_apply, mul_one]
  · intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi; push Not at hi
    have hnot : x - (i : ℝ) ∉ Set.Ico (0 : ℝ) 2 := fun hmem ↦ by
      have hi1 : i ≤ ⌊x⌋ := Int.le_floor.mpr (sub_nonneg.mp hmem.1)
      have hi2 : ⌊x⌋ - 1 ≤ i := by
        have hlt : ⌊x⌋ < i + 2 := by
          by_contra hcon
          have hcast : ((i + 2 : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr (not_lt.mp hcon)
          push_cast at hcast; linarith [Int.floor_le x, hmem.2]
        omega
      omega
    rw [doubleBox_def, Set.indicator_of_notMem hnot, mul_zero]

private lemma altSeq_shiftSeries1D_doubleBox_eq_zero (x : ℝ) :
    shiftSeries1D doubleBox (fun i : ℤ ↦ if Even i then (1 : ℝ) else -1) x = 0 := by
  rw [shiftSeries1D_doubleBox_eq]
  have hpar : Even (⌊x⌋ - 1) ↔ ¬ Even ⌊x⌋ := by rw [Int.even_sub]; simp
  by_cases he : Even ⌊x⌋
  · rw [ite_eq_right (mt hpar.mp (not_not.mpr he)), ite_eq_left he]; norm_num
  · rw [ite_eq_left (hpar.mpr he), ite_eq_right he]; norm_num

/-- **Sharpness of linear independence**: `doubleBox` fails `HasLinearlyIndependentShifts1D`. -/
theorem not_hasLinearlyIndependentShifts1D_doubleBox :
    ¬ HasLinearlyIndependentShifts1D doubleBox := fun hind ↦ by
  have hc0 := congrFun (hind _ altSeq_shiftSeries1D_doubleBox_eq_zero) 0
  simp at hc0

/-- **Model-reflection failure without linear independence**: alternating sequence witness on
`doubleBox`. -/
theorem exists_doubleBox_model_not_seqModel :
    ∃ c : ℤ → ℝ,
      SatisfiesFunModel1D {0} (fun _ ↦ (1 : ℝ)) (shiftSeries1D doubleBox c) ∧
        ¬ SatisfiesSeqModel {0} (fun _ ↦ (1 : ℝ)) c :=
  ⟨fun i ↦ if Even i then 1 else -1,
    fun x ↦ by simp [altSeq_shiftSeries1D_doubleBox_eq_zero],
    fun hseq ↦ by have h0 := hseq 0; simp at h0⟩

end ShiftExpansions

/-! ### 3. Centered Cardinal Cubic and Bicubic B-Splines -/

section CardinalCubic

/-- Centered cardinal cubic B-spline `B(x) = BSpline.basis (fun n ↦ (n : ℝ)) 3 0 (x + 2)`. -/
noncomputable def cardinalCubic (x : ℝ) : ℝ :=
  BSpline.basis (fun n : ℕ ↦ (n : ℝ)) 3 0 (x + 2)

/-- Definitional formula for `CardinalSpline.cardinalCubic`. -/
theorem cardinalCubic_def (x : ℝ) :
    cardinalCubic x = BSpline.basis (fun n : ℕ ↦ (n : ℝ)) 3 0 (x + 2) := rfl

private lemma basis_natCast_succ (p i : ℕ) (u : ℝ) :
    BSpline.basis (fun n : ℕ ↦ (n : ℝ)) (p + 1) i u =
      ((u - (i : ℝ)) / ((p : ℝ) + 1)) * BSpline.basis (fun n : ℕ ↦ (n : ℝ)) p i u +
        (((i : ℝ) + (p : ℝ) + 2 - u) / ((p : ℝ) + 1)) *
          BSpline.basis (fun n : ℕ ↦ (n : ℝ)) p (i + 1) u := by
  rw [BSpline.basis_succ_apply]
  have h1 : ((i + p + 1 : ℕ) : ℝ) ≠ (i : ℝ) := by exact_mod_cast (by omega : i + p + 1 ≠ i)
  have h2 : ((i + p + 2 : ℕ) : ℝ) ≠ ((i + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : i + p + 2 ≠ i + 1)
  rw [ite_eq_right h1, ite_eq_right h2]
  have hd1 : ((i + p + 1 : ℕ) : ℝ) - (i : ℝ) = (p : ℝ) + 1 := by push_cast; ring
  have hd2 : ((i + p + 2 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
  have hn2 : ((i + p + 2 : ℕ) : ℝ) - u = (i : ℝ) + (p : ℝ) + 2 - u := by push_cast; ring
  rw [hd1, hd2, hn2]

private lemma basis0_natCast_eq_one {i : ℕ} {u : ℝ} (h1 : (i : ℝ) ≤ u) (h2 : u < (i + 1 : ℝ)) :
    BSpline.basis (fun n : ℕ ↦ (n : ℝ)) 0 i u = 1 := by
  rw [BSpline.basis_zero_apply]; exact ite_eq_left ⟨h1, by push_cast; exact h2⟩

private lemma basis0_natCast_eq_zero {i : ℕ} {u : ℝ} (h : u < (i : ℝ) ∨ (i + 1 : ℝ) ≤ u) :
    BSpline.basis (fun n : ℕ ↦ (n : ℝ)) 0 i u = 0 := by
  rw [BSpline.basis_zero_apply]
  exact ite_eq_right fun ⟨ha, hb⟩ ↦ by push_cast at hb; rcases h with h | h <;> linarith

private lemma cardinalCubic_piecewise (x : ℝ) :
    cardinalCubic x =
      if x < -2 then 0
      else if x < -1 then (x + 2) ^ 3 / 6
      else if x < 0 then (4 - 6 * x ^ 2 - 3 * x ^ 3) / 6
      else if x < 1 then (4 - 6 * x ^ 2 + 3 * x ^ 3) / 6
      else if x < 2 then (2 - x) ^ 3 / 6
      else 0 := by
  rw [cardinalCubic_def]; simp only [basis_natCast_succ]; push_cast
  rcases lt_or_ge x (-2) with h1 | h1
  · rw [ite_eq_left h1, basis0_natCast_eq_zero (Or.inl (by linarith)),
      basis0_natCast_eq_zero (Or.inl (by norm_num; linarith)),
      basis0_natCast_eq_zero (Or.inl (by norm_num; linarith)),
      basis0_natCast_eq_zero (Or.inl (by norm_num; linarith))]; ring
  · rw [ite_eq_right (not_lt.mpr h1)]
    rcases lt_or_ge x (-1) with h2 | h2
    · rw [ite_eq_left h2, basis0_natCast_eq_one (by norm_num; linarith) (by norm_num; linarith),
        basis0_natCast_eq_zero (Or.inl (by norm_num; linarith)),
        basis0_natCast_eq_zero (Or.inl (by norm_num; linarith)),
        basis0_natCast_eq_zero (Or.inl (by norm_num; linarith))]; ring
    · rw [ite_eq_right (not_lt.mpr h2)]
      rcases lt_or_ge x 0 with h3 | h3
      · rw [ite_eq_left h3, basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
          basis0_natCast_eq_one (by norm_num; linarith) (by norm_num; linarith),
          basis0_natCast_eq_zero (Or.inl (by norm_num; linarith)),
          basis0_natCast_eq_zero (Or.inl (by norm_num; linarith))]; ring
      · rw [ite_eq_right (not_lt.mpr h3)]
        rcases lt_or_ge x 1 with h4 | h4
        · rw [ite_eq_left h4, basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
            basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
            basis0_natCast_eq_one (by norm_num; linarith) (by norm_num; linarith),
            basis0_natCast_eq_zero (Or.inl (by norm_num; linarith))]; ring
        · rw [ite_eq_right (not_lt.mpr h4)]
          rcases lt_or_ge x 2 with h5 | h5
          · rw [ite_eq_left h5, basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
              basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
              basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
              basis0_natCast_eq_one (by norm_num; linarith) (by norm_num; linarith)]; ring
          · rw [ite_eq_right (not_lt.mpr h5),
              basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
              basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
              basis0_natCast_eq_zero (Or.inr (by norm_num; linarith)),
              basis0_natCast_eq_zero (Or.inr (by norm_num; linarith))]; ring

/-- `CardinalSpline.cardinalCubic x` vanishes for `x < -2`. -/
theorem cardinalCubic_of_lt_neg_two {x : ℝ} (hx : x < -2) : cardinalCubic x = 0 := by
  rw [cardinalCubic_piecewise, ite_eq_left hx]

/-- `CardinalSpline.cardinalCubic x` equals `(x + 2) ^ 3 / 6` on `[-2, -1)`. -/
theorem cardinalCubic_of_Ico_neg_two {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x < -1) :
    cardinalCubic x = (x + 2) ^ 3 / 6 := by
  rw [cardinalCubic_piecewise, ite_eq_right (not_lt.mpr hx1), ite_eq_left hx2]

/-- `CardinalSpline.cardinalCubic x` equals `(4 - 6 * x ^ 2 - 3 * x ^ 3) / 6` on `[-1, 0)`. -/
theorem cardinalCubic_of_Ico_neg_one {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x < 0) :
    cardinalCubic x = (4 - 6 * x ^ 2 - 3 * x ^ 3) / 6 := by
  rw [cardinalCubic_piecewise, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx1),
    ite_eq_left hx2]

/-- `CardinalSpline.cardinalCubic x` equals `(4 - 6 * x ^ 2 + 3 * x ^ 3) / 6` on `[0, 1)`. -/
theorem cardinalCubic_of_Ico_zero {x : ℝ} (hx1 : 0 ≤ x) (hx2 : x < 1) :
    cardinalCubic x = (4 - 6 * x ^ 2 + 3 * x ^ 3) / 6 := by
  rw [cardinalCubic_piecewise, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (not_lt.mpr hx1), ite_eq_left hx2]

/-- `CardinalSpline.cardinalCubic x` equals `(2 - x) ^ 3 / 6` on `[1, 2)`. -/
theorem cardinalCubic_of_Ico_one {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x < 2) :
    cardinalCubic x = (2 - x) ^ 3 / 6 := by
  rw [cardinalCubic_piecewise, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx1), ite_eq_left hx2]

/-- `CardinalSpline.cardinalCubic x` vanishes for `2 ≤ x`. -/
theorem cardinalCubic_of_two_le {x : ℝ} (hx : 2 ≤ x) : cardinalCubic x = 0 := by
  rw [cardinalCubic_piecewise, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx)]

/-- Radial closed form of `CardinalSpline.cardinalCubic x` in terms of `|x|`. -/
theorem cardinalCubic_eq_abs (x : ℝ) :
    cardinalCubic x =
      if |x| < 1 then (4 - 6 * |x| ^ 2 + 3 * |x| ^ 3) / 6
      else if |x| < 2 then (2 - |x|) ^ 3 / 6
      else 0 := by
  rcases lt_or_ge x (-2) with h1 | h1
  · have ha : 2 ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
    rw [cardinalCubic_of_lt_neg_two h1, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr ha)]
  · rcases lt_or_ge x (-1) with h2 | h2
    · rw [cardinalCubic_of_Ico_neg_two h1 h2]
      rcases eq_or_lt_of_le h1 with rfl | _
      · norm_num
      · have ha1 : ¬ |x| < 1 := by rw [abs_of_neg (by linarith)]; linarith
        have ha2 : |x| < 2 := by rw [abs_of_neg (by linarith)]; linarith
        rw [ite_eq_right ha1, ite_eq_left ha2, abs_of_neg (by linarith)]; ring
    · rcases lt_or_ge x 0 with h3 | h3
      · rw [cardinalCubic_of_Ico_neg_one h2 h3]
        rcases eq_or_lt_of_le h2 with rfl | _
        · norm_num
        · have ha1 : |x| < 1 := by rw [abs_of_neg h3]; linarith
          rw [ite_eq_left ha1, abs_of_neg h3]; ring
      · rcases lt_or_ge x 1 with h4 | h4
        · have ha1 : |x| < 1 := by rw [abs_of_nonneg h3]; exact h4
          rw [cardinalCubic_of_Ico_zero h3 h4, ite_eq_left ha1, abs_of_nonneg h3]
        · rcases lt_or_ge x 2 with h5 | h5
          · have ha1 : ¬ |x| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
            have ha2 : |x| < 2 := by rw [abs_of_nonneg (by linarith)]; exact h5
            rw [cardinalCubic_of_Ico_one h4 h5, ite_eq_right ha1, ite_eq_left ha2,
              abs_of_nonneg (by linarith)]
          · have ha2 : 2 ≤ |x| := by rw [abs_of_nonneg (by linarith)]; exact h5
            rw [cardinalCubic_of_two_le h5, ite_eq_right (by linarith),
              ite_eq_right (not_lt.mpr ha2)]

/-- `CardinalSpline.cardinalCubic` vanishes whenever `2 ≤ |x|`. -/
theorem cardinalCubic_eq_zero_of_abs_ge_two {x : ℝ} (hx : 2 ≤ |x|) : cardinalCubic x = 0 := by
  rw [cardinalCubic_eq_abs, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx)]

/-- Evenness of `CardinalSpline.cardinalCubic`: `cardinalCubic (-x) = cardinalCubic x`. -/
theorem cardinalCubic_neg (x : ℝ) : cardinalCubic (-x) = cardinalCubic x := by
  rw [cardinalCubic_eq_abs, cardinalCubic_eq_abs, abs_neg]

/-- `CardinalSpline.cardinalCubic x` vanishes for `x ≤ -2`. -/
theorem cardinalCubic_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : cardinalCubic x = 0 := by
  rw [← cardinalCubic_neg]; exact cardinalCubic_of_two_le (by linarith)

/-- `CardinalSpline.cardinalCubic` has compact support (contained in `[-2, 2]`). -/
theorem hasCompactSupport_cardinalCubic : HasCompactSupport cardinalCubic := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun x hx ↦ ?_
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact hx (cardinalCubic_of_lt_neg_two hlt)
  · exact hx (cardinalCubic_of_two_le hgt.le)

/-- Nodal value `cardinalCubic 0 = 2 / 3`. -/
@[simp]
theorem cardinalCubic_zero : cardinalCubic 0 = 2 / 3 := by
  rw [cardinalCubic_of_Ico_zero le_rfl zero_lt_one]; norm_num

/-- Nodal value `cardinalCubic 1 = 1 / 6`. -/
@[simp]
theorem cardinalCubic_one : cardinalCubic 1 = 1 / 6 := by
  rw [cardinalCubic_of_Ico_one le_rfl one_lt_two]; norm_num

/-- Nodal value `cardinalCubic (-1) = 1 / 6`. -/
@[simp]
theorem cardinalCubic_neg_one : cardinalCubic (-1) = 1 / 6 := by
  rw [cardinalCubic_neg, cardinalCubic_one]

/-- Nodal value `cardinalCubic 2 = 0`. -/
@[simp]
theorem cardinalCubic_two : cardinalCubic 2 = 0 :=
  cardinalCubic_of_two_le le_rfl

/-- Nodal value `cardinalCubic (-2) = 0`. -/
@[simp]
theorem cardinalCubic_neg_two : cardinalCubic (-2) = 0 := by
  rw [cardinalCubic_neg, cardinalCubic_two]

/-- Global nonnegativity of `CardinalSpline.cardinalCubic`. -/
theorem cardinalCubic_nonneg (x : ℝ) : 0 ≤ cardinalCubic x :=
  BSpline.basis_nonneg (fun _ _ h ↦ Nat.cast_le.mpr h) 3 0 (x + 2)

/-- Strict positivity of `CardinalSpline.cardinalCubic` on `(-2, 2)`. -/
theorem cardinalCubic_pos {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) : 0 < cardinalCubic x := by
  rw [cardinalCubic_eq_abs]
  have ha : |x| < 2 := abs_lt.mpr hx
  split_ifs with h1
  · have hpoly : 0 < 4 - 6 * |x| ^ 2 + 3 * |x| ^ 3 := by
      nlinarith [sq_nonneg (1 - |x|), abs_nonneg x]
    linarith
  · have hpos : 0 < 2 - |x| := sub_pos.mpr ha
    positivity

/-- Characterization of the strict positivity locus of `CardinalSpline.cardinalCubic`. -/
theorem cardinalCubic_pos_iff {x : ℝ} : 0 < cardinalCubic x ↔ x ∈ Set.Ioo (-2 : ℝ) 2 := by
  refine ⟨fun hpos ↦ ?_, cardinalCubic_pos⟩
  by_contra hnot
  have hge : 2 ≤ |x| := by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle | hge
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; exact hge
  linarith [cardinalCubic_eq_zero_of_abs_ge_two hge]

/-- **Schoenberg truncated-cube representation** globally on `ℝ`. -/
theorem cardinalCubic_eq_truncated_pow (x : ℝ) :
    cardinalCubic x =
      ((max 0 (x + 2)) ^ 3 - 4 * (max 0 (x + 1)) ^ 3 + 6 * (max 0 x) ^ 3 -
        4 * (max 0 (x - 1)) ^ 3 + (max 0 (x - 2)) ^ 3) / 6 := by
  rcases lt_or_ge x (-2) with h1 | h1
  · rw [cardinalCubic_of_lt_neg_two h1, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rcases lt_or_ge x (-1) with h2 | h2
    · rw [cardinalCubic_of_Ico_neg_two h1 h2, max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rcases lt_or_ge x 0 with h3 | h3
      · rw [cardinalCubic_of_Ico_neg_one h2 h3, max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith)]; ring
      · rcases lt_or_ge x 1 with h4 | h4
        · rw [cardinalCubic_of_Ico_zero h3 h4, max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith)]; ring
        · rcases lt_or_ge x 2 with h5 | h5
          · rw [cardinalCubic_of_Ico_one h4 h5, max_eq_right (by linarith),
              max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_left (by linarith)]; ring
          · rw [cardinalCubic_of_two_le h5, max_eq_right (by linarith),
              max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_right (by linarith)]; ring

private lemma hasDerivAt_posPart_pow (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ (n + 1)) (((n : ℝ) + 1) * (max 0 t) ^ n) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs ↦ by
        dsimp; rw [max_eq_left hs.le, zero_pow (Nat.succ_ne_zero n)])
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Filter.Tendsto (fun s : ℝ ↦ s ^ n) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa [zero_pow (by omega : n ≠ 0)] using
        ((continuous_pow n).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ0),
      self_mem_nhdsWithin] with s hs hne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [Real.dist_eq, sub_zero, smul_eq_mul, max_self, zero_pow (Nat.succ_ne_zero n), sub_zero,
      zero_add]
    rcases le_or_gt s 0 with hs0 | hs0
    · simpa [max_eq_left hs0] using hε
    · rw [max_eq_right hs0.le, pow_succ', ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
      simpa [Real.dist_eq] using hδ hne (by simpa [Real.dist_eq] using hs)
  · rw [max_eq_right ht.le]
    simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (n + 1) t).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs ↦ by dsimp; rw [max_eq_right hs.le])

private lemma contDiff_posCube : ContDiff ℝ 2 (fun t : ℝ ↦ (max 0 t) ^ 3) := by
  have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (max 0 t) ^ 2) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_posPart_pow 1 le_rfl t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t : ℝ ↦ (max 0 t) ^ 2) = fun t : ℝ ↦ 2 * max 0 t from
      funext fun t ↦ by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
        (hasDerivAt_posPart_pow 1 le_rfl t).deriv]
    exact contDiff_zero.mpr (continuous_const.mul (continuous_const.max continuous_id))
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPart_pow 2 (by decide) t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t : ℝ ↦ (max 0 t) ^ 3) = fun t : ℝ ↦ 3 * (max 0 t) ^ 2 from
    funext fun t ↦ by simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
      (hasDerivAt_posPart_pow 2 (by decide) t).deriv]
  exact contDiff_const.mul h1

/-- **Global $C^2$ regularity** of `CardinalSpline.cardinalCubic` on `ℝ`. -/
theorem contDiff_cardinalCubic : ContDiff ℝ 2 cardinalCubic := by
  rw [show cardinalCubic = fun x : ℝ ↦
      ((max 0 (x + 2)) ^ 3 - 4 * (max 0 (x + 1)) ^ 3 + 6 * (max 0 x) ^ 3 -
        4 * (max 0 (x - 1)) ^ 3 + (max 0 (x - 2)) ^ 3) / 6 from
    funext cardinalCubic_eq_truncated_pow]
  have hca : ∀ c : ℝ, ContDiff ℝ 2 (fun x : ℝ ↦ (max 0 (x + c)) ^ 3) := fun c ↦
    contDiff_posCube.comp (contDiff_id.add contDiff_const)
  have hcs : ∀ c : ℝ, ContDiff ℝ 2 (fun x : ℝ ↦ (max 0 (x - c)) ^ 3) := fun c ↦
    contDiff_posCube.comp (contDiff_id.sub contDiff_const)
  exact (((((hca 2).sub (contDiff_const.mul (hca 1))).add
    (contDiff_const.mul contDiff_posCube)).sub (contDiff_const.mul (hcs 1))).add
      (hcs 2)).div_const 6

/-- Continuity of `CardinalSpline.cardinalCubic` on `ℝ`. -/
@[fun_prop]
theorem continuous_cardinalCubic : Continuous cardinalCubic :=
  contDiff_cardinalCubic.continuous

/-- **Sharpness of $C^2$ regularity**: `cardinalCubic` fails to be `C^3` at `-2`. -/
theorem not_contDiffAt_cardinalCubic_three_neg_two : ¬ ContDiffAt ℝ 3 cardinalCubic (-2) := by
  intro hc
  have hd2 : DifferentiableAt ℝ (deriv (deriv cardinalCubic)) (-2) :=
    ((hc.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hloc : ∀ x ∈ Set.Iio (-1 : ℝ), cardinalCubic x = (max 0 (x + 2)) ^ 3 / 6 := fun x hx ↦ by
    have hlt : x < -1 := Set.mem_Iio.mp hx
    have hm1 : max 0 (x + 1) = 0 := max_eq_left (by linarith)
    have hm2 : max 0 x = 0 := max_eq_left (by linarith)
    have hm3 : max 0 (x - 1) = 0 := max_eq_left (by linarith)
    have hm4 : max 0 (x - 2) = 0 := max_eq_left (by linarith)
    rw [cardinalCubic_eq_truncated_pow, hm1, hm2, hm3, hm4]; ring
  have hderiv1 : ∀ᶠ x in nhds (-2 : ℝ), deriv cardinalCubic x = (max 0 (x + 2)) ^ 2 / 2 := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (-2 : ℝ) ∈ Set.Iio (-1))] with x hx
    rw [(Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hx) hloc).deriv_eq]
    have hp := ((hasDerivAt_posPart_pow 2 (by decide) (x + 2)).comp x
      ((hasDerivAt_id x).add_const 2)).div_const 6
    exact (hp.congr_deriv (by push_cast; ring)).deriv
  have hderiv2 : deriv (deriv cardinalCubic) =ᶠ[nhds (-2 : ℝ)] fun x ↦ max 0 (x + 2) := by
    filter_upwards [eventually_eventually_nhds.mpr hderiv1] with x hx
    rw [Filter.EventuallyEq.deriv_eq hx]
    have hs := ((hasDerivAt_posPart_pow 1 le_rfl (x + 2)).comp x
      ((hasDerivAt_id x).add_const 2)).div_const 2
    exact (hs.congr_deriv (by push_cast; ring)).deriv
  have hd_max : DifferentiableAt ℝ (fun x : ℝ ↦ max 0 (x + 2)) (-2) :=
    hd2.congr_of_eventuallyEq hderiv2.symm
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd_max.hasDerivAt
  have hpos : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (max 0 (-2 + t + 2) - max 0 (-2 + 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      simp [max_eq_right ht.le, inv_mul_cancel₀ ht.ne'])
  have hneg : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (max 0 (-2 + t + 2) - max 0 (-2 + 2)))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : t < 0) ↦ by
      simp [max_eq_left ht.le])
  linarith [tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)) hpos,
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)) hneg]

/-- Global non-$C^3$ witness for `CardinalSpline.cardinalCubic`. -/
theorem not_contDiff_cardinalCubic_three : ¬ ContDiff ℝ 3 cardinalCubic :=
  fun hc ↦ not_contDiffAt_cardinalCubic_three_neg_two hc.contDiffAt

private lemma cardinalCubic_eq_zero_of_notMem_Icc {n : ℤ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {i : ℤ} (hi : i ∉ Finset.Icc (n - 1) (n + 2)) :
    cardinalCubic ((n : ℝ) + t - (i : ℝ)) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hlt | hgt
  · have hi2 : (i : ℝ) ≤ (n : ℝ) - 2 := by exact_mod_cast (by omega : i ≤ n - 2)
    exact cardinalCubic_of_two_le (by linarith)
  · have hi2 : (n : ℝ) + 3 ≤ (i : ℝ) := by exact_mod_cast (by omega : n + 3 ≤ i)
    exact cardinalCubic_of_le_neg_two (by linarith)

private lemma sum_Icc_four {f : ℤ → ℝ} (n : ℤ) :
    ∑ i ∈ Finset.Icc (n - 1) (n + 2), f i = f (n - 1) + f n + f (n + 1) + f (n + 2) := by
  have h4 : Finset.Icc (n - 1) (n + 2) = {n - 1, n, n + 1, n + 2} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h4, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_pair (by omega)]
  ring

/-- **Global partition of unity**: `∑' i : ℤ, cardinalCubic (x - (i : ℝ)) = 1`. -/
theorem tsum_cardinalCubic (x : ℝ) : ∑' i : ℤ, cardinalCubic (x - (i : ℝ)) = 1 := by
  let n : ℤ := ⌊x⌋
  let t : ℝ := x - (n : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
  have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  rw [tsum_eq_sum (s := Finset.Icc (n - 1) (n + 2))]
  · rw [sum_Icc_four]
    have he1 : x - ((n - 1 : ℤ) : ℝ) = t + 1 := by push_cast; dsimp [t]; ring
    have he2 : x - (n : ℝ) = t := rfl
    have he3 : x - ((n + 1 : ℤ) : ℝ) = t - 1 := by push_cast; dsimp [t]; ring
    have he4 : x - ((n + 2 : ℤ) : ℝ) = t - 2 := by push_cast; dsimp [t]; ring
    rw [he1, he2, he3, he4, cardinalCubic_of_Ico_one (by linarith) (by linarith),
      cardinalCubic_of_Ico_zero ht0 ht1, cardinalCubic_of_Ico_neg_one (by linarith) (by linarith),
      cardinalCubic_of_Ico_neg_two (by linarith) (by linarith)]
    ring
  · intro i hi
    rw [show x - (i : ℝ) = (n : ℝ) + t - (i : ℝ) by dsimp [t]; ring]
    exact cardinalCubic_eq_zero_of_notMem_Icc ht0 ht1.le hi

/-- **Finite active-index truncation on `[a, b]`** (`a ≤ b` integers). -/
theorem shiftSeries1D_cardinalCubic_eq_sum_Icc {a b : ℤ} (c : ℤ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    shiftSeries1D cardinalCubic c x =
      ∑ i ∈ Finset.Icc (a - 1) (b + 1), c i * cardinalCubic (x - (i : ℝ)) := by
  rw [shiftSeries1D_apply, tsum_eq_sum (s := Finset.Icc (a - 1) (b + 1))]
  intro i hi
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hlt | hgt
  · have hi2 : (i : ℝ) ≤ (a : ℝ) - 2 := by exact_mod_cast (by omega : i ≤ a - 2)
    rw [cardinalCubic_of_two_le (by linarith [hx.1]), mul_zero]
  · have hi2 : (b : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast (by omega : b + 2 ≤ i)
    rw [cardinalCubic_of_le_neg_two (by linarith [hx.2]), mul_zero]

/-- **Finite active-index truncation on `[0, N]`** for `N : ℕ`. -/
theorem shiftSeries1D_cardinalCubic_eq_sum (N : ℕ) (c : ℤ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (N : ℝ)) :
    shiftSeries1D cardinalCubic c x =
      ∑ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1), c i * cardinalCubic (x - (i : ℝ)) := by
  simpa using shiftSeries1D_cardinalCubic_eq_sum_Icc (a := 0) (b := N) c (by simpa using hx)

/-- **Linear independence of integer shifts of `cardinalCubic`**. -/
theorem hasLinearlyIndependentShifts1D_cardinalCubic :
    HasLinearlyIndependentShifts1D cardinalCubic := by
  intro c hc; ext n; simp only [Pi.zero_apply]
  have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      c (n - 1) * ((1 - t) ^ 3 / 6) + c n * ((4 - 6 * t ^ 2 + 3 * t ^ 3) / 6) +
        c (n + 1) * ((4 - 6 * (t - 1) ^ 2 - 3 * (t - 1) ^ 3) / 6) +
        c (n + 2) * (t ^ 3 / 6) = 0 := fun t ht ↦ by
    have hsum := hc ((n : ℝ) + t)
    rw [shiftSeries1D_apply, tsum_eq_sum (s := Finset.Icc (n - 1) (n + 2))] at hsum
    · rw [sum_Icc_four] at hsum
      have he1 : (n : ℝ) + t - ((n - 1 : ℤ) : ℝ) = t + 1 := by push_cast; ring
      have he2 : (n : ℝ) + t - (n : ℝ) = t := by ring
      have he3 : (n : ℝ) + t - ((n + 1 : ℤ) : ℝ) = t - 1 := by push_cast; ring
      have he4 : (n : ℝ) + t - ((n + 2 : ℤ) : ℝ) = t - 2 := by push_cast; ring
      rw [he1, he2, he3, he4,
        cardinalCubic_of_Ico_one (by linarith [ht.1]) (by linarith [ht.2]),
        cardinalCubic_of_Ico_zero ht.1.le ht.2,
        cardinalCubic_of_Ico_neg_one (by linarith [ht.1]) (by linarith [ht.2]),
        cardinalCubic_of_Ico_neg_two (by linarith [ht.1]) (by linarith [ht.2])] at hsum
      have ht2 : (t - 2 + 2) ^ 3 / 6 = t ^ 3 / 6 := by ring
      have ht1 : (2 - (t + 1)) ^ 3 / 6 = (1 - t) ^ 3 / 6 := by ring
      rw [ht1, ht2] at hsum; linarith
    · intro i hi
      rw [cardinalCubic_eq_zero_of_notMem_Icc ht.1.le ht.2.le hi, mul_zero]
  have h1 := heq (1 / 5) (by norm_num); have h2 := heq (2 / 5) (by norm_num)
  have h3 := heq (3 / 5) (by norm_num); have h4 := heq (4 / 5) (by norm_num)
  norm_num at h1 h2 h3 h4; linarith

/-- **Model equivalence for cardinal cubic splines**. -/
theorem satisfiesFunModel1D_shiftSeries1D_cardinalCubic_iff (K : Finset ℤ) (p : ℤ → ℝ)
    (c : ℤ → ℝ) :
    SatisfiesFunModel1D K p (shiftSeries1D cardinalCubic c) ↔ SatisfiesSeqModel K p c :=
  ⟨satisfiesSeqModel_of_satisfiesFunModel1D hasCompactSupport_cardinalCubic
      hasLinearlyIndependentShifts1D_cardinalCubic,
    satisfiesFunModel1D_shiftSeries1D hasCompactSupport_cardinalCubic⟩

end CardinalCubic

/-! ### 4. Centered Cardinal Bicubic B-Spline and Witnesses -/

section CardinalBicubic

/-- Centered tensor-product cardinal bicubic B-spline `cardinalBicubic (x, y) = B(x) B(y)`. -/
noncomputable def cardinalBicubic (p : ℝ × ℝ) : ℝ :=
  cardinalCubic p.1 * cardinalCubic p.2

/-- Definitional formula for `CardinalSpline.cardinalBicubic`. -/
theorem cardinalBicubic_def (p : ℝ × ℝ) :
    cardinalBicubic p = cardinalCubic p.1 * cardinalCubic p.2 := rfl

/-- Global nonnegativity of `CardinalSpline.cardinalBicubic`. -/
theorem cardinalBicubic_nonneg (p : ℝ × ℝ) : 0 ≤ cardinalBicubic p :=
  mul_nonneg (cardinalCubic_nonneg p.1) (cardinalCubic_nonneg p.2)

/-- `CardinalSpline.cardinalBicubic` has compact support contained in `[-2, 2] × [-2, 2]`. -/
theorem hasCompactSupport_cardinalBicubic : HasCompactSupport cardinalBicubic := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))
    fun p hp ↦ ?_
  rw [Function.mem_support, cardinalBicubic_def, mul_ne_zero_iff] at hp
  exact Set.mk_mem_prod
    (Set.Ioo_subset_Icc_self (cardinalCubic_pos_iff.mp
      (lt_of_le_of_ne (cardinalCubic_nonneg p.1) hp.1.symm)))
    (Set.Ioo_subset_Icc_self (cardinalCubic_pos_iff.mp
      (lt_of_le_of_ne (cardinalCubic_nonneg p.2) hp.2.symm)))

/-- **Global $C^2$ regularity (2D)** of `CardinalSpline.cardinalBicubic`. -/
theorem contDiff_cardinalBicubic : ContDiff ℝ 2 cardinalBicubic := by
  rw [show cardinalBicubic = fun p : ℝ × ℝ ↦ cardinalCubic p.1 * cardinalCubic p.2 from
    funext cardinalBicubic_def]
  exact (contDiff_cardinalCubic.comp contDiff_fst).mul (contDiff_cardinalCubic.comp contDiff_snd)

/-- Continuity of `CardinalSpline.cardinalBicubic` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_cardinalBicubic : Continuous cardinalBicubic :=
  contDiff_cardinalBicubic.continuous

/-- **Global 2D partition of unity** for `CardinalSpline.cardinalBicubic`. -/
theorem tsum_cardinalBicubic (p : ℝ × ℝ) :
    ∑' ij : ℤ × ℤ, cardinalBicubic (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ)) = 1 := by
  have h1 : shiftSeries2D cardinalBicubic (fun _ ↦ 1) p = 1 := by
    rw [show cardinalBicubic = fun q : ℝ × ℝ ↦ cardinalCubic q.1 * cardinalCubic q.2 from
      funext cardinalBicubic_def,
      shiftSeries2D_mul hasCompactSupport_cardinalCubic hasCompactSupport_cardinalCubic]
    simp [shiftSeries1D_apply, tsum_cardinalCubic]
  simpa [shiftSeries2D_apply] using h1

private lemma cardinalCubic_sub_eq_zero_of_notMem_Icc {N : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (N : ℝ)) {i : ℤ} (hi : i ∉ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1)) :
    cardinalCubic (x - (i : ℝ)) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hlt | hgt
  · have hi2 : (i : ℝ) ≤ -2 := by exact_mod_cast (by omega : i ≤ -2)
    exact cardinalCubic_of_two_le (by linarith [hx.1])
  · have hi2 : (N : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast (by omega : (N : ℤ) + 2 ≤ i)
    exact cardinalCubic_of_le_neg_two (by linarith [hx.2])

/-- **Finite active-index truncation on `[0, N] × [0, M]`** for bicubic cardinal series. -/
theorem shiftSeries2D_cardinalBicubic_eq_sum_rect (N M : ℕ) (c : ℤ × ℤ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (M : ℝ)) :
    shiftSeries2D cardinalBicubic c p =
      ∑ ij ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) ×ˢ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1),
        c ij * cardinalBicubic (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ)) := by
  rw [shiftSeries2D_apply,
    tsum_eq_sum (s := Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) ×ˢ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1))]
  intro ij hij
  rw [Finset.mem_product] at hij; rw [Set.mem_prod] at hp
  by_cases h1 : ij.1 ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1)
  · have h2 : ij.2 ∉ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1) := fun h2 ↦ hij ⟨h1, h2⟩
    rw [cardinalBicubic_def, cardinalCubic_sub_eq_zero_of_notMem_Icc hp.2 h2, mul_zero, mul_zero]
  · rw [cardinalBicubic_def, cardinalCubic_sub_eq_zero_of_notMem_Icc hp.1 h1, zero_mul, mul_zero]

/-- **Finite active-index truncation on `[0, N]²`** for bicubic cardinal series. -/
theorem shiftSeries2D_cardinalBicubic_eq_sum (N : ℕ) (c : ℤ × ℤ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Icc (0 : ℝ) (N : ℝ)) :
    shiftSeries2D cardinalBicubic c p =
      ∑ ij ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) ×ˢ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
        c ij * cardinalBicubic (p.1 - (ij.1 : ℝ), p.2 - (ij.2 : ℝ)) :=
  shiftSeries2D_cardinalBicubic_eq_sum_rect N N c hp

/-- **Linear independence of `ℤ × ℤ`-shifts of `cardinalBicubic`**. -/
theorem hasLinearlyIndependentShifts2D_cardinalBicubic :
    HasLinearlyIndependentShifts2D cardinalBicubic := by
  rw [show cardinalBicubic = fun p : ℝ × ℝ ↦ cardinalCubic p.1 * cardinalCubic p.2 from
    funext cardinalBicubic_def]
  exact hasLinearlyIndependentShifts2D_mul hasCompactSupport_cardinalCubic
    hasCompactSupport_cardinalCubic hasLinearlyIndependentShifts1D_cardinalCubic
    hasLinearlyIndependentShifts1D_cardinalCubic

/-- **Model equivalence for cardinal bicubic splines**. -/
theorem satisfiesFunModel2D_shiftSeries2D_cardinalBicubic_iff (K : Finset (ℤ × ℤ))
    (p : ℤ × ℤ → ℝ) (c : ℤ × ℤ → ℝ) :
    SatisfiesFunModel2D K p (shiftSeries2D cardinalBicubic c) ↔ SatisfiesSeqModel K p c :=
  ⟨satisfiesSeqModel_of_satisfiesFunModel2D hasCompactSupport_cardinalBicubic
      hasLinearlyIndependentShifts2D_cardinalBicubic,
    satisfiesFunModel2D_shiftSeries2D hasCompactSupport_cardinalBicubic⟩

/-- **1D discrete-harmonic cardinal cubic witness** (`c i = i` under `{−1, 0, 1}`). -/
theorem exists_cardinalCubic_discrete_harmonic_witness :
    let K : Finset ℤ := {-1, 0, 1}
    let p : ℤ → ℝ := fun k ↦ if k = 0 then -2 else 1
    let c : ℤ → ℝ := fun i ↦ (i : ℝ)
    c ≠ 0 ∧ ContDiff ℝ 2 (shiftSeries1D cardinalCubic c) ∧
      SatisfiesSeqModel K p c ∧ SatisfiesFunModel1D K p (shiftSeries1D cardinalCubic c) := by
  intro K p c
  have hc_ne : c ≠ 0 := fun h ↦ by simpa [c] using congrFun h 1
  have hseq : SatisfiesSeqModel K p c := fun g ↦ by
    have hK : K = {-1, 0, 1} := rfl
    rw [hK, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    dsimp [p, c]; push_cast; ring
  have hsmooth : ContDiff ℝ 2 (shiftSeries1D cardinalCubic c) := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let a : ℤ := ⌊x₀⌋ - 1
    let b : ℤ := ⌊x₀⌋ + 2
    have hmem : x₀ ∈ Set.Ioo (a : ℝ) (b : ℝ) := ⟨by
      have : (a : ℝ) = (⌊x₀⌋ : ℝ) - 1 := by dsimp [a]; push_cast; ring
      linarith [Int.floor_le x₀], by
      have : (b : ℝ) = (⌊x₀⌋ : ℝ) + 2 := by dsimp [b]; push_cast; ring
      linarith [Int.lt_floor_add_one x₀]⟩
    have hloc : shiftSeries1D cardinalCubic c =ᶠ[nhds x₀]
        fun x ↦ ∑ i ∈ Finset.Icc (a - 1) (b + 1), c i * cardinalCubic (x - (i : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
      exact shiftSeries1D_cardinalCubic_eq_sum_Icc c (Set.Ioo_subset_Icc_self hx)
    refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
    exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
      (contDiff_cardinalCubic.contDiffAt.comp x₀ (contDiffAt_id.sub contDiffAt_const))
  exact ⟨hc_ne, hsmooth, hseq, (satisfiesFunModel1D_shiftSeries1D_cardinalCubic_iff K p c).mpr hseq⟩

/-- **2D discrete-harmonic cardinal bicubic witness** (`c (i, j) = i² - j²` under the 5-point
discrete Laplacian stencil). -/
theorem exists_cardinalBicubic_discrete_harmonic_witness :
    let K : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
    let p : ℤ × ℤ → ℝ := fun k ↦ if k = (0, 0) then -4 else 1
    let c : ℤ × ℤ → ℝ := fun ij ↦ (ij.1 : ℝ) ^ 2 - (ij.2 : ℝ) ^ 2
    c ≠ 0 ∧ SatisfiesSeqModel K p c ∧
      SatisfiesFunModel2D K p (shiftSeries2D cardinalBicubic c) := by
  intro K p c
  have hc_ne : c ≠ 0 := fun h ↦ by simpa [c] using congrFun h (1, 0)
  have hseq : SatisfiesSeqModel K p c := fun g ↦ by
    have hK : K = {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)} := rfl
    rw [hK, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    dsimp [p, c]; push_cast; ring
  exact ⟨hc_ne, hseq, (satisfiesFunModel2D_shiftSeries2D_cardinalBicubic_iff K p c).mpr hseq⟩

end CardinalBicubic

end CardinalSpline
