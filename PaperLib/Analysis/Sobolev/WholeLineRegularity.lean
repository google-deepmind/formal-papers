/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Whole-Line Regularity, Improper Integration by Parts, and Stampacchia Positivity

This module develops classical one-dimensional real-line tools in `MeasureTheory`:

1. **Whole-line uniform supremum norm (`realSupNorm`)**: `sSup (Set.range fun x ↦ |f x|)` with
   explicit `BddAbove` guards, algebraic inequalities, compact-support boundedness, and the
   unbounded totalized-default sharpness witness `realSupNorm id = 0`.
2. **Bounded third-order jet space (`MemW3InftyReal`)**: `C^3_b(ℝ)` membership, derivative bounds
   and Lipschitz regularity of `iteratedDeriv 2 f`, algebraic closure, compact-support embedding,
   and `[Nontrivial]` witnesses (`Real.sin`, `id`, and `fun x ↦ Real.sin (x ^ 2)`).
3. **Whole-line improper integration by parts**: first- and second-order integration-by-parts
   identities on `(ℝ, volume)` built on `MeasureTheory.integral_of_hasDerivAt_of_tendsto`.
4. **Stampacchia negative-part integration by parts**: `negPartFun g v = max (-g v) 0`, the exact
   first-order identity `∫ v, negPartFun g v * deriv g v = 0`, the second-order Stampacchia
   positivity inequality `0 ≤ ∫ v, negPartFun g v * iteratedDeriv 2 g v` via `C¹` regularization
   `ψ_ε(y) = (-y)^2 / (-y + ε)` on `{y < 0}`, and the boundary-decay sharpness counterexample
   `g(v) = -√(1 + v^2)` with integral `-π < 0`.
5. **Whole-line `L²` Cauchy–Schwarz and `eLpNorm` bridge**: identification of `∫ v, u v ^ 2` with
   `(eLpNorm u 2 volume).toReal ^ 2`, product integrability, Cauchy–Schwarz with square roots, and
   `L²` convergence equivalence.

## Main declarations

* `MeasureTheory.realSupNorm`, `MeasureTheory.realSupNorm_def`, `MeasureTheory.realSupNorm_nonneg`,
  `MeasureTheory.abs_le_realSupNorm`, `MeasureTheory.realSupNorm_le`,
  `MeasureTheory.realSupNorm_le_iff`, `MeasureTheory.realSupNorm_const_mul`,
  `MeasureTheory.realSupNorm_add_le`, `MeasureTheory.realSupNorm_mul_le`,
  `MeasureTheory.bddAbove_range_abs_of_continuous_hasCompactSupport`,
  `MeasureTheory.realSupNorm_eq_zero_of_unbounded`, `MeasureTheory.realSupNorm_id_eq_zero`.
* `MeasureTheory.MemW3InftyReal`, `MeasureTheory.memW3InftyReal_def`,
  `MeasureTheory.memW3InftyReal_iff`,
  `MeasureTheory.MemW3InftyReal.lipschitzWith_iteratedDeriv_two`,
  `MeasureTheory.memW3InftyReal_of_hasCompactSupport`, `MeasureTheory.memW3InftyReal_sin`,
  `MeasureTheory.not_memW3InftyReal_id`, `MeasureTheory.not_memW3InftyReal_sin_sq`.
* `MeasureTheory.integral_deriv_eq_zero_of_tendsto_zero`,
  `MeasureTheory.integral_mul_deriv_eq_neg_integral_deriv_mul`,
  `MeasureTheory.integral_self_mul_deriv_eq_zero`,
  `MeasureTheory.integral_mul_iteratedDeriv_two_eq_neg_integral_deriv_mul_deriv`,
  `MeasureTheory.integral_self_mul_iteratedDeriv_two_eq_neg_integral_deriv_sq`,
  `MeasureTheory.integral_self_mul_iteratedDeriv_two_nonpos`,
  `MeasureTheory.integral_mul_iteratedDeriv_two_eq_integral_iteratedDeriv_two_mul`.
* `MeasureTheory.negPartFun`, `MeasureTheory.hasDerivAt_negPartFun_sq_half`,
  `MeasureTheory.integral_negPartFun_mul_deriv_eq_zero`,
  `MeasureTheory.integral_negPartFun_mul_iteratedDeriv_two_nonneg`,
  `MeasureTheory.integral_negPartFun_mul_iteratedDeriv_two_negSqrtOneAddSq`.
* `MeasureTheory.integral_sq_eq_sq_toReal_eLpNorm`, `MeasureTheory.integrable_mul_of_memLp_two`,
  `MeasureTheory.abs_integral_mul_le_sqrt_integral_sq`,
  `MeasureTheory.tendsto_eLpNorm_two_iff_tendsto_integral_sq`.

## References

* Jing An, Christopher Henderson, Lenya Ryzhik, *Pushed, pulled and pushmi-pullyu fronts of the
  Burgers-FKPP equation*, arXiv:2108.07861 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

/-! ### Section 1: Uniform supremum norm on `ℝ` -/

section RealSupNorm

/-- Uniform supremum norm `sup_{x ∈ ℝ} |f x|` on `ℝ → ℝ`, taking the default value `0` when
`|f|` is unbounded above. -/
def realSupNorm (f : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |f x|)

/-- Definitional unfolding of `realSupNorm`. -/
theorem realSupNorm_def (f : ℝ → ℝ) :
    realSupNorm f = sSup (Set.range fun x ↦ |f x|) := rfl

/-- The uniform supremum norm `realSupNorm f` is always non-negative. -/
theorem realSupNorm_nonneg (f : ℝ → ℝ) : 0 ≤ realSupNorm f :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _

/-- Any pointwise bound `∀ x, |f x| ≤ C` witnesses `BddAbove` for the range of `|f|`. -/
theorem bddAbove_range_abs_of_forall_le {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    BddAbove (Set.range fun x ↦ |f x|) := ⟨C, fun _ ⟨x, hx⟩ ↦ hx ▸ hC x⟩

/-- Pointwise bound `|f x| ≤ realSupNorm f` under `BddAbove`. -/
theorem abs_le_realSupNorm {f : ℝ → ℝ} (hf : BddAbove (Set.range fun x ↦ |f x|)) (x : ℝ) :
    |f x| ≤ realSupNorm f := le_csSup hf ⟨x, rfl⟩

/-- Upper bound `realSupNorm f ≤ C` from a pointwise bound `∀ x, |f x| ≤ C`. -/
theorem realSupNorm_le {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    realSupNorm f ≤ C := csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hC x

/-- Characterization of `realSupNorm f ≤ C` as a uniform pointwise bound under `BddAbove`. -/
theorem realSupNorm_le_iff {f : ℝ → ℝ} (hf : BddAbove (Set.range fun x ↦ |f x|)) {C : ℝ} :
    realSupNorm f ≤ C ↔ ∀ x, |f x| ≤ C :=
  ⟨fun h x ↦ (abs_le_realSupNorm hf x).trans h, realSupNorm_le⟩

/-- The uniform supremum norm of the zero function is `0`. -/
@[simp]
theorem realSupNorm_zero : realSupNorm (0 : ℝ → ℝ) = 0 :=
  le_antisymm (realSupNorm_le fun _ ↦ by simp) (realSupNorm_nonneg _)

/-- The uniform supremum norm of a constant function `fun _ ↦ c` is `|c|`. -/
@[simp]
theorem realSupNorm_const (c : ℝ) : realSupNorm (fun _ ↦ c) = |c| :=
  le_antisymm (realSupNorm_le fun _ ↦ le_rfl)
    (abs_le_realSupNorm (bddAbove_range_abs_of_forall_le fun _ ↦ le_rfl) 0)

/-- Negation preserves `realSupNorm`. -/
@[simp]
theorem realSupNorm_neg (f : ℝ → ℝ) : realSupNorm (-f) = realSupNorm f := by simp [realSupNorm_def]

/-- Positive homogeneity `realSupNorm (c * f) = |c| * realSupNorm f` under `BddAbove`. -/
theorem realSupNorm_const_mul {f : ℝ → ℝ} (hf : BddAbove (Set.range fun x ↦ |f x|)) (c : ℝ) :
    realSupNorm (fun x ↦ c * f x) = |c| * realSupNorm f := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcf : BddAbove (Set.range fun x ↦ |c * f x|) :=
      bddAbove_range_abs_of_forall_le fun x ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_realSupNorm hf x) (abs_nonneg c)
    refine le_antisymm (realSupNorm_le fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_realSupNorm hf x) (abs_nonneg c)) ?_
    have hcpos : 0 < |c| := abs_pos.mpr hc
    rw [← le_div_iff₀' hcpos]
    refine realSupNorm_le fun x ↦ ?_
    rw [le_div_iff₀' hcpos, ← abs_mul]
    exact abs_le_realSupNorm hcf x

/-- Triangle inequality for `realSupNorm` under `BddAbove` guards. -/
theorem realSupNorm_add_le {f g : ℝ → ℝ} (hf : BddAbove (Set.range fun x ↦ |f x|))
    (hg : BddAbove (Set.range fun x ↦ |g x|)) :
    realSupNorm (f + g) ≤ realSupNorm f + realSupNorm g :=
  realSupNorm_le fun x ↦
    (abs_add_le (f x) (g x)).trans (add_le_add (abs_le_realSupNorm hf x) (abs_le_realSupNorm hg x))

/-- Submultiplicativity for `realSupNorm` under `BddAbove` guards. -/
theorem realSupNorm_mul_le {f g : ℝ → ℝ} (hf : BddAbove (Set.range fun x ↦ |f x|))
    (hg : BddAbove (Set.range fun x ↦ |g x|)) :
    realSupNorm (f * g) ≤ realSupNorm f * realSupNorm g :=
  realSupNorm_le fun x ↦ by
    simpa [abs_mul] using mul_le_mul (abs_le_realSupNorm hf x) (abs_le_realSupNorm hg x)
      (abs_nonneg _) (realSupNorm_nonneg f)

/-- A continuous compactly supported function on `ℝ` has bounded absolute range. -/
theorem bddAbove_range_abs_of_continuous_hasCompactSupport {f : ℝ → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) : BddAbove (Set.range fun x ↦ |f x|) :=
  hf.abs.bddAbove_range_of_hasCompactSupport hcs.abs

/-- When `|f|` is unbounded above, the totalized supremum `realSupNorm f` evaluates to `0`. -/
theorem realSupNorm_eq_zero_of_unbounded {f : ℝ → ℝ}
    (hf : ¬ BddAbove (Set.range fun x ↦ |f x|)) : realSupNorm f = 0 :=
  Real.sSup_of_not_bddAbove hf

/-- Sharpness witness for the totalized `sSup` default: `realSupNorm id = 0` because `|id|` is
unbounded above on `ℝ`. -/
theorem realSupNorm_id_eq_zero : realSupNorm id = 0 := by
  refine realSupNorm_eq_zero_of_unbounded ?_
  rintro ⟨C, hC⟩
  have hlt : C < |max C 0 + 1| := by
    rw [abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  exact not_le_of_gt hlt (hC ⟨max C 0 + 1, rfl⟩)

end RealSupNorm

/-! ### Section 2: Classical bounded third-order jet space `MemW3InftyReal` -/

section MemW3InftyReal

/-- Classical whole-line bounded third-order jet space $C^3_b(\mathbb{R})$: functions
$f \in C^3(\mathbb{R})$ whose values and derivatives up to order $3$ are uniformly bounded on
$\mathbb{R}$. -/
def MemW3InftyReal (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧
    BddAbove (Set.range fun x ↦ |f x|) ∧
    BddAbove (Set.range fun x ↦ |deriv f x|) ∧
    BddAbove (Set.range fun x ↦ |iteratedDeriv 2 f x|) ∧
    BddAbove (Set.range fun x ↦ |iteratedDeriv 3 f x|)

/-- Definitional unfolding of `MemW3InftyReal`. -/
theorem memW3InftyReal_def (f : ℝ → ℝ) :
    MemW3InftyReal f ↔
      ContDiff ℝ 3 f ∧
        BddAbove (Set.range fun x ↦ |f x|) ∧
        BddAbove (Set.range fun x ↦ |deriv f x|) ∧
        BddAbove (Set.range fun x ↦ |iteratedDeriv 2 f x|) ∧
        BddAbove (Set.range fun x ↦ |iteratedDeriv 3 f x|) :=
  Iff.rfl

/-- Explicit existential characterization of `MemW3InftyReal`. -/
theorem memW3InftyReal_iff {f : ℝ → ℝ} :
    MemW3InftyReal f ↔
      ContDiff ℝ 3 f ∧
        (∃ C0, ∀ x, |f x| ≤ C0) ∧
        (∃ C1, ∀ x, |deriv f x| ≤ C1) ∧
        (∃ C2, ∀ x, |iteratedDeriv 2 f x| ≤ C2) ∧
        (∃ C3, ∀ x, |iteratedDeriv 3 f x| ≤ C3) := by
  simp only [memW3InftyReal_def, bddAbove_def, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

namespace MemW3InftyReal

/-- Third-order smoothness projection from `MemW3InftyReal`. -/
theorem contDiff {f : ℝ → ℝ} (hf : MemW3InftyReal f) : ContDiff ℝ 3 f := hf.1

/-- Second-order smoothness projection from `MemW3InftyReal`. -/
theorem contDiff_two {f : ℝ → ℝ} (hf : MemW3InftyReal f) : ContDiff ℝ 2 f :=
  hf.1.of_le (by norm_num)

/-- First-order smoothness projection from `MemW3InftyReal`. -/
theorem contDiff_one {f : ℝ → ℝ} (hf : MemW3InftyReal f) : ContDiff ℝ 1 f :=
  hf.1.of_le (by norm_num)

/-- Boundedness of `|f|` for `f ∈ C^3_b(ℝ)`. -/
theorem bddAbove_abs {f : ℝ → ℝ} (hf : MemW3InftyReal f) :
    BddAbove (Set.range fun x ↦ |f x|) := hf.2.1

/-- Boundedness of `|deriv f|` for `f ∈ C^3_b(ℝ)`. -/
theorem bddAbove_abs_deriv {f : ℝ → ℝ} (hf : MemW3InftyReal f) :
    BddAbove (Set.range fun x ↦ |deriv f x|) := hf.2.2.1

/-- Boundedness of `|iteratedDeriv 2 f|` for `f ∈ C^3_b(ℝ)`. -/
theorem bddAbove_abs_iteratedDeriv_two {f : ℝ → ℝ} (hf : MemW3InftyReal f) :
    BddAbove (Set.range fun x ↦ |iteratedDeriv 2 f x|) := hf.2.2.2.1

/-- Boundedness of `|iteratedDeriv 3 f|` for `f ∈ C^3_b(ℝ)`. -/
theorem bddAbove_abs_iteratedDeriv_three {f : ℝ → ℝ} (hf : MemW3InftyReal f) :
    BddAbove (Set.range fun x ↦ |iteratedDeriv 3 f x|) := hf.2.2.2.2

/-- Pointwise bound `|f x| ≤ realSupNorm f` for `f ∈ C^3_b(ℝ)`. -/
theorem abs_le_realSupNorm {f : ℝ → ℝ} (hf : MemW3InftyReal f) (x : ℝ) :
    |f x| ≤ realSupNorm f := MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs x

/-- Pointwise bound `|deriv f x| ≤ realSupNorm (deriv f)` for `f ∈ C^3_b(ℝ)`. -/
theorem abs_deriv_le_realSupNorm {f : ℝ → ℝ} (hf : MemW3InftyReal f) (x : ℝ) :
    |deriv f x| ≤ realSupNorm (deriv f) := MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs_deriv x

/-- Pointwise bound on `|iteratedDeriv 2 f x|` for `f ∈ C^3_b(ℝ)`. -/
theorem abs_iteratedDeriv_two_le_realSupNorm {f : ℝ → ℝ} (hf : MemW3InftyReal f) (x : ℝ) :
    |iteratedDeriv 2 f x| ≤ realSupNorm (iteratedDeriv 2 f) :=
  MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs_iteratedDeriv_two x

/-- Pointwise bound on `|iteratedDeriv 3 f x|` for `f ∈ C^3_b(ℝ)`. -/
theorem abs_iteratedDeriv_three_le_realSupNorm {f : ℝ → ℝ} (hf : MemW3InftyReal f) (x : ℝ) :
    |iteratedDeriv 3 f x| ≤ realSupNorm (iteratedDeriv 3 f) :=
  MeasureTheory.abs_le_realSupNorm hf.bddAbove_abs_iteratedDeriv_three x

/-- Global Lipschitz bound on `iteratedDeriv 2 f` for `f ∈ C^3_b(ℝ)`, with constant
`realSupNorm (iteratedDeriv 3 f)`. -/
theorem lipschitzWith_iteratedDeriv_two {f : ℝ → ℝ} (hf : MemW3InftyReal f) :
    LipschitzWith ⟨realSupNorm (iteratedDeriv 3 f), realSupNorm_nonneg _⟩
      (iteratedDeriv 2 f) := by
  refine lipschitzWith_of_nnNorm_deriv_le (hf.contDiff.differentiable_iteratedDeriv' 2) fun x ↦ ?_
  rw [← iteratedDeriv_succ]
  change (‖iteratedDeriv 3 f x‖₊ : ℝ) ≤ realSupNorm (iteratedDeriv 3 f)
  rw [coe_nnNorm, Real.norm_eq_abs]
  exact hf.abs_iteratedDeriv_three_le_realSupNorm x

/-- Pointwise increment bound on `iteratedDeriv 2 f` for `f ∈ C^3_b(ℝ)`. -/
theorem abs_iteratedDeriv_two_sub_le {f : ℝ → ℝ} (hf : MemW3InftyReal f) (x y : ℝ) :
    |iteratedDeriv 2 f x - iteratedDeriv 2 f y| ≤
      realSupNorm (iteratedDeriv 3 f) * |x - y| := by
  have h := hf.lipschitzWith_iteratedDeriv_two.dist_le_mul x y
  rw [Real.dist_eq] at h
  exact h

end MemW3InftyReal

/-- Every constant function belongs to `C^3_b(ℝ)`. -/
theorem memW3InftyReal_const (c : ℝ) : MemW3InftyReal (fun _ ↦ c) :=
  memW3InftyReal_iff.mpr ⟨contDiff_const, ⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ by simp⟩,
    ⟨0, fun _ ↦ by simp [iteratedDeriv_const]⟩, ⟨0, fun _ ↦ by simp [iteratedDeriv_const]⟩⟩

/-- The zero function belongs to `C^3_b(ℝ)`. -/
theorem memW3InftyReal_zero : MemW3InftyReal (0 : ℝ → ℝ) := memW3InftyReal_const 0

/-- Closure of `C^3_b(ℝ)` under negation. -/
theorem MemW3InftyReal.neg {f : ℝ → ℝ} (hf : MemW3InftyReal f) : MemW3InftyReal (-f) :=
  memW3InftyReal_iff.mpr ⟨hf.contDiff.neg,
    ⟨realSupNorm f, fun x ↦ by simpa using hf.abs_le_realSupNorm x⟩,
    ⟨realSupNorm (deriv f), fun x ↦ by simpa [deriv.neg'] using hf.abs_deriv_le_realSupNorm x⟩,
    ⟨realSupNorm (iteratedDeriv 2 f), fun x ↦ by
      simpa using hf.abs_iteratedDeriv_two_le_realSupNorm x⟩,
    ⟨realSupNorm (iteratedDeriv 3 f), fun x ↦ by
      simpa using hf.abs_iteratedDeriv_three_le_realSupNorm x⟩⟩

/-- Closure of `C^3_b(ℝ)` under pointwise addition. -/
theorem MemW3InftyReal.add {f g : ℝ → ℝ} (hf : MemW3InftyReal f) (hg : MemW3InftyReal g) :
    MemW3InftyReal (f + g) := by
  have hf1 : Differentiable ℝ f := hf.contDiff_one.differentiable one_ne_zero
  have hg1 : Differentiable ℝ g := hg.contDiff_one.differentiable one_ne_zero
  refine memW3InftyReal_iff.mpr ⟨hf.contDiff.add hg.contDiff,
    ⟨realSupNorm f + realSupNorm g, fun x ↦
      (abs_add_le _ _).trans (add_le_add (hf.abs_le_realSupNorm x) (hg.abs_le_realSupNorm x))⟩,
    ⟨realSupNorm (deriv f) + realSupNorm (deriv g), fun x ↦ ?_⟩,
    ⟨realSupNorm (iteratedDeriv 2 f) + realSupNorm (iteratedDeriv 2 g), fun x ↦ ?_⟩,
    ⟨realSupNorm (iteratedDeriv 3 f) + realSupNorm (iteratedDeriv 3 g), fun x ↦ ?_⟩⟩
  · rw [Pi.add_def, deriv_fun_add (hf1 x) (hg1 x)]
    exact (abs_add_le _ _).trans
      (add_le_add (hf.abs_deriv_le_realSupNorm x) (hg.abs_deriv_le_realSupNorm x))
  · rw [iteratedDeriv_add hf.contDiff_two.contDiffAt hg.contDiff_two.contDiffAt]
    exact (abs_add_le _ _).trans (add_le_add
      (hf.abs_iteratedDeriv_two_le_realSupNorm x) (hg.abs_iteratedDeriv_two_le_realSupNorm x))
  · rw [iteratedDeriv_add hf.contDiff.contDiffAt hg.contDiff.contDiffAt]
    exact (abs_add_le _ _).trans (add_le_add
      (hf.abs_iteratedDeriv_three_le_realSupNorm x) (hg.abs_iteratedDeriv_three_le_realSupNorm x))

/-- Closure of `C^3_b(ℝ)` under pointwise subtraction. -/
theorem MemW3InftyReal.sub {f g : ℝ → ℝ} (hf : MemW3InftyReal f) (hg : MemW3InftyReal g) :
    MemW3InftyReal (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `C^3_b(ℝ)` under scalar multiplication. -/
theorem MemW3InftyReal.const_mul {f : ℝ → ℝ} (hf : MemW3InftyReal f) (c : ℝ) :
    MemW3InftyReal (fun x ↦ c * f x) := by
  refine memW3InftyReal_iff.mpr ⟨contDiff_const.mul hf.contDiff,
    ⟨|c| * realSupNorm f, fun x ↦
      by simpa [abs_mul] using mul_le_mul_of_nonneg_left (hf.abs_le_realSupNorm x) (abs_nonneg c)⟩,
    ⟨|c| * realSupNorm (deriv f), fun x ↦ ?_⟩,
    ⟨|c| * realSupNorm (iteratedDeriv 2 f), fun x ↦ ?_⟩,
    ⟨|c| * realSupNorm (iteratedDeriv 3 f), fun x ↦ ?_⟩⟩
  · rw [deriv_const_mul _ (hf.contDiff_one.differentiable one_ne_zero x), abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.abs_deriv_le_realSupNorm x) (abs_nonneg c)
  · rw [iteratedDeriv_const_mul_field, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.abs_iteratedDeriv_two_le_realSupNorm x) (abs_nonneg c)
  · rw [iteratedDeriv_const_mul_field, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.abs_iteratedDeriv_three_le_realSupNorm x) (abs_nonneg c)

/-- Closure of `C^3_b(ℝ)` under pointwise multiplication. -/
theorem MemW3InftyReal.mul {f g : ℝ → ℝ} (hf : MemW3InftyReal f) (hg : MemW3InftyReal g) :
    MemW3InftyReal (f * g) := by
  have hf1 : Differentiable ℝ f := hf.contDiff_one.differentiable one_ne_zero
  have hg1 : Differentiable ℝ g := hg.contDiff_one.differentiable one_ne_zero
  let Mf0 := realSupNorm f; let Mf1 := realSupNorm (deriv f)
  let Mf2 := realSupNorm (iteratedDeriv 2 f); let Mf3 := realSupNorm (iteratedDeriv 3 f)
  let Mg0 := realSupNorm g; let Mg1 := realSupNorm (deriv g)
  let Mg2 := realSupNorm (iteratedDeriv 2 g); let Mg3 := realSupNorm (iteratedDeriv 3 g)
  refine memW3InftyReal_iff.mpr ⟨hf.contDiff.mul hg.contDiff,
    ⟨Mf0 * Mg0, fun x ↦ ?_⟩, ⟨Mf1 * Mg0 + Mf0 * Mg1, fun x ↦ ?_⟩,
    ⟨Mf0 * Mg2 + 2 * (Mf1 * Mg1) + Mf2 * Mg0, fun x ↦ ?_⟩,
    ⟨Mf0 * Mg3 + 3 * (Mf1 * Mg2) + 3 * (Mf2 * Mg1) + Mf3 * Mg0, fun x ↦ ?_⟩⟩
  · simpa [abs_mul] using mul_le_mul (hf.abs_le_realSupNorm x) (hg.abs_le_realSupNorm x)
      (abs_nonneg _) (realSupNorm_nonneg _)
  · rw [Pi.mul_def, deriv_fun_mul (hf1 x) (hg1 x)]
    have h1 := mul_le_mul (hf.abs_deriv_le_realSupNorm x) (hg.abs_le_realSupNorm x)
      (abs_nonneg _) (realSupNorm_nonneg _)
    have h2 := mul_le_mul (hf.abs_le_realSupNorm x) (hg.abs_deriv_le_realSupNorm x)
      (abs_nonneg _) (realSupNorm_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add h1 h2
  · rw [iteratedDeriv_mul hf.contDiff_two.contDiffAt hg.contDiff_two.contDiffAt,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.reduceSub]
    have hm02 := mul_le_mul (hf.abs_le_realSupNorm x) (hg.abs_iteratedDeriv_two_le_realSupNorm x)
      (abs_nonneg _) (realSupNorm_nonneg _)
    have hm11 := mul_le_mul (hf.abs_deriv_le_realSupNorm x) (hg.abs_deriv_le_realSupNorm x)
      (abs_nonneg _) (realSupNorm_nonneg _)
    have hm20 := mul_le_mul (hf.abs_iteratedDeriv_two_le_realSupNorm x) (hg.abs_le_realSupNorm x)
      (abs_nonneg _) (realSupNorm_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact hm02
    · simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left hm11 two_pos.le
    · rw [abs_mul]; exact hm20
  · rw [iteratedDeriv_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show Nat.choose 3 2 = 3 by decide, iteratedDeriv_zero, iteratedDeriv_one,
      Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.reduceSub]
    have hm03 := mul_le_mul (hf.abs_le_realSupNorm x) (hg.abs_iteratedDeriv_three_le_realSupNorm x)
      (abs_nonneg _) (realSupNorm_nonneg _)
    have hm12 := mul_le_mul (hf.abs_deriv_le_realSupNorm x)
      (hg.abs_iteratedDeriv_two_le_realSupNorm x) (abs_nonneg _) (realSupNorm_nonneg _)
    have hm21 := mul_le_mul (hf.abs_iteratedDeriv_two_le_realSupNorm x)
      (hg.abs_deriv_le_realSupNorm x) (abs_nonneg _) (realSupNorm_nonneg _)
    have hm30 := mul_le_mul (hf.abs_iteratedDeriv_three_le_realSupNorm x) (hg.abs_le_realSupNorm x)
      (abs_nonneg _) (realSupNorm_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_mul]; exact hm03
    · simpa [abs_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left hm12 (by norm_num : (0 : ℝ) ≤ 3)
    · simpa [abs_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left hm21 (by norm_num : (0 : ℝ) ≤ 3)
    · rw [abs_mul]; exact hm30

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hcs : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  change HasCompactSupport ((fun a ↦ a fun _ ↦ (1 : ℝ)) ∘ iteratedFDeriv ℝ n f)
  exact (hcs.iteratedFDeriv (𝕜 := ℝ) n).comp_left rfl

/-- Compactly supported `C^3(ℝ)` functions belong to `C^3_b(ℝ)`. -/
theorem memW3InftyReal_of_hasCompactSupport {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hcs : HasCompactSupport f) :
    MemW3InftyReal f :=
  ⟨hf, bddAbove_range_abs_of_continuous_hasCompactSupport hf.continuous hcs,
    bddAbove_range_abs_of_continuous_hasCompactSupport
      (hf.continuous_iteratedDeriv 1 (by norm_num) |>.congr fun _ ↦ by simp) hcs.deriv,
    bddAbove_range_abs_of_continuous_hasCompactSupport
      (hf.continuous_iteratedDeriv 2 (by norm_num)) (hasCompactSupport_iteratedDeriv hcs 2),
    bddAbove_range_abs_of_continuous_hasCompactSupport
      (hf.continuous_iteratedDeriv 3 (by norm_num)) (hasCompactSupport_iteratedDeriv hcs 3)⟩

/-- Positive nontrivial witness in `C^3_b(ℝ)`: `Real.sin`. -/
theorem memW3InftyReal_sin : MemW3InftyReal Real.sin := by
  refine memW3InftyReal_iff.mpr ⟨Real.contDiff_sin.of_le le_top,
    ⟨1, Real.abs_sin_le_one⟩, ⟨1, fun x ↦ ?_⟩,
    ⟨1, Real.abs_iteratedDeriv_sin_le_one 2⟩, ⟨1, Real.abs_iteratedDeriv_sin_le_one 3⟩⟩
  simpa [← iteratedDeriv_one] using Real.abs_iteratedDeriv_sin_le_one 1 x

/-- Negative witness: `id` is smooth yet unbounded, hence not in `C^3_b(ℝ)`. -/
theorem not_memW3InftyReal_id : ¬ MemW3InftyReal id := by
  intro h
  obtain ⟨C, hC⟩ := memW3InftyReal_iff.mp h |>.2.1
  have hlt : C < |max C 0 + 1| := by
    rw [abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  exact not_le_of_gt hlt (hC (max C 0 + 1))

/-- Negative sharpness witness: `x ↦ sin (x^2)` is `C^3` and globally bounded by `1`, yet its
derivative `2x cos (x^2)` is unbounded so it does not belong to `C^3_b(ℝ)`. -/
theorem not_memW3InftyReal_sin_sq :
    ContDiff ℝ 3 (fun x : ℝ ↦ Real.sin (x ^ 2)) ∧
      (∀ x : ℝ, |Real.sin (x ^ 2)| ≤ 1) ∧
      ¬ MemW3InftyReal (fun x : ℝ ↦ Real.sin (x ^ 2)) := by
  refine ⟨Real.contDiff_sin.comp (contDiff_id.pow 2) |>.of_le le_top,
    fun x ↦ Real.abs_sin_le_one _, fun hmem ↦ ?_⟩
  obtain ⟨C, hC⟩ := memW3InftyReal_iff.mp hmem |>.2.2.1
  have hderiv (x : ℝ) : deriv (fun y : ℝ ↦ Real.sin (y ^ 2)) x = Real.cos (x ^ 2) * (2 * x) := by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact ((Real.hasDerivAt_sin (x ^ 2)).comp x hp).deriv
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt ((max C 0 + 1) ^ 2)
  let t : ℝ := Real.sqrt (2 * Real.pi * k)
  have ht2 : t ^ 2 = 2 * Real.pi * k := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (t ^ 2) = 1 := by
    rw [ht2, show (2 : ℝ) * Real.pi * k = k * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]
  have hle := hC t
  rw [hderiv, hcos, one_mul, abs_of_nonneg (by positivity)] at hle
  have hlt_sq : (max C 0 + 1) ^ 2 < (2 * t) ^ 2 := by
    rw [show (2 * t) ^ 2 = 8 * Real.pi * k by linear_combination 4 * ht2]
    nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]
  have hlt : max C 0 + 1 < 2 * t := by
    by_contra hle_not; push Not at hle_not
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * t) hle_not 2]
  linarith [le_max_left C 0]

end MemW3InftyReal

/-! ### Section 3: Whole-line improper integration by parts -/

section WholeLineIBP

/-- If `F : ℝ → ℝ` has derivative `F'` everywhere, `F'` is integrable on `ℝ`, and `F(x) → 0` as
`x → ±∞`, then `∫ x, F' x = 0`. -/
theorem integral_deriv_eq_zero_of_tendsto_zero {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Integrable F' volume)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 0)) :
    ∫ x : ℝ, F' x = 0 := by
  simpa using integral_of_hasDerivAt_of_tendsto hF hF' hbot htop

/-- Whole-line integration by parts: `∫ x, u x * w' x = -∫ x, u' x * w x` when `(u * w) → 0`
at `±∞` and both `u * w'` and `u' * w` are integrable. -/
theorem integral_mul_deriv_eq_neg_integral_deriv_mul {u u' w w' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hw : ∀ x, HasDerivAt w (w' x) x)
    (huw' : Integrable (fun x ↦ u x * w' x) volume)
    (hu'w : Integrable (fun x ↦ u' x * w x) volume)
    (hbot : Tendsto (fun x ↦ u x * w x) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ u x * w x) atTop (𝓝 0)) :
    (∫ x : ℝ, u x * w' x) = -∫ x : ℝ, u' x * w x := by
  have hzero := integral_deriv_eq_zero_of_tendsto_zero
    (fun x ↦ (hu x).mul (hw x)) (hu'w.add huw') hbot htop
  rw [integral_add hu'w huw'] at hzero
  linarith

/-- Self-multiplication whole-line integration by parts: `∫ x, u x * u' x = 0`. -/
theorem integral_self_mul_deriv_eq_zero {u u' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (huu' : Integrable (fun x ↦ u x * u' x) volume)
    (hbot : Tendsto (fun x ↦ u x * u x) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ u x * u x) atTop (𝓝 0)) :
    ∫ x : ℝ, u x * u' x = 0 := by
  have h := integral_mul_deriv_eq_neg_integral_deriv_mul hu hu huu'
    (by simpa [mul_comm] using huu') hbot htop
  have hswap : (∫ x : ℝ, u' x * u x) = ∫ x : ℝ, u x * u' x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  linarith

/-- Second-order whole-line integration by parts:
`∫ x, u x * iteratedDeriv 2 w x = -∫ x, deriv u x * deriv w x`. -/
theorem integral_mul_iteratedDeriv_two_eq_neg_integral_deriv_mul_deriv {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 2 w)
    (huw2 : Integrable (fun x ↦ u x * iteratedDeriv 2 w x) volume)
    (hduw1 : Integrable (fun x ↦ deriv u x * deriv w x) volume)
    (hbot : Tendsto (fun x ↦ u x * deriv w x) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ u x * deriv w x) atTop (𝓝 0)) :
    (∫ x : ℝ, u x * iteratedDeriv 2 w x) = -∫ x : ℝ, deriv u x * deriv w x := by
  have hu' : ∀ x, HasDerivAt u (deriv u x) x :=
    fun x ↦ (hu.differentiable one_ne_zero x).hasDerivAt
  have hw_diff : Differentiable ℝ (deriv w) := by
    simpa [iteratedDeriv_one] using hw.differentiable_iteratedDeriv 1 (by norm_num)
  have hw' : ∀ x, HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hw_diff x).hasDerivAt
  exact integral_mul_deriv_eq_neg_integral_deriv_mul hu' hw' huw2 hduw1 hbot htop

/-- Second-order self integration by parts:
`∫ x, u x * iteratedDeriv 2 u x = -∫ x, (deriv u x) ^ 2`. -/
theorem integral_self_mul_iteratedDeriv_two_eq_neg_integral_deriv_sq {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (huu2 : Integrable (fun x ↦ u x * iteratedDeriv 2 u x) volume)
    (hdusq : Integrable (fun x ↦ (deriv u x) ^ 2) volume)
    (hbot : Tendsto (fun x ↦ u x * deriv u x) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ u x * deriv u x) atTop (𝓝 0)) :
    (∫ x : ℝ, u x * iteratedDeriv 2 u x) = -∫ x : ℝ, (deriv u x) ^ 2 := by
  rw [integral_mul_iteratedDeriv_two_eq_neg_integral_deriv_mul_deriv
    (hu.of_le one_le_two) hu huu2 (by simpa [sq] using hdusq) hbot htop]
  simp_rw [sq]

/-- Sign corollary of second-order self integration by parts:
`∫ x, u x * iteratedDeriv 2 u x ≤ 0`. -/
theorem integral_self_mul_iteratedDeriv_two_nonpos {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (huu2 : Integrable (fun x ↦ u x * iteratedDeriv 2 u x) volume)
    (hdusq : Integrable (fun x ↦ (deriv u x) ^ 2) volume)
    (hbot : Tendsto (fun x ↦ u x * deriv u x) atBot (𝓝 0))
    (htop : Tendsto (fun x ↦ u x * deriv u x) atTop (𝓝 0)) :
    ∫ x : ℝ, u x * iteratedDeriv 2 u x ≤ 0 := by
  rw [integral_self_mul_iteratedDeriv_two_eq_neg_integral_deriv_sq hu huu2 hdusq hbot htop]
  exact neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Symmetric second-order whole-line integration by parts:
`∫ x, u x * iteratedDeriv 2 w x = ∫ x, iteratedDeriv 2 u x * w x`. -/
theorem integral_mul_iteratedDeriv_two_eq_integral_iteratedDeriv_two_mul {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (huw2 : Integrable (fun x ↦ u x * iteratedDeriv 2 w x) volume)
    (hduw1 : Integrable (fun x ↦ deriv u x * deriv w x) volume)
    (hu2w : Integrable (fun x ↦ iteratedDeriv 2 u x * w x) volume)
    (hbot1 : Tendsto (fun x ↦ u x * deriv w x) atBot (𝓝 0))
    (htop1 : Tendsto (fun x ↦ u x * deriv w x) atTop (𝓝 0))
    (hbot2 : Tendsto (fun x ↦ w x * deriv u x) atBot (𝓝 0))
    (htop2 : Tendsto (fun x ↦ w x * deriv u x) atTop (𝓝 0)) :
    (∫ x : ℝ, u x * iteratedDeriv 2 w x) = ∫ x : ℝ, iteratedDeriv 2 u x * w x := by
  have h1 := integral_mul_iteratedDeriv_two_eq_neg_integral_deriv_mul_deriv
    (hu.of_le one_le_two) hw huw2 hduw1 hbot1 htop1
  have h2 := integral_mul_iteratedDeriv_two_eq_neg_integral_deriv_mul_deriv
    (hw.of_le one_le_two) hu (by simpa [mul_comm] using hu2w)
    (by simpa [mul_comm] using hduw1) hbot2 htop2
  have hswap1 : (∫ x : ℝ, deriv w x * deriv u x) = ∫ x : ℝ, deriv u x * deriv w x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hswap2 : (∫ x : ℝ, w x * iteratedDeriv 2 u x) = ∫ x : ℝ, iteratedDeriv 2 u x * w x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  linarith

end WholeLineIBP

/-! ### Section 4: Whole-line Stampacchia negative-part integration by parts -/

section StampacchiaWholeLine

/-- Classical pointwise negative part `(g v)⁻ = max (-g v) 0` on `ℝ`. -/
def negPartFun (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  max (-g v) 0

/-- Definitional unfolding of `negPartFun`. -/
theorem negPartFun_def (g : ℝ → ℝ) (v : ℝ) : negPartFun g v = max (-g v) 0 := rfl

/-- The negative part `negPartFun g v` is always non-negative. -/
@[simp]
theorem negPartFun_nonneg (g : ℝ → ℝ) (v : ℝ) : 0 ≤ negPartFun g v := le_max_right _ _

/-- `negPartFun g v` vanishes whenever `0 ≤ g v`. -/
@[simp]
theorem negPartFun_eq_zero_of_nonneg {g : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ g v) :
    negPartFun g v = 0 := max_eq_right (neg_nonpos.mpr hv)

/-- `negPartFun g v` equals `-g v` whenever `g v ≤ 0`. -/
@[simp]
theorem negPartFun_eq_neg_of_nonpos {g : ℝ → ℝ} {v : ℝ} (hv : g v ≤ 0) :
    negPartFun g v = -g v := max_eq_left (neg_nonneg.mpr hv)

/-- Pointwise identity `g v * negPartFun g v = -(negPartFun g v) ^ 2`. -/
@[simp]
theorem mul_negPartFun_eq (g : ℝ → ℝ) (v : ℝ) :
    g v * negPartFun g v = -(negPartFun g v) ^ 2 := by
  rcases le_total (g v) 0 with hv | hv <;> simp [hv, sq]

/-- Derivative of `x ↦ (negPartFun g x)^2 / 2` everywhere for any differentiable function `g`:
the corners where `g v = 0` cause no failure because `negPartFun g v = 0` there. -/
theorem hasDerivAt_negPartFun_sq_half {g : ℝ → ℝ} {g' v : ℝ}
    (hg : HasDerivAt g g' v) :
    HasDerivAt (fun x ↦ (negPartFun g x) ^ 2 / 2) (-negPartFun g v * g') v := by
  rcases lt_trichotomy (g v) 0 with hv | hv | hv
  · have hlt : ∀ᶠ x in 𝓝 v, g x < 0 := hg.continuousAt.eventually_lt continuousAt_const hv
    have hev : (fun x ↦ (negPartFun g x) ^ 2 / 2) =ᶠ[𝓝 v] fun x ↦ (-g x) ^ 2 / 2 :=
      hlt.mono fun x hx ↦ by dsimp only; rw [negPartFun_eq_neg_of_nonpos hx.le]
    have hsq : HasDerivAt (fun x ↦ (-g x) ^ 2) (2 * (-g v) * (-g')) v := by
      simpa [Function.comp_def, mul_assoc] using (hasDerivAt_pow 2 (-g v)).comp v hg.neg
    have hd : HasDerivAt (fun x ↦ (-g x) ^ 2 / 2) (-negPartFun g v * g') v := by
      convert hsq.div_const 2 using 1
      rw [negPartFun_eq_neg_of_nonpos hv.le]; ring
    exact hd.congr_of_eventuallyEq hev
  · have hz : negPartFun g v = 0 := by simp [hv]
    rw [hz, neg_zero, zero_mul, hasDerivAt_iff_tendsto_slope_zero]
    have hratio : Tendsto (fun t ↦ |t⁻¹ * (g (v + t) - g v)|) (𝓝[≠] 0) (𝓝 |g'|) := by
      simpa [slope, smul_eq_mul, vsub_eq_sub, add_comm] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hg).abs
    have hadd : ContinuousAt (fun t : ℝ ↦ g (v + t)) 0 :=
      (hg.continuousAt.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero v))
    have h1 : Tendsto (fun t ↦ |g (v + t)|) (𝓝[≠] 0) (𝓝 0) := by
      simpa [hv] using hadd.abs.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (fun t ↦ |g (v + t)| * |t⁻¹ * (g (v + t) - g v)|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using h1.mul hratio
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun t ↦ ?_))
    have hnp_le : negPartFun g (v + t) ≤ |g (v + t)| := by
      rcases le_total (g (v + t)) 0 with hle | hge
      · rw [negPartFun_eq_neg_of_nonpos hle, abs_of_nonpos hle]
      · rw [negPartFun_eq_zero_of_nonneg hge]; exact abs_nonneg _
    have hnp_sub : negPartFun g (v + t) ≤ |g (v + t) - g v| := by simpa [hv] using hnp_le
    have hnonneg : 0 ≤ (negPartFun g (v + t)) ^ 2 / 2 := by positivity
    rw [smul_eq_mul, hz, zero_pow two_ne_zero, zero_div, sub_zero,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg, abs_mul]
    calc |t⁻¹| * (negPartFun g (v + t) ^ 2 / 2)
        ≤ |t⁻¹| * (negPartFun g (v + t) * negPartFun g (v + t)) := by
          gcongr; linarith [sq_nonneg (negPartFun g (v + t))]
      _ ≤ |t⁻¹| * (|g (v + t)| * |g (v + t) - g v|) := by
          gcongr; exact negPartFun_nonneg g (v + t)
      _ = |g (v + t)| * (|t⁻¹| * |g (v + t) - g v|) := by ring
  · have hgt : ∀ᶠ x in 𝓝 v, 0 < g x := continuousAt_const.eventually_lt hg.continuousAt hv
    have hev : (fun x ↦ (negPartFun g x) ^ 2 / 2) =ᶠ[𝓝 v] 0 :=
      hgt.mono fun x hx ↦ by simp [hx.le]
    have hzero : HasDerivAt (0 : ℝ → ℝ) (-negPartFun g v * g') v := by
      have hz : -negPartFun g v * g' = 0 := by simp [hv.le]
      rw [hz]; exact hasDerivAt_const v (0 : ℝ)
    exact hzero.congr_of_eventuallyEq hev

/-- First-order Stampacchia whole-line identity: if `g` is differentiable on `ℝ`,
`negPartFun g * deriv g` is integrable, and `negPartFun g → 0` at `±∞`, then
`∫ v, negPartFun g v * deriv g v = 0`. -/
theorem integral_negPartFun_mul_deriv_eq_zero {g : ℝ → ℝ}
    (hg : Differentiable ℝ g)
    (hint : Integrable (fun v ↦ negPartFun g v * deriv g v) volume)
    (hbot : Tendsto (negPartFun g) atBot (𝓝 0))
    (htop : Tendsto (negPartFun g) atTop (𝓝 0)) :
    ∫ v : ℝ, negPartFun g v * deriv g v = 0 := by
  have hderiv : ∀ v, HasDerivAt (fun x ↦ -((negPartFun g x) ^ 2 / 2))
      (negPartFun g v * deriv g v) v := fun v ↦ by
    convert (hasDerivAt_negPartFun_sq_half (hg v).hasDerivAt).neg using 1; ring
  exact integral_deriv_eq_zero_of_tendsto_zero hderiv hint
    (by simpa using ((hbot.pow 2).div_const 2).neg)
    (by simpa using ((htop.pow 2).div_const 2).neg)

private def psiEps (ε y : ℝ) : ℝ :=
  if y < 0 then (-y) ^ 2 / (-y + ε) else 0

private def psiEpsDeriv (ε y : ℝ) : ℝ :=
  if y < 0 then -(y ^ 2 - 2 * ε * y) / (-y + ε) ^ 2 else 0

private lemma psiEps_nonneg {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 0 ≤ psiEps ε y := by
  unfold psiEps
  split_ifs with hy
  · exact div_nonneg (sq_nonneg _) (by linarith)
  · exact le_rfl

private lemma psiEps_le_negPart {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    psiEps ε y ≤ max (-y) 0 := by
  unfold psiEps
  split_ifs with hy
  · have hden : 0 < -y + ε := by linarith
    calc (-y) ^ 2 / (-y + ε) ≤ (-y) ^ 2 / (-y) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      _ = -y := by field_simp [(by linarith : -y ≠ 0)]
      _ ≤ max (-y) 0 := le_max_left _ _
  · exact le_max_right _ _

private lemma psiEpsDeriv_nonpos {ε : ℝ} (hε : 0 < ε) (y : ℝ) : psiEpsDeriv ε y ≤ 0 := by
  unfold psiEpsDeriv
  split_ifs with hy
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by nlinarith)) (by nlinarith)
  · exact le_rfl

private lemma tendsto_psiEps {y : ℝ} :
    Tendsto (fun n : ℕ ↦ psiEps (((n : ℝ) + 1)⁻¹) y) atTop (𝓝 (max (-y) 0)) := by
  by_cases hy : y < 0
  · simp only [psiEps, hy, ↓reduceIte, max_eq_left (by linarith : 0 ≤ -y)]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim := (tendsto_const_nhds (x := (-y) ^ 2)).div
      (by simpa using tendsto_const_nhds.add hinv) (by linarith : -y ≠ 0)
    have hval : (-y) ^ 2 / (-y) = -y := by
      have hne : -y ≠ 0 := by linarith
      field_simp [hne]
    rwa [hval] at hlim
  · have heq : (fun n : ℕ ↦ psiEps (((n : ℝ) + 1)⁻¹) y) = fun _ ↦ 0 := by
      ext n; simp [psiEps, hy]
    rw [heq, max_eq_right (by linarith : -y ≤ 0)]
    exact tendsto_const_nhds

private lemma hasDerivAt_psiEps {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (psiEps ε) (psiEpsDeriv ε y) y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hev : psiEps ε =ᶠ[𝓝 y] fun t ↦ (-t) ^ 2 / (-t + ε) :=
      eventuallyEq_of_mem (isOpen_Iio.mem_nhds hy) fun t (ht : t < 0) ↦ by simp [psiEps, ht]
    have hnum : HasDerivAt (fun t : ℝ ↦ (-t) ^ 2) (2 * (-y) * (-1)) y := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (-y)).comp y (hasDerivAt_id y).neg
    have hden : HasDerivAt (fun t : ℝ ↦ -t + ε) (-1) y := by
      simpa using (hasDerivAt_id y).neg.add_const ε
    have hdiv := hnum.div hden (by linarith : -y + ε ≠ 0)
    have hval : (2 * (-y) * (-1) * (-y + ε) - (-y) ^ 2 * (-1)) / (-y + ε) ^ 2 =
        psiEpsDeriv ε y := by simp only [psiEpsDeriv, hy, ↓reduceIte]; ring
    rw [hval] at hdiv
    exact hdiv.congr_of_eventuallyEq hev
  · subst hy
    have hz : psiEpsDeriv ε 0 = 0 := by simp [psiEpsDeriv]
    rw [hz, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : psiEps ε 0 = 0 := by simp [psiEps]
    have hcont : Continuous (fun t : ℝ ↦ ε⁻¹ * |t|) := continuous_const.mul continuous_abs
    have hlim : Tendsto (fun t : ℝ ↦ ε⁻¹ * |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ ε⁻¹ * |t|) (𝓝[≠] 0) (𝓝 (ε⁻¹ * |(0 : ℝ)|)))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun t ↦ ?_))
    rw [smul_eq_mul, zero_add, h0, sub_zero, Real.norm_eq_abs, abs_mul]
    by_cases ht : t < 0
    · have hden_pos : 0 < -t + ε := by linarith
      have hnonneg : 0 ≤ (-t) ^ 2 / (-t + ε) := div_nonneg (sq_nonneg _) hden_pos.le
      simp only [psiEps, ht, ↓reduceIte, abs_of_nonneg hnonneg]
      have h1 : (-t) ^ 2 / (-t + ε) ≤ (-t) ^ 2 / ε :=
        div_le_div_of_nonneg_left (sq_nonneg _) hε (le_add_of_nonneg_left (by linarith))
      have hsimp : |t⁻¹| * ((-t) ^ 2 / ε) = ε⁻¹ * |t| := by
        rw [abs_inv, abs_of_neg ht]; field_simp [ht.ne, hε.ne']
      linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg t⁻¹)]
    · simp only [psiEps, ht, ↓reduceIte, abs_zero, mul_zero]; positivity
  · have hev : psiEps ε =ᶠ[𝓝 y] 0 :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) fun t (ht : 0 < t) ↦ by
        simp [psiEps, not_lt.mpr ht.le]
    have hz : psiEpsDeriv ε y = 0 := by simp [psiEpsDeriv, not_lt.mpr hy.le]
    rw [hz]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_psiEpsDeriv {ε : ℝ} (hε : 0 < ε) : Continuous (psiEpsDeriv ε) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hev : psiEpsDeriv ε =ᶠ[𝓝 y] fun t ↦ -(t ^ 2 - 2 * ε * t) / (-t + ε) ^ 2 :=
      eventuallyEq_of_mem (isOpen_Iio.mem_nhds hy) fun t (ht : t < 0) ↦ by simp [psiEpsDeriv, ht]
    have hden_ne : (-y + ε) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith : 0 < -y + ε).ne'
    have hcont : ContinuousAt (fun t : ℝ ↦ -(t ^ 2 - 2 * ε * t) / (-t + ε) ^ 2) y :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hden_ne
    exact hcont.congr hev.symm
  · subst hy
    have hz : psiEpsDeriv ε 0 = 0 := by simp [psiEpsDeriv]
    rw [ContinuousAt, hz]
    have hcont : Continuous (fun t : ℝ ↦ (|t| ^ 2 + 2 * ε * |t|) / ε ^ 2) := by fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ (|t| ^ 2 + 2 * ε * |t|) / ε ^ 2) (𝓝 (0 : ℝ))
        (𝓝 ((|(0 : ℝ)| ^ 2 + 2 * ε * |(0 : ℝ)|) / ε ^ 2)) :=
      hcont.continuousAt.tendsto
    norm_num at hlim
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun t ↦ ?_))
    rw [Real.norm_eq_abs]
    by_cases ht : t < 0
    · simp only [psiEpsDeriv, ht, ↓reduceIte]
      have hden_pos : 0 < (-t + ε) ^ 2 := by linarith [sq_pos_of_pos (by linarith : 0 < -t + ε)]
      rw [abs_div, abs_of_pos hden_pos]
      have hnum : |-(t ^ 2 - 2 * ε * t)| ≤ |t| ^ 2 + 2 * ε * |t| := by
        rw [abs_neg, sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        simp [abs_mul, abs_of_pos hε]
      have hden_sq : ε ^ 2 ≤ (-t + ε) ^ 2 := pow_le_pow_left₀ hε.le (by linarith) 2
      have hbd : (|t| ^ 2 + 2 * ε * |t|) / (-t + ε) ^ 2 ≤ (|t| ^ 2 + 2 * ε * |t|) / ε ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε) hden_sq
      simpa [sq_abs] using (div_le_div_of_nonneg_right hnum hden_pos.le).trans hbd
    · simp only [psiEpsDeriv, ht, ↓reduceIte, abs_zero]; positivity
  · have hev : psiEpsDeriv ε =ᶠ[𝓝 y] 0 :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) fun t (ht : 0 < t) ↦ by
        simp [psiEpsDeriv, not_lt.mpr ht.le]
    exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm

/-- **Second-order Stampacchia positivity on `ℝ`**: if `g ∈ C²(ℝ)`, `negPartFun g * g''` is
integrable on `ℝ`, and `negPartFun g v * g' v → 0` as `v → ±∞`, then
`0 ≤ ∫ v, negPartFun g v * iteratedDeriv 2 g v`. -/
theorem integral_negPartFun_mul_iteratedDeriv_two_nonneg {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g)
    (hint : Integrable (fun v ↦ negPartFun g v * iteratedDeriv 2 g v) volume)
    (hbot : Tendsto (fun v ↦ negPartFun g v * deriv g v) atBot (𝓝 0))
    (htop : Tendsto (fun v ↦ negPartFun g v * deriv g v) atTop (𝓝 0)) :
    0 ≤ ∫ v : ℝ, negPartFun g v * iteratedDeriv 2 g v := by
  have hg1 : Differentiable ℝ g := (hg.of_le one_le_two).differentiable one_ne_zero
  have hg2 : Differentiable ℝ (deriv g) := by
    simpa [iteratedDeriv_one] using hg.differentiable_iteratedDeriv 1 (by norm_num)
  have hg2_cont : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 le_rfl
  have hR_le : ∀ R : ℝ, 0 ≤ R →
      -|negPartFun g R * deriv g R| - |negPartFun g (-R) * deriv g (-R)| ≤
        ∫ v in (-R)..R, negPartFun g v * iteratedDeriv 2 g v := by
    intro R hR
    have hstep : ∀ n : ℕ,
        -|negPartFun g R * deriv g R| - |negPartFun g (-R) * deriv g (-R)| ≤
          ∫ v in (-R)..R, psiEps (((n : ℝ) + 1)⁻¹) (g v) * iteratedDeriv 2 g v := by
      intro n
      let ε : ℝ := ((n : ℝ) + 1)⁻¹
      have hε : 0 < ε := by positivity
      have hderiv_prod : ∀ v, HasDerivAt (fun x ↦ psiEps ε (g x) * deriv g x)
          (psiEpsDeriv ε (g v) * (deriv g v) ^ 2 + psiEps ε (g v) * iteratedDeriv 2 g v) v := by
        intro v
        have h1 : HasDerivAt (fun x ↦ psiEps ε (g x)) (psiEpsDeriv ε (g v) * deriv g v) v :=
          (hasDerivAt_psiEps hε (g v)).comp v (hg1 v).hasDerivAt
        have h2 : HasDerivAt (deriv g) (iteratedDeriv 2 g v) v := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hg2 v).hasDerivAt
        convert h1.mul h2 using 1; ring
      have hcont_psi : Continuous (psiEps ε) :=
        continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_psiEps hε y).continuousAt
      have hcont_t1 : Continuous (fun v ↦ psiEpsDeriv ε (g v) * (deriv g v) ^ 2) :=
        ((continuous_psiEpsDeriv hε).comp hg.continuous).mul (hg2.continuous.pow 2)
      have hcont_t2 : Continuous (fun v ↦ psiEps ε (g v) * iteratedDeriv 2 g v) :=
        (hcont_psi.comp hg.continuous).mul hg2_cont
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv_prod v)
        ((hcont_t1.add hcont_t2).intervalIntegrable (-R) R)
      rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable (-R) R)
        (hcont_t2.intervalIntegrable (-R) R)] at hftc
      have hnonpos : ∫ v in (-R)..R, psiEpsDeriv ε (g v) * (deriv g v) ^ 2 ≤ 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact integral_nonpos fun v ↦
          mul_nonpos_of_nonpos_of_nonneg (psiEpsDeriv_nonpos hε (g v)) (sq_nonneg _)
      have hbd_end (z : ℝ) : |psiEps ε (g z) * deriv g z| ≤ |negPartFun g z * deriv g z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (psiEps_nonneg hε (g z)),
          abs_of_nonneg (negPartFun_nonneg g z)]
        exact mul_le_mul_of_nonneg_right (psiEps_le_negPart hε (g z)) (abs_nonneg _)
      have h1 : -|negPartFun g R * deriv g R| ≤ psiEps ε (g R) * deriv g R :=
        neg_le_of_abs_le (hbd_end R)
      have h2 : psiEps ε (g (-R)) * deriv g (-R) ≤ |negPartFun g (-R) * deriv g (-R)| :=
        (le_abs_self _).trans (hbd_end (-R))
      linarith
    have hle_R : -R ≤ R := by linarith
    have hdom : Tendsto
        (fun n : ℕ ↦ ∫ v in Set.Ioc (-R) R, psiEps (((n : ℝ) + 1)⁻¹) (g v) * iteratedDeriv 2 g v)
        atTop (𝓝 (∫ v in Set.Ioc (-R) R, negPartFun g v * iteratedDeriv 2 g v)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun v ↦ |negPartFun g v * iteratedDeriv 2 g v|) (fun n ↦ ?_) hint.abs.integrableOn
        (fun n ↦ Eventually.of_forall fun v ↦ ?_) (Eventually.of_forall fun v ↦ ?_)
      · have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        have hcont_psi : Continuous (psiEps (((n : ℝ) + 1)⁻¹)) :=
          continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_psiEps hε y).continuousAt
        exact ((hcont_psi.comp hg.continuous).mul hg2_cont).aestronglyMeasurable
      · have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (psiEps_nonneg hε (g v)), abs_of_nonneg (negPartFun_nonneg g v)]
        exact mul_le_mul_of_nonneg_right (psiEps_le_negPart hε (g v)) (abs_nonneg _)
      · exact (tendsto_psiEps (y := g v)).mul_const (iteratedDeriv 2 g v)
    rw [intervalIntegral.integral_of_le hle_R]
    refine ge_of_tendsto hdom (Eventually.of_forall fun n ↦ ?_)
    simpa [intervalIntegral.integral_of_le hle_R] using hstep n
  have hlim_int : Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R, negPartFun g v * iteratedDeriv 2 g v)
      atTop (𝓝 (∫ v : ℝ, negPartFun g v * iteratedDeriv 2 g v)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hlim_bd : Tendsto
      (fun R : ℝ ↦ -|negPartFun g R * deriv g R| - |negPartFun g (-R) * deriv g (-R)|)
      atTop (𝓝 0) := by
    simpa using htop.abs.neg.sub (hbot.comp tendsto_neg_atTop_atBot).abs
  exact le_of_tendsto_of_tendsto hlim_bd hlim_int (eventually_ge_atTop 0 |>.mono hR_le)

private lemma hasDerivAt_negSqrtOneAddSq (v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.sqrt (1 + x ^ 2)) (-(v / Real.sqrt (1 + v ^ 2))) v := by
  have hpos : 0 < 1 + v ^ 2 := by positivity
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (1 / (2 * Real.sqrt (1 + v ^ 2)) * (2 * v)) v :=
    (Real.hasDerivAt_sqrt hpos.ne').comp v (by simpa using (hasDerivAt_pow 2 v).const_add 1)
  convert h2.neg using 1
  field_simp [hpos.ne']

private lemma hasDerivAt_negSqrtOneAddSq_deriv (v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(x / Real.sqrt (1 + x ^ 2)))
      (-(1 + v ^ 2)⁻¹ / Real.sqrt (1 + v ^ 2)) v := by
  have hpos : 0 < 1 + v ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      (1 / (2 * Real.sqrt (1 + v ^ 2)) * (2 * v)) v :=
    (Real.hasDerivAt_sqrt hpos.ne').comp v (by simpa using (hasDerivAt_pow 2 v).const_add 1)
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2))
      ((1 * Real.sqrt (1 + v ^ 2) - v * (1 / (2 * Real.sqrt (1 + v ^ 2)) * (2 * v))) /
        Real.sqrt (1 + v ^ 2) ^ 2) v :=
    (hasDerivAt_id v).div hsqrt hsqrt_pos.ne'
  convert hdiv.neg using 1
  have hsq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hsqrt_pos.ne']
  rw [hsq]; ring

/-- Sharpness counterexample for Stampacchia second-order positivity when boundary decay fails:
$g(v) = -\sqrt{1 + v^2}$ belongs to $C^2(\mathbb{R})$ with integrable
$g^-(v) g''(v) = -(1 + v^2)^{-1}$, yet $\int_{\mathbb{R}} g^-(v) g''(v)\,dv = -\pi < 0$. -/
theorem integral_negPartFun_mul_iteratedDeriv_two_negSqrtOneAddSq :
    let g : ℝ → ℝ := fun v ↦ -Real.sqrt (1 + v ^ 2)
    ContDiff ℝ 2 g ∧
      Integrable (fun v ↦ negPartFun g v * iteratedDeriv 2 g v) volume ∧
      (∫ v : ℝ, negPartFun g v * iteratedDeriv 2 g v) = -Real.pi ∧
      (∫ v : ℝ, negPartFun g v * iteratedDeriv 2 g v) < 0 := by
  intro g
  have hg : ContDiff ℝ 2 g :=
    (ContDiff.sqrt (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ by positivity).neg
  have heq_fun : (fun v ↦ negPartFun g v * iteratedDeriv 2 g v) = fun v ↦ -(1 + v ^ 2)⁻¹ := by
    ext v
    have hsqrt_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hneg : g v ≤ 0 := by simp [g, Real.sqrt_nonneg]
    have hd1 : deriv g = fun x ↦ -(x / Real.sqrt (1 + x ^ 2)) := by
      ext x; exact (hasDerivAt_negSqrtOneAddSq x).deriv
    have hd2 : iteratedDeriv 2 g v = -(1 + v ^ 2)⁻¹ / Real.sqrt (1 + v ^ 2) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (hasDerivAt_negSqrtOneAddSq_deriv v).deriv
    rw [negPartFun_eq_neg_of_nonpos hneg, hd2]
    simp only [g, neg_neg]
    field_simp [hsqrt_pos.ne']
  exact ⟨hg, by rw [heq_fun]; exact integrable_inv_one_add_sq.neg,
    by rw [heq_fun, integral_neg, integral_univ_inv_one_add_sq],
    by rw [heq_fun, integral_neg, integral_univ_inv_one_add_sq]; linarith [Real.pi_pos]⟩

end StampacchiaWholeLine

/-! ### Section 5: Whole-line `L²` Cauchy–Schwarz and `eLpNorm` bridge -/

section L2Bridge

/-- Exact bridge between the whole-line `L²` integral `∫ v, u v ^ 2` and
`(eLpNorm u 2 volume).toReal ^ 2`. -/
theorem integral_sq_eq_sq_toReal_eLpNorm {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    ∫ v : ℝ, u v ^ 2 = (eLpNorm u 2 volume).toReal ^ 2 := by
  have h := hu.norm_toLp_sq
  rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hu)] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

/-- The pointwise product of two `L²(ℝ)` functions is integrable on `(ℝ, volume)`. -/
theorem integrable_mul_of_memLp_two {u w : ℝ → ℝ}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    Integrable (fun v : ℝ ↦ u v * w v) volume := by
  have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have : ENNReal.HolderTriple 2 2 1 := ⟨by simpa [one_div] using h2⟩
  exact hu.integrable_mul hw

/-- Whole-line `L²` Cauchy–Schwarz inequality in square-root form. -/
theorem abs_integral_mul_le_sqrt_integral_sq {u w : ℝ → ℝ}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    |∫ v : ℝ, u v * w v| ≤
      Real.sqrt (∫ v : ℝ, u v ^ 2) * Real.sqrt (∫ v : ℝ, w v ^ 2) := by
  have hsqrt : |∫ v : ℝ, u v * w v| ≤ Real.sqrt ((∫ v : ℝ, u v ^ 2) * (∫ v : ℝ, w v ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu hw)
  rwa [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hsqrt

/-- Equivalence between convergence in `eLpNorm · 2 volume` and convergence of
`∫ v, (u n v - u v) ^ 2` for `L²(ℝ)` functions. -/
theorem tendsto_eLpNorm_two_iff_tendsto_integral_sq {ι : Type*} {l : Filter ι}
    {u : ι → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu : ∀ i, MemLp (u i) 2 volume) (hu₀ : MemLp u₀ 2 volume) :
    Tendsto (fun i ↦ eLpNorm (u i - u₀) 2 volume) l (𝓝 0) ↔
      Tendsto (fun i ↦ ∫ v : ℝ, (u i v - u₀ v) ^ 2) l (𝓝 0) := by
  have hne : ∀ i, eLpNorm (u i - u₀) 2 volume ≠ ⊤ := fun i ↦ ((hu i).sub hu₀).eLpNorm_ne_top
  rw [← ENNReal.tendsto_toReal_zero_iff hne]
  have hsq_eq : ∀ i, ∫ v : ℝ, (u i v - u₀ v) ^ 2 = (eLpNorm (u i - u₀) 2 volume).toReal ^ 2 :=
    fun i ↦ integral_sq_eq_sq_toReal_eLpNorm ((hu i).sub hu₀)
  simp_rw [hsq_eq]
  refine ⟨fun h ↦ by simpa using h.pow 2, fun h ↦ ?_⟩
  have hsqrt : Tendsto (fun i ↦ Real.sqrt ((eLpNorm (u i - u₀) 2 volume).toReal ^ 2))
      l (𝓝 (Real.sqrt 0)) := h.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr' (Eventually.of_forall fun i ↦ Real.sqrt_sq ENNReal.toReal_nonneg)

end L2Bridge

end MeasureTheory
