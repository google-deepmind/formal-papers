module

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher-Order One-Dimensional Interval Sobolev Spaces

This module develops reusable one-dimensional Sobolev theory on bounded open intervals `(a, b)`
(`a < b`), built directly on `TauCeti.W1p` and `TauCeti.Wkp`:

1. **Rellich--Kondrachov compactness on bounded intervals (`1 ≤ p < ∞`)**: decomposing any
   `u ∈ W^{1,p}(a, b)` into its zero-boundary projection `u - L(T u) ∈ W^{1,p}_0(a, b)` plus the
   finite-rank affine boundary lift `L(T u)` establishes compactness of `W^{1,p}(a, b) → L^p(a, b)`
   (`W1p.isCompactOperator_valueL_interval`) and lifts it via `TauCeti.Wkp.Compactness` to
   `W^{k+1,p}(a, b) → W^{k,p}(a, b)` (`Wkp.isCompactOperator_lowerOrderL_interval`) and
   `W^{k,p}(a, b) → L^p(a, b)` for `k ≥ 1` (`Wkp.isCompactOperator_valueL_interval`).
2. **Ehrling interpolation and sum-norm equivalence**: applying Ehrling's compactness lemma to
   `W^{2,p}(a, b) → W^{1,p}(a, b) → L^p(a, b)` yields interpolation inequalities in both the
   canonical graph norm (`Wkp.exists_norm_lowerOrder_le_interval`) and the explicit `L^p`-derivative
   sum norms `W1p.sumNorm` and `Wkp.sumNormTwo` (`Wkp.exists_sumNorm_lowerOrder_le_interval`).
3. **Continuous first derivative of `W^{2,p}(a, b)` and interior jump obstruction**: in one
   dimension, the weak derivative of `u ∈ W^{2,p}(a, b)` defines a bounded linear operator
   `Wkp.derivW1pL : W^{2,p}(a, b) →L[ℝ] W^{1,p}(a, b)`, hence a continuous representative
   `Wkp.derivIntervalRepresentativeL : W^{2,p}(a, b) →L[ℝ] C([a, b], ℝ)` such that the canonical
   representative of `u` is `C¹` on `(a, b)` (`Wkp.hasDerivAt_intervalRepresentativeL`,
   `Wkp.contDiffOn_intervalRepresentativeL`). Consequently, any function on `(a, b)` whose
   classical derivative has distinct one-sided limits at an interior point `c ∈ (a, b)` cannot
   belong to `W^{2,p}(a, b)` (`Wkp.not_exists_value_ae_eq_of_deriv_jump`).
4. **Sharp `W^{1,1}(a, b) → L^\infty([a, b])` bound and `W^{1,1}(a, b) ↪ BV([a, b))` embedding**:
   every `u ∈ W^{1,1}(a, b)` satisfies `|u(t)| ≤ (b - a)⁻¹ ‖u‖_{L¹} + ‖u'‖_{L¹}` on `[a, b]`
   (`W1p.abs_intervalRepresentativeL_le_one`) and embeds injectively and continuously into the
   pointwise bounded-variation Banach space `BoundedVariationFun (Set.Ico a b) ℝ`
   (`W1p.toBoundedVariationFunL`) with total variation at most `‖u'‖_{L¹}`.
5. **One-dimensional `W^{2,p}(a, b)` constructors and witnesses**: assembling `u ∈ W^{2,p}(a, b)`
   from scalar weak derivatives (`Wkp.exists_two_of_hasWeakLineDerivOn`) or classical `C²(a, b)`
   regularity (`Wkp.exists_two_of_contDiffOn`), accompanied by a positive quadratic witness on
   `(0, 1)` (`Wkp.exists_two_sq_Ioo`) and the piecewise-linear ramp `x ↦ max (1 / 2 - x) 0` lying
   in `W^{1,1}(0, 1)` (`W1p.exists_value_ae_eq_ramp_Ioo`) but outside `W^{2,1}(0, 1)`
   (`Wkp.not_exists_two_ramp_Ioo`).

## Main declarations

* `TauCeti.W1p.isCompactOperator_valueL_interval`,
  `TauCeti.Wkp.isCompactOperator_lowerOrderL_interval`,
  `TauCeti.Wkp.isCompactOperator_valueL_interval`: Rellich--Kondrachov compactness on `(a, b)`.
* `TauCeti.Wkp.exists_norm_lowerOrder_le_interval`, `TauCeti.W1p.sumNorm`,
  `TauCeti.Wkp.sumNormTwo`, `TauCeti.Wkp.exists_sumNorm_lowerOrder_le_interval`: Ehrling
  interpolation and sum-norm equivalence.
* `TauCeti.Wkp.derivW1pL`, `TauCeti.Wkp.derivIntervalRepresentativeL`,
  `TauCeti.Wkp.hasDerivAt_intervalRepresentativeL`,
  `TauCeti.Wkp.contDiffOn_intervalRepresentativeL`,
  `TauCeti.Wkp.not_exists_value_ae_eq_of_deriv_jump`: `C¹` regularity and jump obstruction.
* `TauCeti.W1p.abs_intervalRepresentativeL_le_one`, `TauCeti.W1p.toBoundedVariationFunL`,
  `TauCeti.W1p.variation_toBoundedVariationFunL_le`,
  `TauCeti.W1p.toBoundedVariationFunL_ae_eq_value`,
  `TauCeti.W1p.toBoundedVariationFunL_injective`: `W^{1,1}` supremum bound and `BV([a, b))`
  embedding.
* `TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn`, `TauCeti.Wkp.exists_two_of_contDiffOn`,
  `TauCeti.Wkp.exists_two_sq_Ioo`, `TauCeti.W1p.exists_value_ae_eq_ramp_Ioo`,
  `TauCeti.Wkp.not_exists_two_ramp_Ioo`: 1D `W^{2,p}` constructors and nontrivial witnesses.

## References

* Amritam Das, Sachin Shivakumar, Siep Weiland, Matthew Peet, *Representation and Stability
  Analysis of PDE-ODE Coupled Systems*, arXiv:1812.07186 (2018) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace TauCeti

/-! ### Section 1: Rellich--Kondrachov compactness on bounded intervals -/

section IntervalCompactness

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich--Kondrachov compactness on a bounded interval for `W^{1,p}(a, b)`.**
For `1 ≤ p < ∞` and `a < b`, the canonical value map `W^{1,p}(a, b) → L^p(a, b)` is a compact
operator, proved by decomposing `u = (u - L(T u)) + L(T u)` into its zero-boundary part in
`W^{1,p}_0(a, b)` and its finite-rank affine boundary lift. -/
theorem W1p.isCompactOperator_valueL_interval (hp : p ≠ ⊤) (hab : a < b) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p)) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let L : (ℝ × ℝ) →L[ℝ] W1p volume Ω p := W1p.intervalLiftL (p := p) a b
  let T : W1p volume Ω p →L[ℝ] ℝ × ℝ := W1p.intervalTraceL (p := p) hab
  let P : W1p volume Ω p →L[ℝ] W1p volume Ω p :=
    ContinuousLinearMap.id ℝ (W1p volume Ω p) - L.comp T
  have hPmem : ∀ u : W1p volume Ω p, P u ∈ w1p0Submodule volume Ω p := by
    intro u
    rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero hp hab]
    simp only [P, L, T, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      map_sub]
    rw [W1p.intervalTraceL_intervalLiftL hab (W1p.intervalTraceL hab u), sub_self]
  let P₀ : W1p volume Ω p →L[ℝ] W1p0 volume Ω p := P.codRestrict _ hPmem
  have h0 : IsCompactOperator ((W1p0.valueL (mu := volume) (Omega := Ω) (p := p)).comp P₀) :=
    (W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := p) hp
      (by simpa [Ω] using Metric.isBounded_Ioo a b)).comp_clm P₀
  have hfin : IsCompactOperator
      ((W1p.value (mu := volume) (Omega := Ω) (p := p)).comp (L.comp T)) :=
    (isCompactOperator_of_locallyCompactSpace_dom T).clm_comp (W1p.value.comp L)
  have hsplit : (W1p.value (mu := volume) (Omega := Ω) (p := p) : W1p volume Ω p → _) =
      ((W1p0.valueL (mu := volume) (Omega := Ω) (p := p)).comp P₀) +
        ((W1p.value (mu := volume) (Omega := Ω) (p := p)).comp (L.comp T)) := by
    funext u
    simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, W1p0.valueL_apply, P₀,
      ContinuousLinearMap.coe_codRestrict_apply, P, sub_apply, ContinuousLinearMap.id_apply,
      map_sub, sub_add_cancel]
  rw [hsplit]
  exact h0.add hfin

/-- **Higher-order Rellich--Kondrachov compactness on a bounded interval.**
For `1 ≤ p < ∞`, `a < b`, and every `k : ℕ`, forgetting the highest weak derivative
`W^{k+1,p}(a, b) → W^{k,p}(a, b)` is a compact operator. -/
theorem Wkp.isCompactOperator_lowerOrderL_interval (hp : p ≠ ⊤) (hab : a < b) (k : ℕ) :
    IsCompactOperator
      (Wkp.lowerOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) k) :=
  Wkp.isCompactOperator_lowerOrderL_of_isCompactOperator_w1pValue
    (W1p.isCompactOperator_valueL_interval hp hab) k

/-- **Compactness of the value map `W^{k,p}(a, b) → L^p(a, b)` for `k ≥ 1`.**
For `1 ≤ p < ∞`, `a < b`, and `1 ≤ k`, the canonical value projection `W^{k,p}(a, b) → L^p(a, b)`
is a compact operator. -/
theorem Wkp.isCompactOperator_valueL_interval (hp : p ≠ ⊤) (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    IsCompactOperator
      (Wkp.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hcomp : Wkp.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) (m + 1) =
      (Wkp.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) m).comp
        (Wkp.lowerOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) m) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply, Wkp.valueL_apply, Wkp.valueL_apply, Wkp.lowerOrderL_apply,
      Wkp.value_succ]
  rw [hcomp]
  exact (Wkp.isCompactOperator_lowerOrderL_interval hp hab m).clm_comp _

end IntervalCompactness

/-! ### Section 2: Ehrling interpolation and sum-norm equivalence -/

section EhrlingAndSumNorm

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Ehrling interpolation on `W^{2,p}(a, b) → W^{1,p}(a, b) → L^p(a, b)`.**
For `1 ≤ p < ∞`, `a < b`, and every `η > 0`, there exists `C ≥ 0` such that
`‖Wkp.lowerOrder 1 u‖ ≤ η * ‖u‖ + C * ‖Wkp.value 2 u‖` for all `u ∈ W^{2,p}(a, b)`. -/
theorem Wkp.exists_norm_lowerOrder_le_interval (hp : p ≠ ⊤) (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
      ‖Wkp.lowerOrder 1 u‖ ≤ η * ‖u‖ + C * ‖Wkp.value 2 u‖ := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hcomp : IsCompactOperator
      (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := p) 1).toLinearMap :=
    Wkp.isCompactOperator_lowerOrderL_interval hp hab 1
  have hinj : Function.Injective (Wkp.valueL (mu := volume) (Omega := Ω) (p := p) 1) := by
    intro u v h
    rw [Wkp.valueL_apply, Wkp.valueL_apply] at h
    exact Wkp.ext 1 h
  obtain ⟨C, hC, hbound⟩ := hcomp.exists_norm_le_mul_norm_add_mul_norm hinj hη
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hu := hbound u
  change ‖Wkp.lowerOrderL 1 u‖ ≤ η * ‖u‖ + C * ‖Wkp.valueL 1 (Wkp.lowerOrderL 1 u)‖ at hu
  rwa [Wkp.lowerOrderL_apply 1 u, Wkp.valueL_apply 1 _, ← Wkp.value_succ 1 u] at hu

/-- The sum norm `‖u‖_{L^p} + ‖u'‖_{L^p}` on `W^{1,p}(a, b)`. -/
def W1p.sumNorm (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) : ℝ :=
  ‖W1p.value u‖ + ‖W1p.gradient u‖

/-- Definitional formula for `W1p.sumNorm`. -/
theorem W1p.sumNorm_def (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.sumNorm u = ‖W1p.value u‖ + ‖W1p.gradient u‖ := (rfl)

/-- `W1p.sumNorm` is nonnegative. -/
theorem W1p.sumNorm_nonneg (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) : 0 ≤ W1p.sumNorm u :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem W1p.sumNorm_zero : W1p.sumNorm (0 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) = 0 := by
  simp only [W1p.sumNorm_def, map_zero, norm_zero, add_zero]

@[simp]
theorem W1p.sumNorm_neg (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.sumNorm (-u) = W1p.sumNorm u := by
  simp only [W1p.sumNorm_def, map_neg, norm_neg]

/-- Subadditivity of `W1p.sumNorm`. -/
theorem W1p.sumNorm_add_le (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.sumNorm (u + v) ≤ W1p.sumNorm u + W1p.sumNorm v := by
  simp only [W1p.sumNorm_def, map_add]
  linarith [norm_add_le (W1p.value u) (W1p.value v),
    norm_add_le (W1p.gradient u) (W1p.gradient v)]

@[simp]
theorem W1p.sumNorm_smul (c : ℝ) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.sumNorm (c • u) = |c| * W1p.sumNorm u := by
  simp only [W1p.sumNorm_def, map_smul, norm_smul, Real.norm_eq_abs, mul_add]

/-- The canonical `W^{1,p}` norm is bounded above by `W1p.sumNorm`. -/
theorem W1p.norm_le_sumNorm (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ‖u‖ ≤ W1p.sumNorm u :=
  W1p.norm_le_norm_value_add_norm_gradient u

/-- `W1p.sumNorm` is bounded above by twice the canonical `W^{1,p}` norm. -/
theorem W1p.sumNorm_le_two_mul_norm (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.sumNorm u ≤ 2 * ‖u‖ := by
  rw [W1p.sumNorm_def]
  linarith [W1p.norm_value_le u, W1p.norm_gradient_le u]

/-- The second-order sum norm `‖u‖_{L^p} + ‖u'‖_{L^p} + ‖u''‖_{L^p}` on `W^{2,p}(a, b)`. -/
def Wkp.sumNormTwo (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) : ℝ :=
  ‖Wkp.value 2 u‖ + ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ + ‖Wkp.iteratedGradient 1 u‖

/-- Definitional formula for `Wkp.sumNormTwo`. -/
theorem Wkp.sumNormTwo_def (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.sumNormTwo u =
      ‖Wkp.value 2 u‖ + ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ + ‖Wkp.iteratedGradient 1 u‖ := (rfl)

/-- `Wkp.sumNormTwo` equals `W1p.sumNorm (Wkp.lowerOrder 1 u) + ‖Wkp.iteratedGradient 1 u‖`. -/
theorem Wkp.sumNormTwo_eq_sumNorm_add (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.sumNormTwo u = W1p.sumNorm (Wkp.lowerOrder 1 u) + ‖Wkp.iteratedGradient 1 u‖ := by
  rw [Wkp.sumNormTwo_def, W1p.sumNorm_def (Wkp.lowerOrder 1 u), Wkp.value_lowerOrder_one u]

/-- `Wkp.sumNormTwo` is nonnegative. -/
theorem Wkp.sumNormTwo_nonneg (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    0 ≤ Wkp.sumNormTwo u := by
  rw [Wkp.sumNormTwo_def]
  positivity

@[simp]
theorem Wkp.sumNormTwo_zero : Wkp.sumNormTwo (0 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) = 0 := by
  rw [Wkp.sumNormTwo_eq_sumNorm_add]
  have hlo : Wkp.lowerOrder 1 (0 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) = 0 := by
    rw [← Wkp.lowerOrderL_apply, map_zero]
  have hig : Wkp.iteratedGradient 1 (0 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) = 0 := by
    rw [← Wkp.iteratedGradientL_apply, map_zero]
  rw [hlo, hig, norm_zero, add_zero]
  exact W1p.sumNorm_zero

/-- Negation invariance of `Wkp.sumNormTwo`. -/
theorem Wkp.sumNormTwo_neg (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.sumNormTwo (-u) = Wkp.sumNormTwo u := by
  rw [Wkp.sumNormTwo_eq_sumNorm_add, Wkp.sumNormTwo_eq_sumNorm_add,
    ← Wkp.firstOrder_one (-u), ← Wkp.firstOrder_one u,
    ← Wkp.firstOrderL_apply 1 (-u), ← Wkp.firstOrderL_apply 1 u, map_neg,
    ← Wkp.iteratedGradientL_apply 1 (-u), ← Wkp.iteratedGradientL_apply 1 u, map_neg,
    W1p.sumNorm_neg, norm_neg]

/-- Subadditivity of `Wkp.sumNormTwo`. -/
theorem Wkp.sumNormTwo_add_le (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.sumNormTwo (u + v) ≤ Wkp.sumNormTwo u + Wkp.sumNormTwo v := by
  rw [Wkp.sumNormTwo_eq_sumNorm_add, Wkp.sumNormTwo_eq_sumNorm_add, Wkp.sumNormTwo_eq_sumNorm_add,
    ← Wkp.firstOrder_one (u + v), ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v,
    ← Wkp.firstOrderL_apply 1 (u + v), ← Wkp.firstOrderL_apply 1 u, ← Wkp.firstOrderL_apply 1 v,
    map_add, ← Wkp.iteratedGradientL_apply 1 (u + v), ← Wkp.iteratedGradientL_apply 1 u,
    ← Wkp.iteratedGradientL_apply 1 v, map_add]
  linarith [W1p.sumNorm_add_le (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v),
    norm_add_le (Wkp.iteratedGradientL 1 u) (Wkp.iteratedGradientL 1 v)]

/-- Positive homogeneity of `Wkp.sumNormTwo`. -/
theorem Wkp.sumNormTwo_smul (c : ℝ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.sumNormTwo (c • u) = |c| * Wkp.sumNormTwo u := by
  rw [Wkp.sumNormTwo_eq_sumNorm_add, Wkp.sumNormTwo_eq_sumNorm_add,
    ← Wkp.firstOrder_one (c • u), ← Wkp.firstOrder_one u,
    ← Wkp.firstOrderL_apply 1 (c • u), ← Wkp.firstOrderL_apply 1 u, map_smul,
    ← Wkp.iteratedGradientL_apply 1 (c • u), ← Wkp.iteratedGradientL_apply 1 u, map_smul,
    W1p.sumNorm_smul, norm_smul, Real.norm_eq_abs, mul_add]

/-- The canonical `W^{2,p}` norm is bounded above by `Wkp.sumNormTwo`. -/
theorem Wkp.norm_le_sumNormTwo (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ‖u‖ ≤ Wkp.sumNormTwo u := by
  rw [Wkp.sumNormTwo_eq_sumNorm_add]
  have h1 : ‖u‖ ≤ ‖Wkp.lowerOrder 1 u‖ + ‖Wkp.iteratedGradient 1 u‖ :=
    Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
  have h2 : ‖Wkp.lowerOrder 1 u‖ ≤ W1p.sumNorm (Wkp.lowerOrder 1 u) :=
    W1p.norm_le_sumNorm (Wkp.lowerOrder 1 u)
  linarith

/-- `Wkp.sumNormTwo` is bounded above by three times the canonical `W^{2,p}` norm. -/
theorem Wkp.sumNormTwo_le_three_mul_norm (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.sumNormTwo u ≤ 3 * ‖u‖ := by
  rw [Wkp.sumNormTwo_eq_sumNorm_add]
  have h1 : W1p.sumNorm (Wkp.lowerOrder 1 u) ≤ 2 * ‖Wkp.lowerOrder 1 u‖ :=
    W1p.sumNorm_le_two_mul_norm _
  have h2 : ‖Wkp.lowerOrder 1 u‖ ≤ ‖u‖ := Wkp.norm_lowerOrder_le 1 u
  have h3 : ‖Wkp.iteratedGradient 1 u‖ ≤ ‖u‖ := Wkp.norm_iteratedGradient_le 1 u
  linarith

/-- **Ehrling interpolation in the explicit sum norms on `(a, b)`.**
For `1 ≤ p < ∞`, `a < b`, and every `η > 0`, there exists `C ≥ 0` such that
`W1p.sumNorm (Wkp.lowerOrder 1 u) ≤ η * Wkp.sumNormTwo u + C * ‖Wkp.value 2 u‖`
for all `u ∈ W^{2,p}(a, b)`. -/
theorem Wkp.exists_sumNorm_lowerOrder_le_interval (hp : p ≠ ⊤) (hab : a < b) {η : ℝ}
    (hη : 0 < η) :
    ∃ C ≥ 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
      W1p.sumNorm (Wkp.lowerOrder 1 u) ≤ η * Wkp.sumNormTwo u + C * ‖Wkp.value 2 u‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    Wkp.exists_norm_lowerOrder_le_interval (a := a) (b := b) (p := p) hp hab (η := η / 2)
      (half_pos hη)
  refine ⟨2 * C, by positivity, fun u ↦ ?_⟩
  have h1 : W1p.sumNorm (Wkp.lowerOrder 1 u) ≤ 2 * ‖Wkp.lowerOrder 1 u‖ :=
    W1p.sumNorm_le_two_mul_norm _
  have h2 : ‖Wkp.lowerOrder 1 u‖ ≤ (η / 2) * ‖u‖ + C * ‖Wkp.value 2 u‖ := hbound u
  have h3 : ‖u‖ ≤ Wkp.sumNormTwo u := Wkp.norm_le_sumNormTwo u
  have h4 : η * ‖u‖ ≤ η * Wkp.sumNormTwo u := mul_le_mul_of_nonneg_left h3 hη.le
  linarith

end EhrlingAndSumNorm

/-! ### Section 3: Continuous first derivative of `W^{2,p}(a, b)` and jump obstruction -/

section SecondOrderC1

/-- Evaluating a continuous linear endomorphism of `ℝ` at `1` identifies `ℝ →L[ℝ] ℝ` with `ℝ`. -/
private def evalOneCLM : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

private lemma evalOneCLM_apply (A : ℝ →L[ℝ] ℝ) : evalOneCLM A = A 1 := (rfl)

/-- Helper: in 1D, `W1p.gradient (Wkp.lowerOrder 1 u)` and `x ↦ Wkp.iteratedGradient 1 u x 1`
form an element of `W^{1,p}(a, b)`. -/
private def derivW1pFun {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  let g : Lp ℝ p (volume.restrict (Ioo a b)) := W1p.gradient (Wkp.lowerOrder 1 u)
  let h : Lp ℝ p (volume.restrict (Ioo a b)) :=
    evalOneCLM.compLpL p (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 1 u)
  have hweak : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g (fun x ↦ innerSL ℝ (h x)) := by
    have hH := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [Wkp.iteratedGradient_zero] at hH
    refine hH.congr_ae_deriv ?_
    filter_upwards [evalOneCLM.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
      (Wkp.iteratedGradient 1 u)] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hx, evalOneCLM_apply, innerSL_apply_apply, real_inner_eq_re_inner, RCLike.re_to_real]
    have hv : Wkp.iteratedGradient 1 u x v = v * Wkp.iteratedGradient 1 u x 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 1 u x) v (1 : ℝ)
    rw [hv]
    simp
  W1p.mk g h hweak

private lemma value_derivW1pFun {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    W1p.value (derivW1pFun u) = W1p.gradient (Wkp.lowerOrder 1 u) :=
  W1p.value_mk _ _ _

private lemma gradient_derivW1pFun {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    W1p.gradient (derivW1pFun u) =
      evalOneCLM.compLpL p (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 1 u) :=
  W1p.gradient_mk _ _ _

/-- The continuous linear first-derivative map `W^{2,p}(a, b) →L[ℝ] W^{1,p}(a, b)` sending
`u` to its weak first derivative `u' ∈ W^{1,p}(a, b)` with weak gradient `u''(·)(1)`. -/
def Wkp.derivW1pL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  LinearMap.mkContinuous
    { toFun := derivW1pFun
      map_add' := fun u v ↦ by
        apply W1p.ext_value
        rw [value_derivW1pFun (u + v), map_add, value_derivW1pFun u, value_derivW1pFun v,
          ← Wkp.firstOrder_one (u + v), ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v,
          ← Wkp.firstOrderL_apply 1 (u + v), ← Wkp.firstOrderL_apply 1 u,
          ← Wkp.firstOrderL_apply 1 v, map_add, map_add]
      map_smul' := fun c u ↦ by
        apply W1p.ext_value
        rw [RingHom.id_apply, value_derivW1pFun (c • u), map_smul, value_derivW1pFun u,
          ← Wkp.firstOrder_one (c • u), ← Wkp.firstOrder_one u,
          ← Wkp.firstOrderL_apply 1 (c • u), ← Wkp.firstOrderL_apply 1 u, map_smul, map_smul] }
    2 fun u ↦ by
      have h1 : ‖W1p.value (derivW1pFun u)‖ ≤ ‖u‖ := by
        rw [value_derivW1pFun]
        exact (W1p.norm_gradient_le (Wkp.lowerOrder 1 u)).trans (Wkp.norm_lowerOrder_le 1 u)
      have h2 : ‖W1p.gradient (derivW1pFun u)‖ ≤ ‖u‖ := by
        rw [gradient_derivW1pFun]
        have hop : ‖evalOneCLM‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
          rw [one_mul, evalOneCLM_apply]
          simpa using A.le_opNorm (1 : ℝ)
        have hcomp : ‖evalOneCLM.compLpL p (volume.restrict (Ioo a b))‖ ≤ 1 :=
          (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := volume.restrict (Ioo a b))
            (L := evalOneCLM)).trans hop
        calc
          ‖evalOneCLM.compLpL p (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 1 u)‖
              ≤ ‖evalOneCLM.compLpL p (volume.restrict (Ioo a b))‖ *
                  ‖Wkp.iteratedGradient 1 u‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖Wkp.iteratedGradient 1 u‖ :=
            mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)
          _ = ‖Wkp.iteratedGradient 1 u‖ := one_mul _
          _ ≤ ‖u‖ := Wkp.norm_iteratedGradient_le 1 u
      change ‖derivW1pFun u‖ ≤ 2 * ‖u‖
      have hsum := W1p.norm_le_norm_value_add_norm_gradient (derivW1pFun u)
      linarith

section DerivRepresentative

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `L^p` value of `Wkp.derivW1pL a b p u` is `W1p.gradient (Wkp.lowerOrder 1 u)`. -/
theorem Wkp.value_derivW1pL (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    W1p.value (Wkp.derivW1pL a b p u) = W1p.gradient (Wkp.lowerOrder 1 u) :=
  value_derivW1pFun u

/-- Almost everywhere on `(a, b)`, the weak gradient of `Wkp.derivW1pL a b p u` equals
`x ↦ Wkp.iteratedGradient 1 u x 1`. -/
theorem Wkp.gradient_derivW1pL_ae (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    (W1p.gradient (Wkp.derivW1pL a b p u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  change (W1p.gradient (derivW1pFun u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] _
  rw [gradient_derivW1pFun]
  exact evalOneCLM.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (Wkp.iteratedGradient 1 u)

/-- The operator norm of `Wkp.derivW1pL` is at most `2`. -/
theorem Wkp.norm_derivW1pL_le : ‖Wkp.derivW1pL a b p‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- The continuous linear map taking `u ∈ W^{2,p}(a, b)` to the unique continuous representative
on `[a, b]` of its weak first derivative. -/
def Wkp.derivIntervalRepresentativeL (hab : a < b) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL (p := p) hab).comp (Wkp.derivW1pL a b p)

/-- Definitional formula for `Wkp.derivIntervalRepresentativeL`. -/
theorem Wkp.derivIntervalRepresentativeL_def (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.derivIntervalRepresentativeL hab u =
      W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b p u) := (rfl)

/-- Almost everywhere on `(a, b)`, the weak first derivative of `u ∈ W^{2,p}(a, b)` agrees with
`Wkp.derivIntervalRepresentativeL hab u`. -/
theorem Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le t) := by
  rw [Wkp.derivIntervalRepresentativeL_def, ← Wkp.value_derivW1pL u]
  exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b p u)

/-- **Classical differentiability of the canonical representative of `u ∈ W^{2,p}(a, b)`.**
At every `x ∈ (a, b)`, the canonical representative of `u` extended constantly outside `[a, b]`
has classical derivative `Wkp.derivIntervalRepresentativeL hab u ⟨x, Ioo_subset_Icc_self hx⟩`. -/
theorem Wkp.hasDerivAt_intervalRepresentativeL (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt
      (fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t))
      (Wkp.derivIntervalRepresentativeL hab u ⟨x, Ioo_subset_Icc_self hx⟩) x := by
  set F : ℝ → ℝ :=
    fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t)
  set G : ℝ → ℝ := fun t ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le t)
  have hGcont : Continuous G :=
    (Wkp.derivIntervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hGae := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u
  have hprim : HasDerivAt (fun t ↦ F a + ∫ s in a..t, G s) (G x) x := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hGcont.intervalIntegrable a x)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 x)) hGcont.continuousAt
    simpa using h1.const_add (F a)
  have hEq : F =ᶠ[𝓝 x] fun t ↦ F a + ∫ s in a..t, G s := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.lowerOrder 1 u)
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, Ioo_subset_Icc_self ht⟩
    have hint : ∫ s in a..t, (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) s = ∫ s in a..t, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hGae
      filter_upwards [hae] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI
      exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    have hFa : F a = W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u)
        ⟨a, left_mem_Icc.2 hab.le⟩ := by
      simp only [F, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
    have hFt : F t = W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u)
        ⟨t, Ioo_subset_Icc_self ht⟩ := by
      simp only [F, projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
    linarith [hftc, hint, hFa, hFt]
  have hGx : G x = Wkp.derivIntervalRepresentativeL hab u ⟨x, Ioo_subset_Icc_self hx⟩ := by
    simp only [G, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]
  rw [← hGx]
  exact hprim.congr_of_eventuallyEq hEq

/-- **Continuously differentiable representative of `u ∈ W^{2,p}(a, b)`.**
The canonical continuous representative of `u` (extended constantly outside `[a, b]`) is `C¹`
on `(a, b)`. -/
theorem Wkp.contDiffOn_intervalRepresentativeL (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ContDiffOn ℝ 1
      (fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t))
      (Ioo a b) := by
  set F : ℝ → ℝ :=
    fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t)
  set G : ℝ → ℝ := fun t ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le t)
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx ↦
    (Wkp.hasDerivAt_intervalRepresentativeL hab u hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]
  have hGcont : ContinuousOn G (Ioo a b) :=
    ((Wkp.derivIntervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
  refine hGcont.congr fun x hx ↦ ?_
  have hd := (Wkp.hasDerivAt_intervalRepresentativeL hab u hx).deriv
  simpa only [G, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)] using hd

/-- **Interior derivative-jump obstruction for `W^{2,p}(a, b)`.**
If `a < c < b` and `g : ℝ → ℝ` is continuous on `(a, c)` and on `(c, b)` with distinct left and
right derivative limits `L₁ ≠ L₂` at `c`, then `g` does not agree almost everywhere on `(a, b)`
with any element of `W^{2,p}(a, b)`. -/
theorem Wkp.not_exists_value_ae_eq_of_deriv_jump {c L₁ L₂ : ℝ} (hac : a < c) (hcb : c < b)
    {g : ℝ → ℝ} (hgL : ContinuousOn g (Ioo a c)) (hgR : ContinuousOn g (Ioo c b))
    (hL₁ : Tendsto (deriv g) (𝓝[<] c) (𝓝 L₁)) (hL₂ : Tendsto (deriv g) (𝓝[>] c) (𝓝 L₂))
    (hne : L₁ ≠ L₂) :
    ¬ ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo a b)] g := by
  rintro ⟨u, hu⟩
  have hab : a < b := hac.trans hcb
  set F : ℝ → ℝ :=
    fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t)
  set G : ℝ → ℝ := fun t ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le t)
  have hFu : (W1p.value (Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] F :=
    W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 u)
  rw [Wkp.value_lowerOrder_one] at hFu
  have hFg : F =ᵐ[volume.restrict (Ioo a b)] g := hFu.symm.trans hu
  have hFcont : Continuous F :=
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u)).continuous.comp continuous_projIcc
  have hGcont : Continuous G :=
    (Wkp.derivIntervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hEqL : EqOn F g (Ioo a c) := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hcb.le) hFg) isOpen_Ioo
    hFcont.continuousOn hgL
  have hEqR : EqOn F g (Ioo c b) := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hac.le) hFg) isOpen_Ioo
    hFcont.continuousOn hgR
  have hderivEqL : ∀ x ∈ Ioo a c, deriv g x = G x := fun x hx ↦ by
    have hnhds : g =ᶠ[𝓝 x] F := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
      fun t ht ↦ (hEqL ht).symm
    have hdF := (Wkp.hasDerivAt_intervalRepresentativeL hab u ⟨hx.1, hx.2.trans hcb⟩).deriv
    rw [hnhds.deriv_eq, hdF]
    simp only [G, projIcc_of_mem hab.le (Ioo_subset_Icc_self ⟨hx.1, hx.2.trans hcb⟩)]
  have hderivEqR : ∀ x ∈ Ioo c b, deriv g x = G x := fun x hx ↦ by
    have hnhds : g =ᶠ[𝓝 x] F := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
      fun t ht ↦ (hEqR ht).symm
    have hdF := (Wkp.hasDerivAt_intervalRepresentativeL hab u ⟨hac.trans hx.1, hx.2⟩).deriv
    rw [hnhds.deriv_eq, hdF]
    simp only [G, projIcc_of_mem hab.le (Ioo_subset_Icc_self ⟨hac.trans hx.1, hx.2⟩)]
  have hGcL : Tendsto (deriv g) (𝓝[<] c) (𝓝 (G c)) := by
    refine (hGcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hac] with x hx
    exact (hderivEqL x hx).symm
  have hGcR : Tendsto (deriv g) (𝓝[>] c) (𝓝 (G c)) := by
    refine (hGcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hcb] with x hx
    exact (hderivEqR x hx).symm
  have h1 : L₁ = G c := tendsto_nhds_unique hL₁ hGcL
  have h2 : L₂ = G c := tendsto_nhds_unique hL₂ hGcR
  exact hne (h1.trans h2.symm)

end DerivRepresentative

end SecondOrderC1

/-! ### Section 4: Sharp `W^{1,1}(a, b) → L^\infty` bound and `BV([a, b))` embedding -/

section W11ToBV

variable {a b : ℝ}

/-- **Sharp `L^\infty([a, b])` bound for `W^{1,1}(a, b)`.**
For `a < b` and `u ∈ W^{1,1}(a, b)`, every point `t ∈ [a, b]` satisfies
`|u(t)| ≤ (b - a)⁻¹ ‖u‖_{L¹(a, b)} + ‖u'‖_{L¹(a, b)}`. -/
theorem W1p.abs_intervalRepresentativeL_le_one (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1) (t : Icc a b) :
    |W1p.intervalRepresentativeL hab u t| ≤
      (b - a)⁻¹ * ‖W1p.value u‖ + ‖W1p.gradient u‖ := by
  have hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (W1p.value u) (W1p.gradient u) 1 := by
    simpa using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have h := hw.norm_le_setAverage_add_integral hab
    (memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient u)))
    ((W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn
    (W1p.value_ae_eq_intervalRepresentativeL hab u) t.property
  have hval : ∫ s in Ioo a b, |W1p.value u s| = ‖W1p.value u‖ := by
    simpa only [Opens.coe_mk, Real.norm_eq_abs] using (L1.norm_eq_integral_norm (W1p.value u)).symm
  have hgrad : ∫ s in Ioo a b, |W1p.gradient u s| = ‖W1p.gradient u‖ := by
    simpa only [Opens.coe_mk, Real.norm_eq_abs] using
      (L1.norm_eq_integral_norm (W1p.gradient u)).symm
  simp only [Function.comp_apply, projIcc_of_mem hab.le t.property, setAverage_eq,
    smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), Real.norm_eq_abs] at h
  rwa [hval, hgrad] at h

/-- Pointwise variation bound for the continuous representative of `u ∈ W^{1,1}(a, b)` on
`Set.Ico a b`. -/
private lemma eVariationOn_intervalRepresentativeL_Ico_le (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1) :
    eVariationOn
      (fun x : Ico a b ↦ W1p.intervalRepresentativeL hab u ⟨x.val, Ico_subset_Icc_self x.property⟩)
      univ ≤ ENNReal.ofReal ‖W1p.gradient u‖ := by
  have hgrad_int : IntegrableOn (W1p.gradient u : ℝ → ℝ) (Ioo a b) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient u))
  have hgrad_norm : ∫ s in Ioo a b, ‖W1p.gradient u s‖ = ‖W1p.gradient u‖ :=
    (L1.norm_eq_integral_norm (W1p.gradient u)).symm
  refine iSup_le fun ⟨n, x, hxmono, _⟩ ↦ ?_
  have hle_real : ∀ i ∈ Finset.range n,
      ‖W1p.intervalRepresentativeL hab u ⟨(x (i + 1)).val, Ico_subset_Icc_self (x (i +
          1)).property⟩ -
        W1p.intervalRepresentativeL hab u ⟨(x i).val, Ico_subset_Icc_self (x i).property⟩‖ ≤
      ∫ s in Ioc (x i).val (x (i + 1)).val, ‖W1p.gradient u s‖ := by
    intro i _
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨(x i).val, Ico_subset_Icc_self (x i).property⟩ ⟨(x (i +
          1)).val, Ico_subset_Icc_self (x (i + 1)).property⟩
    have hle : (x i).val ≤ (x (i + 1)).val := hxmono (Nat.le_succ i)
    rw [← hftc, intervalIntegral.integral_of_le hle]
    exact norm_integral_le_integral_norm _
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint
      (fun i ↦ Ioc (x i).val (x (i + 1)).val) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.2 fun s hsi hsj ↦ ?_
      have hmid : (x (i + 1)).val ≤ (x j).val := hxmono (Nat.succ_le_of_lt hlt)
      linarith [hsi.2, hsj.1]
    · refine Set.disjoint_left.2 fun s hsi hsj ↦ ?_
      have hmid : (x (j + 1)).val ≤ (x i).val := hxmono (Nat.succ_le_of_lt hgt)
      linarith [hsj.2, hsi.1]
  have hsub : ∀ i ∈ Finset.range n, Ioc (x i).val (x (i + 1)).val ⊆ Ioo a b := fun i _ s hs ↦
    ⟨lt_of_le_of_lt (x i).property.1 hs.1, lt_of_le_of_lt hs.2 (x (i + 1)).property.2⟩
  have hsum_le : ∑ i ∈ Finset.range n,
      ‖W1p.intervalRepresentativeL hab u ⟨(x (i + 1)).val, Ico_subset_Icc_self (x (i +
          1)).property⟩ -
        W1p.intervalRepresentativeL hab u ⟨(x i).val, Ico_subset_Icc_self (x i).property⟩‖ ≤
      ‖W1p.gradient u‖ := by
    calc
      ∑ i ∈ Finset.range n,
          ‖W1p.intervalRepresentativeL hab u ⟨(x (i + 1)).val, Ico_subset_Icc_self (x (i +
              1)).property⟩ -
            W1p.intervalRepresentativeL hab u ⟨(x i).val, Ico_subset_Icc_self (x i).property⟩‖
          ≤ ∑ i ∈ Finset.range n, ∫ s in Ioc (x i).val (x (i + 1)).val, ‖W1p.gradient u s‖ :=
        Finset.sum_le_sum hle_real
      _ = ∫ s in ⋃ i ∈ Finset.range n, Ioc (x i).val (x (i + 1)).val, ‖W1p.gradient u s‖ := by
        rw [integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ioc) hdisj
          (fun i hi ↦ (hgrad_int.mono_set (hsub i hi)).norm)]
      _ ≤ ∫ s in Ioo a b, ‖W1p.gradient u s‖ :=
        setIntegral_mono_set hgrad_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun s hs ↦ by
            obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.mp hs
            exact hsub i hi hsi)
      _ = ‖W1p.gradient u‖ := hgrad_norm
  calc
    ∑ i ∈ Finset.range n,
        edist
          (W1p.intervalRepresentativeL hab u ⟨(x (i + 1)).val, Ico_subset_Icc_self (x (i +
              1)).property⟩)
          (W1p.intervalRepresentativeL hab u ⟨(x i).val, Ico_subset_Icc_self (x i).property⟩)
        = ∑ i ∈ Finset.range n,
          ENNReal.ofReal
            ‖W1p.intervalRepresentativeL hab u ⟨(x (i + 1)).val, Ico_subset_Icc_self (x (i +
                1)).property⟩ -
              W1p.intervalRepresentativeL hab u ⟨(x i).val, Ico_subset_Icc_self
                  (x i).property⟩‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [edist_dist, dist_eq_norm]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ‖W1p.intervalRepresentativeL hab u ⟨(x (i + 1)).val, Ico_subset_Icc_self (x (i +
              1)).property⟩ -
            W1p.intervalRepresentativeL hab u ⟨(x i).val, Ico_subset_Icc_self
                (x i).property⟩‖) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    _ ≤ ENNReal.ofReal ‖W1p.gradient u‖ := ENNReal.ofReal_le_ofReal hsum_le

/-- The continuous linear embedding `W^{1,1}(a, b) →L[ℝ] BoundedVariationFun (Set.Ico a b) ℝ`
sending `u` to the restriction of its continuous representative to `[a, b)`. -/
def W1p.toBoundedVariationFunL (hab : a < b) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1 →L[ℝ] BoundedVariationFun (Ico a b) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun x : Ico a b ↦ W1p.intervalRepresentativeL hab u ⟨x.val, Ico_subset_Icc_self
            x.property⟩,
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (eVariationOn_intervalRepresentativeL_Ico_le hab u)⟩
      map_add' := fun u v ↦ by
        ext x
        change W1p.intervalRepresentativeL hab (u + v) ⟨x.val, Ico_subset_Icc_self x.property⟩ =
          W1p.intervalRepresentativeL hab u ⟨x.val, Ico_subset_Icc_self x.property⟩ +
            W1p.intervalRepresentativeL hab v ⟨x.val, Ico_subset_Icc_self x.property⟩
        rw [map_add, add_apply]
      map_smul' := fun c u ↦ by
        ext x
        change W1p.intervalRepresentativeL hab (c • u) ⟨x.val, Ico_subset_Icc_self x.property⟩ =
          c • W1p.intervalRepresentativeL hab u ⟨x.val, Ico_subset_Icc_self x.property⟩
        rw [map_smul, smul_apply] }
    ((b - a)⁻¹ + 2) fun u ↦ by
      let f : BoundedVariationFun (Ico a b) ℝ :=
        ⟨fun x : Ico a b ↦ W1p.intervalRepresentativeL hab u ⟨x.val, Ico_subset_Icc_self
            x.property⟩,
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (eVariationOn_intervalRepresentativeL_Ico_le hab u)⟩
      change ‖f‖ ≤ ((b - a)⁻¹ + 2) * ‖u‖
      rw [BoundedVariationFun.norm_def]
      have hL : 0 < b - a := sub_pos.2 hab
      have hsup : f.supNorm ≤ (b - a)⁻¹ * ‖W1p.value u‖ + ‖W1p.gradient u‖ :=
        (BoundedVariationFun.supNorm_le_iff (by positivity)).2 fun x ↦ by
          change ‖W1p.intervalRepresentativeL hab u ⟨x.val, Ico_subset_Icc_self x.property⟩‖ ≤ _
          rw [Real.norm_eq_abs]
          exact W1p.abs_intervalRepresentativeL_le_one hab u ⟨x.val, Ico_subset_Icc_self x.property⟩
      have hvar : f.variation ≤ ‖W1p.gradient u‖ :=
        ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
          (eVariationOn_intervalRepresentativeL_Ico_le hab u)
      have hv : ‖W1p.value u‖ ≤ ‖u‖ := W1p.norm_value_le u
      have hg : ‖W1p.gradient u‖ ≤ ‖u‖ := W1p.norm_gradient_le u
      have h1 : (b - a)⁻¹ * ‖W1p.value u‖ ≤ (b - a)⁻¹ * ‖u‖ :=
        mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hL.le)
      linarith

/-- Pointwise evaluation of `W1p.toBoundedVariationFunL hab u`. -/
theorem W1p.toBoundedVariationFunL_apply (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1) (x : Ico a b) :
    W1p.toBoundedVariationFunL hab u x =
      W1p.intervalRepresentativeL hab u ⟨x.val, Ico_subset_Icc_self x.property⟩ := (rfl)

/-- The total variation of `W1p.toBoundedVariationFunL hab u` on `[a, b)` is at most
`‖W1p.gradient u‖`. -/
theorem W1p.variation_toBoundedVariationFunL_le (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1) :
    (W1p.toBoundedVariationFunL hab u).variation ≤ ‖W1p.gradient u‖ :=
  ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
    (eVariationOn_intervalRepresentativeL_Ico_le hab u)

/-- Extended by `0` outside `[a, b)`, `W1p.toBoundedVariationFunL hab u` agrees almost everywhere
on `(a, b)` with `W1p.value u`. -/
theorem W1p.toBoundedVariationFunL_ae_eq_value (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1) :
    (fun x ↦ if hx : x ∈ Ico a b then W1p.toBoundedVariationFunL hab u ⟨x, hx⟩ else 0) =ᵐ[
      volume.restrict (Ioo a b)] W1p.value u := by
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u,
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  have hxIco : x ∈ Ico a b := Ioo_subset_Ico_self hxI
  simp only [hxIco, ↓reduceDIte, W1p.toBoundedVariationFunL_apply]
  rw [hx, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI)]

/-- The continuous linear embedding `W1p.toBoundedVariationFunL hab` is injective. -/
theorem W1p.toBoundedVariationFunL_injective (hab : a < b) :
    Function.Injective (W1p.toBoundedVariationFunL hab) := by
  intro u v h
  apply W1p.ext_value
  apply Lp.ext
  have h1 := W1p.toBoundedVariationFunL_ae_eq_value hab u
  have h2 := W1p.toBoundedVariationFunL_ae_eq_value hab v
  filter_upwards [h1, h2] with x hx1 hx2
  rw [← hx1, ← hx2, h]

end W11ToBV

/-! ### Section 5: One-dimensional `W^{2,p}(a, b)` constructors -/

section Constructors

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **One-dimensional `W^{2,p}(a, b)` constructor from scalar weak derivatives.**
Given `u, u', u'' ∈ L^p(a, b)` with `u' = ∂u` and `u'' = ∂u'` weakly on `(a, b)`, there exists
`w ∈ W^{2,p}(a, b)` whose value, weak first derivative, and weak second derivative agree almost
everywhere on `(a, b)` with `u`, `u'`, and `u''`. -/
theorem Wkp.exists_two_of_hasWeakLineDerivOn {u u' u'' : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hu' : MemLp u' p (volume.restrict (Ioo a b)))
    (hu'' : MemLp u'' p (volume.restrict (Ioo a b)))
    (hd₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hd₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u' u'' 1) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
      Wkp.value 2 w =ᵐ[volume.restrict (Ioo a b)] u ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u' ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo a b)] u'' := by
  have hF₁ : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (hu.toLp u)
      (fun x ↦ innerSL ℝ (hu'.toLp u' x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hd₁.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hu'.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  let w₁ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p := W1p.mk (hu.toLp u) (hu'.toLp u') hF₁
  have hw₁_val : W1p.value w₁ = hu.toLp u := W1p.value_mk _ _ _
  have hw₁_grad : W1p.gradient w₁ = hu'.toLp u' := W1p.gradient_mk _ _ _
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let D : Lp (ℝ →L[ℝ] ℝ) p (volume.restrict (Ioo a b)) :=
    smulOne.compLpL p (volume.restrict (Ioo a b)) (hu''.toLp u'')
  have hDae : (D : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u'' x) := by
    filter_upwards [smulOne.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p) (hu''.toLp u''),
      hu''.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    rfl
  have hF₂ : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (Wkp.iteratedGradient 0 (w₁ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1)) D := by
    rw [Wkp.iteratedGradient_zero (w₁ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1), hw₁_grad]
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hd₂.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hu'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hDae] with x hx
    rw [hx]
    simp [Pi.smul_apply, smul_eq_mul]
  let w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 := Wkp.mk 0 w₁ D hF₂
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [Wkp.value_mk 0 w₁ D hF₂, Wkp.value_one w₁, hw₁_val]
    exact hu.coeFn_toLp
  · rw [Wkp.lowerOrder_mk 0 w₁ D hF₂, hw₁_grad]
    exact hu'.coeFn_toLp
  · rw [Wkp.iteratedGradient_mk 0 w₁ D hF₂]
    filter_upwards [hDae] with x hx
    rw [hx]
    change (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • u'' x = u'' x
    simp

/-- **Classical `C²(a, b)` constructor for `W^{2,p}(a, b)`.**
If `u ∈ C²(a, b)` and `u`, `deriv u`, `iteratedDeriv 2 u` all lie in `L^p(a, b)`, then there
exists `w ∈ W^{2,p}(a, b)` whose value, weak first derivative, and weak second derivative agree
almost everywhere on `(a, b)` with `u`, `deriv u`, and `iteratedDeriv 2 u`. -/
theorem Wkp.exists_two_of_contDiffOn {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ioo a b))
    (h0 : MemLp u p (volume.restrict (Ioo a b)))
    (h1 : MemLp (deriv u) p (volume.restrict (Ioo a b)))
    (h2 : MemLp (iteratedDeriv 2 u) p (volume.restrict (Ioo a b))) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
      Wkp.value 2 w =ᵐ[volume.restrict (Ioo a b)] u ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv u ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 2 u := by
  have hd₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u (deriv u) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hu.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      ((hu.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).locallyIntegrableOn
        measurableSet_Ioo) fun x hx ↦ ?_
    have hdiff : DifferentiableAt ℝ u x :=
      ((hu x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt (by norm_num)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (deriv u) (iteratedDeriv 2 u) 1 := by
    have hdu : ContDiffOn ℝ 1 (deriv u) (Ioo a b) :=
      hu.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hiter : EqOn (iteratedDeriv 2 u) (deriv (deriv u)) (Ioo a b) := fun x _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hloc₂ : LocallyIntegrableOn (iteratedDeriv 2 u) (Ioo a b) volume :=
      ((hdu.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).congr hiter).locallyIntegrableOn
        measurableSet_Ioo
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hdu.continuousOn.locallyIntegrableOn measurableSet_Ioo) hloc₂ fun x hx ↦ ?_
    have hdiff : DifferentiableAt ℝ (deriv u) x :=
      ((hdu x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
    rw [hiter hx]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  exact Wkp.exists_two_of_hasWeakLineDerivOn h0 h1 h2 hd₁ hd₂

end Constructors

/-! ### Section 6: Nontrivial positive and negative witnesses on `(0, 1)` -/

section Witnesses

/-- **Positive witness on `(0, 1)`:** the quadratic function `x ↦ x ^ 2` defines a nontrivial
element of `W^{2,1}(0, 1)` with value `x ^ 2`, first derivative `2 * x`, and second derivative
`2`. -/
theorem Wkp.exists_two_sq_Ioo :
    ∃ w : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1 2,
      w ≠ 0 ∧
      Wkp.value 2 w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ x ^ 2) ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x ↦ 2 * x) ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun _ ↦ 2) := by
  have hu : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 2) (Ioo 0 1) :=
    (contDiff_id.pow 2).contDiffOn
  have hderiv : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
    ext x
    simp
  have hderiv2 : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) = fun _ ↦ 2 := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    simp
  have h0 : MemLp (fun x : ℝ ↦ x ^ 2) 1 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuous_id.pow 2).continuousOn : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Icc 0 1))
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 1
  have h1 : MemLp (deriv fun x : ℝ ↦ x ^ 2) 1 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hderiv]
    exact ((continuous_const.mul continuous_id).continuousOn :
      ContinuousOn (fun x : ℝ ↦ 2 * x) (Icc 0 1)).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 1
  have h2 : MemLp (iteratedDeriv 2 fun x : ℝ ↦ x ^ 2) 1 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hderiv2]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ))
      (Icc 0 1)).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 1
  obtain ⟨w, hw0, hw1, hw2⟩ := Wkp.exists_two_of_contDiffOn hu h0 h1 h2
  rw [hderiv] at hw1
  rw [hderiv2] at hw2
  refine ⟨w, ?_, hw0, hw1, hw2⟩
  intro hzero
  have h0ae : Wkp.value 2 w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ) := by
    rw [hzero, ← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 1 _
  have hsq0 : (fun x : ℝ ↦ x ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ) :=
    hw0.symm.trans h0ae
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_restrict_neBot.2 (by simp)
  obtain ⟨x, hx0, hxI⟩ := (hsq0.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hx0' : x ^ 2 = 0 := hx0
  have hpos : (0 : ℝ) < x ^ 2 := sq_pos_of_pos hxI.1
  linarith

/-- **Positive `W^{1,1}` witness:** the piecewise-linear ramp `x ↦ max (1 / 2 - x) 0` belongs
to `W^{1,1}(0, 1)`. -/
theorem W1p.exists_value_ae_eq_ramp_Ioo :
    ∃ u : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1,
      W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ max (1 / 2 - x) 0 := by
  let g : ℝ → ℝ := fun x ↦ max (1 / 2 - x) 0
  let g' : ℝ → ℝ := fun x ↦ if x < 1 / 2 then -1 else 0
  have hg'_int : IntegrableOn g' (Ioo (0 : ℝ) 1) volume := by
    have hmeas : Measurable g' :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    refine Integrable.mono'
      (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤))
      hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [g']
    split_ifs <;> norm_num
  have hprim : ∀ t ∈ Ioo (0 : ℝ) 1, (1 / 2 : ℝ) + ∫ s in (0 : ℝ)..t, g' s = g t := by
    intro t ht
    have hI : IntervalIntegrable g' volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).2
        hg'_int).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
    rcases le_or_gt t (1 / 2) with hle | hgt
    · have hcongr' : ∫ s in (0 : ℝ)..t, g' s = -t := by
        have h1 : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) t → g' s = -1 := by
          filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
          rw [uIoc_of_le ht.1.le] at hs
          have hlt : s < 1 / 2 := lt_of_le_of_ne (hs.2.trans hle) hne
          exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        rw [intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hcongr']
      simp only [g, max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - t)]
      ring
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hI.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (Icc_subset_uIcc ⟨by norm_num, hgt.le⟩)))
        (hI.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨by norm_num, hgt.le⟩) right_mem_uIcc))
      have hleft : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), g' s = -(1 / 2 : ℝ) := by
        have h1 : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) (1 / 2 : ℝ) → g' s = -1 := by
          filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
          rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
          have hlt : s < 1 / 2 := lt_of_le_of_ne hs.2 hne
          exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        rw [intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hright : ∫ s in (1 / 2 : ℝ)..t, g' s = 0 := by
        have h2 : ∀ᵐ s ∂volume, s ∈ Ι (1 / 2 : ℝ) t → g' s = 0 := by
          filter_upwards with s hs
          rw [uIoc_of_le hgt.le] at hs
          exact ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h.le)
        rw [intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_zero]
      rw [← hsplit, hleft, hright]
      simp only [g, max_eq_right (by linarith : 1 / 2 - t ≤ 0)]
      ring
  have hweak : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g g' 1 := by
    have h0 := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      (v := (1 : ℝ)) (1 / 2 : ℝ)).add (hasWeakLineDerivOn_intervalIntegral_left hg'_int)
    refine (h0.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add g'))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hprim t ht
  have hg_memLp : MemLp g 1 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (((continuous_const.sub continuous_id).max continuous_const).continuousOn :
      ContinuousOn g (Icc 0 1)).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 1
  have hg'_memLp : MemLp g' 1 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_one_iff_integrable.mpr hg'_int
  have hF : HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g
      (fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv := hweak.smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    refine hv.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [Pi.smul_apply, smul_eq_mul]
  have hD_memLp : MemLp (fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' x)) 1
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).comp_memLp' hg'_memLp
  obtain ⟨u, hu, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hg_memLp hD_memLp hF
  exact ⟨u, hu⟩

/-- **Negative `W^{2,1}` witness:** the piecewise-linear ramp `x ↦ max (1 / 2 - x) 0` does NOT
belong to `W^{2,1}(0, 1)`, by `Wkp.not_exists_value_ae_eq_of_deriv_jump` at `c = 1 / 2`. -/
theorem Wkp.not_exists_two_ramp_Ioo :
    ¬ ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1 2,
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ max (1 / 2 - x) 0 := by
  let g : ℝ → ℝ := fun x ↦ max (1 / 2 - x) 0
  have hg_cont : Continuous g := (continuous_const.sub continuous_id).max continuous_const
  have hL : Tendsto (deriv g) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (-1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1 / 2)
    have heq : g =ᶠ[𝓝 x] fun t ↦ 1 / 2 - t := by
      filter_upwards [Iio_mem_nhds hx] with t (ht : t < 1 / 2)
      exact max_eq_left (by linarith)
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t) (-1) x := (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
    exact hd.deriv.symm
  have hR : Tendsto (deriv g) (𝓝[>] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 / 2 < x)
    have heq : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with t (ht : 1 / 2 < t)
      exact max_eq_right (by linarith)
    rw [heq.deriv_eq, deriv_const]
  exact Wkp.not_exists_value_ae_eq_of_deriv_jump (p := 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hg_cont.continuousOn hg_cont.continuousOn hL hR (by norm_num)

end Witnesses

end TauCeti

end
