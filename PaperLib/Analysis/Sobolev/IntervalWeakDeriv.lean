module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Higher-Order One-Dimensional Weak Derivatives, Traces, and `C^4` Lifting on `(a, b)`

This module develops one-dimensional bridge lemmas for `TauCeti`'s higher-order directional weak
derivative operators (`Wkp.lineDerivL`, `Wkp.iteratedLineDerivL`, `Wkp.iteratedLineDerivZeroL`,
and `Wkp.toOrderL`), the exact Pythagorean `H^2` norm identity, bounded endpoint trace functionals
up to order `3`, and classical `C^4([a, b])` / `C^4(ℝ)` lifting into
`W^{4,p}(a, b) = TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4` for `1 ≤ p ≤ ∞`.

## Main declarations

* `Sobolev.lineDerivL_zero_eq_gradient`, `Sobolev.lineDerivL_one_eq_derivW1pL`,
  `Sobolev.iteratedLineDerivZeroL_two_eq_gradient`, `Sobolev.iteratedLineDerivZeroL_four_eq`,
  `Sobolev.norm_iteratedLineDerivZeroL_two`, `Sobolev.norm_sq_h2_eq_pythagorean`: 1D
  identifications of `TauCeti.Wkp.lineDerivL` / `TauCeti.Wkp.iteratedLineDerivZeroL`, isometric
  norm identification with `Wkp.iteratedGradient 1`, and exact Pythagorean `H^2(a, b)`
  squared-norm identity.
* `Sobolev.traceLeft0L`, `Sobolev.traceRight0L`, `Sobolev.traceLeft1L`, `Sobolev.traceRight1L`,
  `Sobolev.trace4Left0L`, `Sobolev.trace4Right0L`, `Sobolev.trace4Left1L`,
  `Sobolev.trace4Right1L`, `Sobolev.trace4Left2L`, `Sobolev.trace4Right2L`,
  `Sobolev.trace4Left3L`, `Sobolev.trace4Right3L`: continuous linear endpoint trace functionals on
  `W^{2,p}(a, b)` and `W^{4,p}(a, b)`.
* `Sobolev.exists_four_of_contDiffOn_Icc`, `Sobolev.exists_four_of_contDiff`: classical
  `C^4([a, b])` and `C^4(ℝ)` lifting into `W^{4,p}(a, b)` matching all endpoint traces of orders
  `0..3` and the fourth derivative a.e. on `(a, b)`.

## References

* Julia Kalosha, Yevgeniia Yevgenieva, Alexander Zuyev, *Partial Stabilization of an Orbiting
  Satellite Model with a Flexible Attachment*, arXiv:2311.09691 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace Sobolev

open TauCeti

section GeneralP

variable (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- On `(a, b) ⊆ ℝ`, order-0 directional differentiation along `1` agrees with `W1p.gradient`. -/
theorem lineDerivL_zero_eq_gradient (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1) :
    Wkp.lineDerivL (1 : ℝ) 0 u = W1p.gradient u := by
  rw [Wkp.lineDerivL_zero_apply, Wkp.iteratedGradient_zero]
  apply Lp.ext
  filter_upwards [(innerSL ℝ (1 : ℝ)).coeFn_compLp (W1p.gradient u)] with x hx
  simp [hx]

/-- On `(a, b) ⊆ ℝ`, order-1 directional differentiation along `1` agrees with `Wkp.derivW1pL`. -/
theorem lineDerivL_one_eq_derivW1pL (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.lineDerivL (1 : ℝ) 1 u = Wkp.derivW1pL a b p u := by
  apply W1p.ext_value
  rw [← Wkp.value_one, Wkp.value_lineDerivL, Wkp.value_derivW1pL, Wkp.firstOrder_one]
  apply Lp.ext
  filter_upwards [(innerSL ℝ (1 : ℝ)).coeFn_compLp (W1p.gradient (Wkp.lowerOrder 1 u))] with x hx
  simp [hx]

/-- Identification of the scalar weak second derivative `Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ 1)`
with `W1p.gradient (Wkp.derivW1pL a b p u)`. -/
theorem iteratedLineDerivZeroL_two_eq_gradient (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u = W1p.gradient (Wkp.derivW1pL a b p u) := by
  rw [Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
    show Fin.tail (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) from rfl,
    Wkp.iteratedLineDerivZeroL_one, lineDerivL_one_eq_derivW1pL]
  exact lineDerivL_zero_eq_gradient a b p (Wkp.derivW1pL a b p u)

/-- Factorization of the fourth-order scalar weak derivative through the second-order `W^{2,p}`
operator `Wkp.iteratedLineDerivL 2 2 (fun _ ↦ 1)`. -/
theorem iteratedLineDerivZeroL_four_eq (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u =
      Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ))
        (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) := by
  rw [Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
    show Fin.tail (fun _ : Fin 4 ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) from rfl,
    Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
    show Fin.tail (fun _ : Fin 3 ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) from rfl,
    Wkp.iteratedLineDerivL_succ, ContinuousLinearMap.comp_apply,
    show Fin.tail (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) from rfl,
    Wkp.iteratedLineDerivL_one]

/-- Isometric identification of the scalar weak second derivative in `L^p(a, b)` with the
operator-valued weak Hessian in `L^p(a, b; ℝ →L[ℝ] ℝ)`. -/
theorem norm_iteratedLineDerivZeroL_two (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ‖Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u‖ = ‖Wkp.iteratedGradient 1 u‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u)) ?_
  filter_upwards [Wkp.iteratedLineDerivZeroL_succ_ae 1 (fun _ ↦ (1 : ℝ)) u] with x hx
  rw [hx, IteratedGradient.evalTupleL_succ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, IteratedGradient.evalTupleL_zero]
  simp only [Function.comp_apply, Fin.init_def, innerSL_apply_apply, RCLike.inner_apply,
    conj_trivial, mul_one, Real.norm_eq_abs]
  symm
  refine le_antisymm ?_ (by simpa using (Wkp.iteratedGradient 1 u x).le_opNorm (1 : ℝ))
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
  have hv : Wkp.iteratedGradient 1 u x v = v * Wkp.iteratedGradient 1 u x 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 1 u x) v (1 : ℝ)
  rw [hv, Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]

/-- Exact Pythagorean `H^2(a, b)` squared-norm decomposition at `p = 2`:
`‖u‖_{H²}² = ‖u‖_{L²}² + ‖u'‖_{L²}² + ‖D²_{L²} u‖_{L²}²`. -/
theorem norm_sq_h2_eq_pythagorean (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ‖u‖ ^ 2 = ‖Wkp.value 2 u‖ ^ 2 + ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2 +
      ‖Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u‖ ^ 2 := by
  rw [norm_iteratedLineDerivZeroL_two,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 u),
    Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, Wkp.value_lowerOrder_one]

end GeneralP

section TracesAndC4

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Left endpoint value trace `τ_a^0 : W^{2,p}(a, b) →L[ℝ] ℝ`. -/
def traceLeft0L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  ((ContinuousMap.evalCLM ℝ ⟨a, left_mem_Icc.2 hab.le⟩).comp
    (W1p.intervalRepresentativeL hab)).comp (Wkp.lowerOrderL 1)

/-- Right endpoint value trace `τ_b^0 : W^{2,p}(a, b) →L[ℝ] ℝ`. -/
def traceRight0L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  ((ContinuousMap.evalCLM ℝ ⟨b, right_mem_Icc.2 hab.le⟩).comp
    (W1p.intervalRepresentativeL hab)).comp (Wkp.lowerOrderL 1)

/-- Left endpoint first-derivative trace `τ_a^1 : W^{2,p}(a, b) →L[ℝ] ℝ`. -/
def traceLeft1L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨a, left_mem_Icc.2 hab.le⟩).comp (Wkp.derivIntervalRepresentativeL hab)

/-- Right endpoint first-derivative trace `τ_b^1 : W^{2,p}(a, b) →L[ℝ] ℝ`. -/
def traceRight1L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨b, right_mem_Icc.2 hab.le⟩).comp (Wkp.derivIntervalRepresentativeL hab)

/-- Order-0 left endpoint trace on `W^{4,p}(a, b)`. -/
def trace4Left0L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceLeft0L hab).comp (Wkp.toOrderL (by decide : 2 ≤ 4))

/-- Order-0 right endpoint trace on `W^{4,p}(a, b)`. -/
def trace4Right0L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceRight0L hab).comp (Wkp.toOrderL (by decide : 2 ≤ 4))

/-- Order-1 left endpoint trace on `W^{4,p}(a, b)`. -/
def trace4Left1L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceLeft1L hab).comp (Wkp.toOrderL (by decide : 2 ≤ 4))

/-- Order-1 right endpoint trace on `W^{4,p}(a, b)`. -/
def trace4Right1L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceRight1L hab).comp (Wkp.toOrderL (by decide : 2 ≤ 4))

/-- Order-2 left endpoint trace `u''(a)` on `W^{4,p}(a, b)`. -/
def trace4Left2L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceLeft0L hab).comp (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)))

/-- Order-2 right endpoint trace `u''(b)` on `W^{4,p}(a, b)`. -/
def trace4Right2L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceRight0L hab).comp (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)))

/-- Order-3 left endpoint trace `u'''(a)` on `W^{4,p}(a, b)`. -/
def trace4Left3L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceLeft1L hab).comp (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)))

/-- Order-3 right endpoint trace `u'''(b)` on `W^{4,p}(a, b)`. -/
def trace4Right3L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceRight1L hab).comp (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)))

/-- Evaluation formula for `traceLeft0L`. -/
theorem traceLeft0L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    traceLeft0L hab u =
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  change ContinuousMap.evalCLM ℝ ⟨a, left_mem_Icc.2 hab.le⟩
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrderL 1 u)) = _
  rw [ContinuousMap.evalCLM_apply, Wkp.lowerOrderL_apply]

/-- Evaluation formula for `traceRight0L`. -/
theorem traceRight0L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    traceRight0L hab u =
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  change ContinuousMap.evalCLM ℝ ⟨b, right_mem_Icc.2 hab.le⟩
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrderL 1 u)) = _
  rw [ContinuousMap.evalCLM_apply, Wkp.lowerOrderL_apply]

/-- Evaluation formula for `traceLeft1L`. -/
theorem traceLeft1L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    traceLeft1L hab u = Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `traceRight1L`. -/
theorem traceRight1L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    traceRight1L hab u = Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `trace4Left0L`. -/
theorem trace4Left0L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left0L hab u = W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (Wkp.toOrderL (by decide : 2 ≤ 4) u)) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  change traceLeft0L hab (Wkp.toOrderL (by decide : 2 ≤ 4) u) = _; rw [traceLeft0L_apply]

/-- Evaluation formula for `trace4Right0L`. -/
theorem trace4Right0L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Right0L hab u = W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (Wkp.toOrderL (by decide : 2 ≤ 4) u)) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  change traceRight0L hab (Wkp.toOrderL (by decide : 2 ≤ 4) u) = _; rw [traceRight0L_apply]

/-- Evaluation formula for `trace4Left1L`. -/
theorem trace4Left1L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left1L hab u = Wkp.derivIntervalRepresentativeL hab
      (Wkp.toOrderL (by decide : 2 ≤ 4) u) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `trace4Right1L`. -/
theorem trace4Right1L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Right1L hab u = Wkp.derivIntervalRepresentativeL hab
      (Wkp.toOrderL (by decide : 2 ≤ 4) u) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `trace4Left2L`. -/
theorem trace4Left2L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left2L hab u = W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u))
      ⟨a, left_mem_Icc.2 hab.le⟩ := by
  change traceLeft0L hab (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) = _
  rw [traceLeft0L_apply]

/-- Evaluation formula for `trace4Right2L`. -/
theorem trace4Right2L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Right2L hab u = W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u))
      ⟨b, right_mem_Icc.2 hab.le⟩ := by
  change traceRight0L hab (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) = _
  rw [traceRight0L_apply]

/-- Evaluation formula for `trace4Left3L`. -/
theorem trace4Left3L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left3L hab u = Wkp.derivIntervalRepresentativeL hab
      (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `trace4Right3L`. -/
theorem trace4Right3L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Right3L hab u = Wkp.derivIntervalRepresentativeL hab
      (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Factorization of `trace4Left0L` through `Wkp.toOrderL` and `traceLeft0L`. -/
theorem trace4Left0L_eq (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left0L hab u = traceLeft0L hab (Wkp.toOrderL (by decide : 2 ≤ 4) u) := by
  rfl

/-- Factorization of `trace4Left1L` through `Wkp.toOrderL` and `traceLeft1L`. -/
theorem trace4Left1L_eq (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left1L hab u = traceLeft1L hab (Wkp.toOrderL (by decide : 2 ≤ 4) u) := by
  rfl

/-- Factorization of `trace4Left2L` through `Wkp.iteratedLineDerivL 2 2` and `traceLeft0L`. -/
theorem trace4Left2L_eq (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left2L hab u = traceLeft0L hab (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) := by
  rfl

/-- Factorization of `trace4Left3L` through `Wkp.iteratedLineDerivL 2 2` and `traceLeft1L`. -/
theorem trace4Left3L_eq (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left3L hab u = traceLeft1L hab (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) := by
  rfl

/-- **Classical `C^4([a, b])` lifting to `W^{4,p}(a, b)`:** any function `f` of class `C^4` on
`[a, b]` lifts to an element `u ∈ W^{4,p}(a, b)` whose lower-order representatives agree everywhere
on `[a, b]` with `iteratedDerivWithin j f (Icc a b)` (`0 ≤ j ≤ 3`) and whose fourth weak
derivative agrees almost everywhere on `(a, b)` with `iteratedDerivWithin 4 f (Icc a b)`. -/
theorem exists_four_of_contDiffOn_Icc (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc a b)) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4,
      (∀ t : Icc a b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (Wkp.toOrderL (by decide : 2 ≤ 4) u)) t =
          iteratedDerivWithin 0 f (Icc a b) t.val) ∧
      (∀ t : Icc a b, Wkp.derivIntervalRepresentativeL hab (Wkp.toOrderL (by decide : 2 ≤ 4) u) t =
          iteratedDerivWithin 1 f (Icc a b) t.val) ∧
      (∀ t : Icc a b,
        W1p.intervalRepresentativeL hab
            (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u)) t =
          iteratedDerivWithin 2 f (Icc a b) t.val) ∧
      (∀ t : Icc a b,
        Wkp.derivIntervalRepresentativeL hab (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) t =
          iteratedDerivWithin 3 f (Icc a b) t.val) ∧
      (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDerivWithin 4 f (Icc a b) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  let d : ℕ → ℝ → ℝ := fun j ↦ iteratedDerivWithin j f (Icc a b)
  have hd_cont : ∀ j ≤ 4, ContinuousOn (d j) (Icc a b) := fun j hj ↦
    hf.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj) hud
  have hd_memLp : ∀ j ≤ 4, MemLp (d j) p (volume.restrict (Ioo a b)) := fun j hj ↦
    (hd_cont j hj).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self p
  have hf_open : ContDiffOn ℝ 4 f (Ioo a b) := hf.mono Ioo_subset_Icc_self
  have hd_open : ∀ j ≤ 4, EqOn (d j) (iteratedDeriv j f) (Ioo a b) := fun j hj x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hud
      ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by exact_mod_cast hj))
      (Ioo_subset_Icc_self hx)
  have hf_memLp : ∀ i ≤ 4, MemLp (iteratedFDeriv ℝ i f) p (volume.restrict (Ioo a b)) := by
    intro i hi
    have hi_deriv : MemLp (iteratedDeriv i f) p (volume.restrict (Ioo a b)) :=
      (hd_memLp i hi).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ hd_open i hi hx))
    rw [iteratedFDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℝ).toContinuousLinearMap.comp_memLp'
      hi_deriv
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    4 hf_open hf_memLp
  have hrep_mk : ∀ (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) (j : ℕ) (hj : j ≤ 4),
      (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv j f →
      W1p.intervalRepresentativeL hab w =
        ⟨fun t : Icc a b ↦ d j t.val, (hd_cont j hj).domRestrict⟩ := by
    intro w j hj hae
    refine (W1p.intervalRepresentativeL_eq_iff hab w _).2 ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
    exact ht.trans (hd_open j hj hmem).symm
  have hval0 : (W1p.value (Wkp.lowerOrder 1 (Wkp.toOrderL (by decide : 2 ≤ 4) u)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 0 f := by
    rw [Wkp.value_lowerOrder_one, Wkp.value_toOrderL, iteratedDeriv_zero]
    exact hu
  have hval1 : (W1p.value (Wkp.derivW1pL a b p (Wkp.toOrderL (by decide : 2 ≤ 4) u)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 1 f := by
    rw [← lineDerivL_one_eq_derivW1pL, ← Wkp.value_one,
      ← Wkp.toOrderL_lineDerivL (1 : ℝ) (by decide : 1 ≤ 3) u, Wkp.value_toOrderL]
    have h1 := Wkp.value_lineDerivL_ae_eq_of_contDiffOn 3 u (1 : ℝ)
      (hf_open.of_le (by norm_num)) hu
    filter_upwards [h1] with x hx
    rw [hx, iteratedDeriv_one]
    rfl
  have hval2 :
      (W1p.value (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 2 f := by
    rw [Wkp.value_lowerOrder_one]
    exact Wkp.value_iteratedLineDerivL_succ_ae_eq_of_contDiffOn 2 1 u (fun _ ↦ (1 : ℝ))
      (hf_open.of_le (by norm_num)) hu
  have hval3 :
      (W1p.value (Wkp.derivW1pL a b p (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 3 f := by
    rw [← lineDerivL_one_eq_derivW1pL]
    have hstep :
        Wkp.lineDerivL (1 : ℝ) 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) u) =
          Wkp.iteratedLineDerivL 1 3 (fun _ ↦ (1 : ℝ)) u := by
      simp only [Wkp.iteratedLineDerivL_succ, Wkp.iteratedLineDerivL_zero,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rfl
    rw [hstep, ← Wkp.value_one]
    exact Wkp.value_iteratedLineDerivL_succ_ae_eq_of_contDiffOn 1 2 u (fun _ ↦ (1 : ℝ))
      (hf_open.of_le (by norm_num)) hu
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; rw [hrep_mk _ 0 (by norm_num) hval0]; rfl
  · intro t; rw [Wkp.derivIntervalRepresentativeL_def, hrep_mk _ 1 (by norm_num) hval1]; rfl
  · intro t; rw [hrep_mk _ 2 (by norm_num) hval2]; rfl
  · intro t; rw [Wkp.derivIntervalRepresentativeL_def, hrep_mk _ 3 (by norm_num) hval3]; rfl
  · filter_upwards [Wkp.iteratedLineDerivZeroL_ae_eq_of_contDiffOn 4 u (fun _ ↦ (1 : ℝ))
      hf_open hu, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    exact hx.trans (hd_open 4 le_rfl hmem).symm

/-- **Global `C^4(ℝ)` lifting to `W^{4,p}(a, b)` with exact endpoint traces.** -/
theorem exists_four_of_contDiff (hab : a < b) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4,
      trace4Left0L hab u = f a ∧ trace4Right0L hab u = f b ∧
      trace4Left1L hab u = deriv f a ∧ trace4Right1L hab u = deriv f b ∧
      trace4Left2L hab u = iteratedDeriv 2 f a ∧ trace4Right2L hab u = iteratedDeriv 2 f b ∧
      trace4Left3L hab u = iteratedDeriv 3 f a ∧ trace4Right3L hab u = iteratedDeriv 3 f b ∧
      (Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDeriv 4 f := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨u, h0, h1, h2, h3, h4⟩ := exists_four_of_contDiffOn_Icc (p := p) hab hf.contDiffOn
  have hiter_eq : ∀ j ≤ 4, ∀ x ∈ Icc a b,
      iteratedDerivWithin j f (Icc a b) x = iteratedDeriv j f x := fun j hj x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hud (hf.of_le (by exact_mod_cast hj)).contDiffAt hx
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trace4Left0L_apply, h0 ⟨a, ha⟩, hiter_eq 0 (by norm_num) a ha, iteratedDeriv_zero]
  · rw [trace4Right0L_apply, h0 ⟨b, hb⟩, hiter_eq 0 (by norm_num) b hb, iteratedDeriv_zero]
  · rw [trace4Left1L_apply, h1 ⟨a, ha⟩, hiter_eq 1 (by norm_num) a ha, iteratedDeriv_one]
  · rw [trace4Right1L_apply, h1 ⟨b, hb⟩, hiter_eq 1 (by norm_num) b hb, iteratedDeriv_one]
  · rw [trace4Left2L_apply, h2 ⟨a, ha⟩, hiter_eq 2 (by norm_num) a ha]
  · rw [trace4Right2L_apply, h2 ⟨b, hb⟩, hiter_eq 2 (by norm_num) b hb]
  · rw [trace4Left3L_apply, h3 ⟨a, ha⟩, hiter_eq 3 (by norm_num) a ha]
  · rw [trace4Right3L_apply, h3 ⟨b, hb⟩, hiter_eq 3 (by norm_num) b hb]
  · filter_upwards [h4, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, hiter_eq 4 le_rfl x (Ioo_subset_Icc_self hmem)]

end TracesAndC4

end Sobolev
