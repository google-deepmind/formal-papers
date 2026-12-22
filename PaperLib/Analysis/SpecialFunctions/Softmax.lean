module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differential Calculus, Lipschitz Regularity, and Representability of Softmax

This module develops the differential calculus, Lipschitz bounds, simplex/probability-distribution
inversion identities, and coordinatewise affine representability/impossibility results for
`Finset.logSumExp` and `Finset.softmax`:

1. **Differential calculus and smoothness**: the softmax Jacobian linear map
   `Finset.softmaxJacobian`, one-dimensional chain rules along differentiable curves
   (`Finset.hasDerivWithinAt_logSumExp_comp`, `Finset.hasDerivAt_logSumExp_comp`,
   `Finset.hasDerivWithinAt_softmax_comp`, `Finset.hasDerivAt_softmax_comp`,
   `Finset.hasDerivWithinAt_softmax_pi`, `Finset.hasDerivAt_softmax_pi`), total Fréchet
   derivatives (`Finset.hasFDerivAt_logSumExp`, `Finset.hasFDerivAt_softmax_apply`,
   `Finset.hasFDerivAt_softmax`), and $C^\infty$ smoothness (`Finset.contDiff_logSumExp`,
   `Finset.contDiff_softmax`).
2. **Operator-norm bounds and Lipschitz continuity**: sharp sup-norm Jacobian bound `1 / 2` and
   global `(1 / 2 : ℝ≥0)`-Lipschitz continuity of `Finset.univ.softmax` on `ι → ℝ`
   (`Finset.norm_softmaxJacobian_le`, `Finset.lipschitzWith_softmax`), Euclidean $L^2$ Jacobian
   bound and `1`-Lipschitz continuity on `EuclideanSpace ℝ ι`
   (`Finset.norm_softmaxJacobian_euclidean_le`, `Finset.lipschitzWith_softmax_euclidean`), and a
   sharpness counterexample showing `s.softmax` fails global Lipschitz continuity when `s ≠ univ`.
3. **Simplex/probability bridges and inversion**: membership in the standard simplex and
   `ProbabilityTheory.IsProbDist` (`Finset.softmax_mem_range_stdSimplex`,
   `Finset.isProbDist_softmax`), exact log-ratio shift characterization
   (`Finset.eq_log_softmax_add_logSumExp`, `Finset.softmax_eq_softmax_iff`,
   `Finset.softmax_log_eq_of_isProbDist`), and failure of injectivity and surjectivity onto the
   closed simplex (`Finset.not_injective_softmax`, `Finset.not_surjective_softmax_stdSimplex`).
4. **Low-dimensional representability and impossibility**: exact representation of `Fin 2` softmax
   as a coordinatewise `Real.sigmoid` of differences (`Finset.softmax_fin_two_zero`,
   `Finset.softmax_fin_two_one`, `Finset.softmax_fin_two_eq_coordwise_sigmoid`), and impossibility
   of representing `Fin 3` softmax by any coordinatewise scalar activation composed with an affine
   map (`Finset.not_exists_coordwise_affine_eq_softmax_fin_three`,
   `Finset.not_exists_coordwise_affine_eq_softmax_comp_of_det_ne_zero`).

## Main declarations

- `Finset.softmaxJacobian`, `Finset.softmaxJacobian_def`, `Finset.softmaxJacobian_apply`,
  `Finset.sum_softmaxJacobian`
- `Finset.hasDerivWithinAt_logSumExp_comp`, `Finset.hasDerivAt_logSumExp_comp`,
  `Finset.hasDerivWithinAt_softmax_comp`, `Finset.hasDerivAt_softmax_comp`,
  `Finset.hasDerivWithinAt_softmax_pi`, `Finset.hasDerivAt_softmax_pi`
- `Finset.hasFDerivAt_logSumExp`, `Finset.hasFDerivAt_softmax_apply`,
  `Finset.hasFDerivAt_softmax`, `Finset.contDiff_logSumExp`, `Finset.contDiff_softmax`
- `Finset.norm_softmaxJacobian_le`, `Finset.lipschitzWith_softmax`,
  `Finset.norm_softmaxJacobian_euclidean_le`, `Finset.lipschitzWith_softmax_euclidean`,
  `Finset.not_lipschitzWith_softmax_of_notMem`
- `Finset.softmax_mem_range_stdSimplex`, `Finset.isProbDist_softmax`,
  `Finset.eq_log_softmax_add_logSumExp`, `Finset.softmax_eq_softmax_iff`,
  `Finset.softmax_log_eq_of_isProbDist`, `Finset.not_injective_softmax`,
  `Finset.not_surjective_softmax_stdSimplex`
- `Finset.softmax_fin_two_zero`, `Finset.softmax_fin_two_one`,
  `Finset.softmax_fin_two_eq_coordwise_sigmoid`,
  `Finset.not_exists_coordwise_affine_eq_softmax_fin_three`,
  `Finset.not_exists_coordwise_affine_eq_softmax_comp_of_det_ne_zero`

## References

* Julian Barreiro-Gomez, Jorge I. Poveda, *Recurrent Neural Network ODE Output for
  Classification Problems Follows the Replicator Dynamics*, arXiv:2312.03304 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix NNReal

namespace Finset

/-! ### Differential calculus and smoothness of `logSumExp` and `softmax` -/

section SoftmaxCalculus

variable {ι : Type*}

/-- The Jacobian continuous linear map of `s.softmax` at `z : ι → ℝ`,
acting on `h : ι → ℝ` by `h ↦ fun i ↦ s.softmax z i * (h i - ∑ j ∈ s, s.softmax z j * h j)`. -/
noncomputable def softmaxJacobian (s : Finset ι) (z : ι → ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    s.softmax z i •
      (ContinuousLinearMap.proj i -
        ∑ j ∈ s, s.softmax z j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)

/-- Definitional unfolding of `Finset.softmaxJacobian`. -/
lemma softmaxJacobian_def (s : Finset ι) (z : ι → ℝ) :
    s.softmaxJacobian z =
      ContinuousLinearMap.pi fun i ↦
        s.softmax z i •
          (ContinuousLinearMap.proj i -
            ∑ j ∈ s, s.softmax z j •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) :=
  rfl

/-- Coordinatewise evaluation formula for `Finset.softmaxJacobian`. -/
@[simp, grind =]
lemma softmaxJacobian_apply (s : Finset ι) (z h : ι → ℝ) (i : ι) :
    s.softmaxJacobian z h i = s.softmax z i * (h i - ∑ j ∈ s, s.softmax z j * h j) := by
  simp [softmaxJacobian_def, mul_sub]

/-- On any nonempty finite set `s`, the coordinates of `s.softmaxJacobian z h` over `s` sum to
`0`. -/
theorem sum_softmaxJacobian {s : Finset ι} (hs : s.Nonempty) (z h : ι → ℝ) :
    ∑ i ∈ s, s.softmaxJacobian z h i = 0 := by
  simp_rw [softmaxJacobian_apply, mul_sub, sum_sub_distrib, ← sum_mul, sum_softmax hs z, one_mul,
    sub_self]

/-- Chain rule within a set `t : Set ℝ` for `Finset.logSumExp` along a differentiable family
`f : ι → ℝ → ℝ`: on a nonempty finite set `s`, the derivative of `x ↦ s.logSumExp (fun i ↦ f i x)`
at `c` within `t` is the `s.softmax`-weighted sum of `f' i`. -/
theorem hasDerivWithinAt_logSumExp_comp {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : Set ℝ} {c : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) t c) :
    HasDerivWithinAt (fun x ↦ s.logSumExp (fun i ↦ f i x))
      (∑ i ∈ s, s.softmax (fun j ↦ f j c) i * f' i) t c := by
  have hsum : HasDerivWithinAt (fun x ↦ ∑ i ∈ s, Real.exp (f i x))
      (∑ i ∈ s, Real.exp (f i c) * f' i) t c :=
    HasDerivWithinAt.fun_sum fun i hi ↦ (hf i hi).exp
  have hlog := hsum.log (s.sum_exp_pos hs (fun i ↦ f i c)).ne'
  have heq : (∑ i ∈ s, Real.exp (f i c) * f' i) / ∑ i ∈ s, Real.exp (f i c) =
      ∑ i ∈ s, s.softmax (fun j ↦ f j c) i * f' i := by
    rw [sum_div]
    exact sum_congr rfl fun i _ ↦ by rw [softmax_apply, mul_div_right_comm]
  have hfn : (fun x ↦ s.logSumExp (fun i ↦ f i x)) =
      fun x ↦ Real.log (∑ i ∈ s, Real.exp (f i x)) := by
    ext x
    exact logSumExp_def s _
  simpa only [hfn, heq] using hlog

/-- Global chain rule for `Finset.logSumExp` along a differentiable family `f : ι → ℝ → ℝ`. -/
theorem hasDerivAt_logSumExp_comp {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {c : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) c) :
    HasDerivAt (fun x ↦ s.logSumExp (fun i ↦ f i x))
      (∑ i ∈ s, s.softmax (fun j ↦ f j c) i * f' i) c := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_logSumExp_comp hs fun i hi ↦ (hf i hi).hasDerivWithinAt

/-- Chain rule within a set `t : Set ℝ` for a single coordinate `s.softmax (fun j ↦ f j x) i`
along a differentiable family `f : ι → ℝ → ℝ`. -/
theorem hasDerivWithinAt_softmax_comp {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : Set ℝ} {c : ℝ} {i : ι}
    (hi : HasDerivWithinAt (f i) (f' i) t c)
    (hf : ∀ j ∈ s, HasDerivWithinAt (f j) (f' j) t c) :
    HasDerivWithinAt (fun x ↦ s.softmax (fun j ↦ f j x) i)
      (s.softmax (fun j ↦ f j c) i *
        (f' i - ∑ j ∈ s, s.softmax (fun k ↦ f k c) j * f' j)) t c := by
  have hZ : ∑ j ∈ s, Real.exp (f j c) ≠ 0 := (s.sum_exp_pos hs (fun j ↦ f j c)).ne'
  have hdiv : HasDerivWithinAt (fun x ↦ Real.exp (f i x) / ∑ j ∈ s, Real.exp (f j x))
      ((Real.exp (f i c) * f' i * ∑ j ∈ s, Real.exp (f j c) -
          Real.exp (f i c) * ∑ j ∈ s, Real.exp (f j c) * f' j) /
        (∑ j ∈ s, Real.exp (f j c)) ^ 2) t c :=
    HasDerivWithinAt.fun_div hi.exp (HasDerivWithinAt.fun_sum fun j hj ↦ (hf j hj).exp) hZ
  have heq :
      (Real.exp (f i c) * f' i * ∑ j ∈ s, Real.exp (f j c) -
          Real.exp (f i c) * ∑ j ∈ s, Real.exp (f j c) * f' j) /
        (∑ j ∈ s, Real.exp (f j c)) ^ 2 =
      s.softmax (fun j ↦ f j c) i *
        (f' i - ∑ j ∈ s, s.softmax (fun k ↦ f k c) j * f' j) := by
    have hsum_sm : ∑ j ∈ s, s.softmax (fun k ↦ f k c) j * f' j =
        (∑ j ∈ s, Real.exp (f j c) * f' j) / ∑ k ∈ s, Real.exp (f k c) := by
      rw [sum_div]
      exact sum_congr rfl fun j _ ↦ by rw [softmax_apply, mul_div_right_comm]
    rw [softmax_apply, hsum_sm]
    field_simp [hZ]
  have hfn : (fun x ↦ s.softmax (fun j ↦ f j x) i) =
      fun x ↦ Real.exp (f i x) / ∑ j ∈ s, Real.exp (f j x) := by
    ext x
    exact softmax_apply s _ i
  simpa only [hfn, heq] using hdiv

/-- Global chain rule for a single coordinate `s.softmax (fun j ↦ f j x) i` along a differentiable
family `f : ι → ℝ → ℝ`. -/
theorem hasDerivAt_softmax_comp {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {c : ℝ} {i : ι} (hi : HasDerivAt (f i) (f' i) c)
    (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) c) :
    HasDerivAt (fun x ↦ s.softmax (fun j ↦ f j x) i)
      (s.softmax (fun j ↦ f j c) i *
        (f' i - ∑ j ∈ s, s.softmax (fun k ↦ f k c) j * f' j)) c := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_softmax_comp hs hi.hasDerivWithinAt
    fun j hj ↦ (hf j hj).hasDerivWithinAt

/-- Vector-valued chain rule within `t : Set ℝ` for `x ↦ s.softmax (fun j ↦ f j x)` in terms of
`Finset.softmaxJacobian`. -/
theorem hasDerivWithinAt_softmax_pi [Finite ι] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : Set ℝ} {c : ℝ}
    (hf : ∀ i, HasDerivWithinAt (f i) (f' i) t c) :
    HasDerivWithinAt (fun x ↦ s.softmax (fun j ↦ f j x))
      (s.softmaxJacobian (fun j ↦ f j c) f') t c := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hpi : HasDerivWithinAt (fun x i ↦ s.softmax (fun j ↦ f j x) i)
      (s.softmaxJacobian (fun j ↦ f j c) f') t c := by
    rw [hasDerivWithinAt_pi]
    intro i
    simpa only [softmaxJacobian_apply] using
      hasDerivWithinAt_softmax_comp hs (hf i) fun j _ ↦ hf j
  exact hpi

/-- Global vector-valued chain rule for `x ↦ s.softmax (fun j ↦ f j x)` in terms of
`Finset.softmaxJacobian`. -/
theorem hasDerivAt_softmax_pi [Finite ι] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {c : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) c) :
    HasDerivAt (fun x ↦ s.softmax (fun j ↦ f j x))
      (s.softmaxJacobian (fun j ↦ f j c) f') c := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_softmax_pi hs fun i ↦ (hf i).hasDerivWithinAt

/-- Total Fréchet derivative of `s.logSumExp : (ι → ℝ) → ℝ` at `z`. -/
theorem hasFDerivAt_logSumExp [Finite ι] {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) :
    HasFDerivAt s.logSumExp
      (∑ i ∈ s, s.softmax z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hsum : HasFDerivAt (fun w : ι → ℝ ↦ ∑ i ∈ s, Real.exp (w i))
      (∑ i ∈ s, Real.exp (z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z := by
    have hterm : ∀ i ∈ s, HasFDerivAt (fun w : ι → ℝ ↦ Real.exp (w i))
        (Real.exp (z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z := by
      intro i _
      have hproj : HasFDerivAt (fun w : ι → ℝ ↦ w i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
      simpa only [Function.comp_def, Real.deriv_exp] using
        (Real.hasDerivAt_exp (z i)).comp_hasFDerivAt z hproj
    simpa only [Finset.sum_apply] using HasFDerivAt.fun_sum hterm
  have hlog := hsum.log (s.sum_exp_pos hs z).ne'
  have hderiv :
      (∑ i ∈ s, Real.exp (z i))⁻¹ •
          (∑ i ∈ s, Real.exp (z i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) =
        ∑ i ∈ s, s.softmax z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, softmax_apply, inv_mul_eq_div]
  have hfn : s.logSumExp = fun w : ι → ℝ ↦ Real.log (∑ i ∈ s, Real.exp (w i)) := by
    ext w
    exact logSumExp_def s w
  rw [hderiv] at hlog
  simpa only [hfn] using hlog

/-- Total Fréchet derivative of a single coordinate `fun z ↦ s.softmax z i` on `ι → ℝ`. -/
theorem hasFDerivAt_softmax_apply [Finite ι] {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ)
    (i : ι) :
    HasFDerivAt (fun w : ι → ℝ ↦ s.softmax w i)
      (s.softmax z i •
        (ContinuousLinearMap.proj i -
          ∑ j ∈ s, s.softmax z j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)) z := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hfn : (fun w : ι → ℝ ↦ s.softmax w i) =
      fun w : ι → ℝ ↦ Real.exp (w i - s.logSumExp w) := by
    ext w
    rw [← log_softmax hs w i, Real.exp_log (softmax_pos hs w i)]
  rw [hfn]
  have hproj : HasFDerivAt (fun w : ι → ℝ ↦ w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
  have hsub : HasFDerivAt (fun w : ι → ℝ ↦ w i - s.logSumExp w)
      (ContinuousLinearMap.proj i -
        ∑ j ∈ s, s.softmax z j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) z :=
    hproj.sub (hasFDerivAt_logSumExp hs z)
  have hexp := (Real.hasDerivAt_exp (z i - s.logSumExp z)).comp_hasFDerivAt z hsub
  have hexp_val : Real.exp (z i - s.logSumExp z) = s.softmax z i := by
    rw [← log_softmax hs z i, Real.exp_log (softmax_pos hs z i)]
  rw [hexp_val] at hexp
  exact hexp

/-- Total Fréchet derivative of `s.softmax : (ι → ℝ) → (ι → ℝ)` equals `s.softmaxJacobian z`. -/
theorem hasFDerivAt_softmax [Finite ι] {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) :
    HasFDerivAt s.softmax (s.softmaxJacobian z) z := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [softmaxJacobian_def, hasFDerivAt_pi]
  exact fun i ↦ hasFDerivAt_softmax_apply hs z i

/-- On a nonempty finite set `s`, `s.logSumExp : (ι → ℝ) → ℝ` is $C^\infty$ on `ι → ℝ`. -/
theorem contDiff_logSumExp [Fintype ι] {s : Finset ι} (hs : s.Nonempty) {n : WithTop ℕ∞} :
    ContDiff ℝ n s.logSumExp := by
  have hfn : s.logSumExp = fun w : ι → ℝ ↦ Real.log (∑ i ∈ s, Real.exp (w i)) := by
    ext w
    exact logSumExp_def s w
  rw [hfn]
  refine ContDiff.log (ContDiff.sum fun i _ ↦ ?_) fun w ↦ (s.sum_exp_pos hs w).ne'
  exact Real.contDiff_exp.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff

/-- On a nonempty finite set `s`, `s.softmax : (ι → ℝ) → (ι → ℝ)` is $C^\infty$ on `ι → ℝ`. -/
theorem contDiff_softmax [Fintype ι] {s : Finset ι} (hs : s.Nonempty) {n : WithTop ℕ∞} :
    ContDiff ℝ n s.softmax := by
  rw [contDiff_pi]
  intro i
  have hfn : (fun w : ι → ℝ ↦ s.softmax w i) =
      fun w : ι → ℝ ↦ Real.exp (w i - s.logSumExp w) := by
    ext w
    rw [← log_softmax hs w i, Real.exp_log (softmax_pos hs w i)]
  rw [hfn]
  exact Real.contDiff_exp.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.sub
      (contDiff_logSumExp hs))

end SoftmaxCalculus

/-! ### Operator-norm bounds and Lipschitz continuity of `softmax` -/

section SoftmaxLipschitz

variable {ι : Type*}

/-- Sharp sup-norm Jacobian bound: for `Finset.univ.softmax` on `[Fintype ι]`,
`‖Finset.univ.softmaxJacobian z h‖ ≤ (1 / 2) * ‖h‖`. -/
theorem norm_softmaxJacobian_le [Fintype ι] (z h : ι → ℝ) :
    ‖(univ : Finset ι).softmaxJacobian z h‖ ≤ (1 / 2 : ℝ) * ‖h‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hz : (univ : Finset ι).softmaxJacobian z h = 0 := by ext i; exact hEmpty.elim i
    rw [hz, norm_zero]
    positivity
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    let p : ι → ℝ := (univ : Finset ι).softmax z
    have hp_nonneg : ∀ j, 0 ≤ p j := fun j ↦ softmax_nonneg univ z j
    have hp_sum : ∑ j : ι, p j = 1 := sum_softmax univ_nonempty z
    have hsplit : h i - ∑ j : ι, p j * h j =
        (1 - p i) * h i - ∑ j ∈ univ.erase i, p j * h j := by
      have hsum_split : ∑ j : ι, p j * h j = p i * h i + ∑ j ∈ univ.erase i, p j * h j :=
        (add_sum_erase univ (fun j ↦ p j * h j) (mem_univ i)).symm
      rw [hsum_split]
      ring
    have hsum_erase : ∑ j ∈ univ.erase i, p j = 1 - p i := by
      rw [sum_erase_eq_sub (mem_univ i), hp_sum]
    have hdiff_le : |h i - ∑ j : ι, p j * h j| ≤ 2 * (1 - p i) * ‖h‖ := by
      rw [hsplit]
      have h1_nonneg : 0 ≤ 1 - p i := sub_nonneg.mpr (softmax_le_one z (mem_univ i))
      have hterm1 : |(1 - p i) * h i| ≤ (1 - p i) * ‖h‖ := by
        rw [abs_mul, abs_of_nonneg h1_nonneg]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) h1_nonneg
      have hterm2 : |∑ j ∈ univ.erase i, p j * h j| ≤ (1 - p i) * ‖h‖ := by
        calc
          |∑ j ∈ univ.erase i, p j * h j|
            ≤ ∑ j ∈ univ.erase i, |p j * h j| := abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ univ.erase i, p j * |h j| :=
              sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nonneg j)]
          _ ≤ ∑ j ∈ univ.erase i, p j * ‖h‖ :=
              sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) (hp_nonneg j)
          _ = (1 - p i) * ‖h‖ := by rw [← sum_mul, hsum_erase]
      calc
        |(1 - p i) * h i - ∑ j ∈ univ.erase i, p j * h j|
          ≤ |(1 - p i) * h i| + |∑ j ∈ univ.erase i, p j * h j| := abs_sub _ _
        _ ≤ (1 - p i) * ‖h‖ + (1 - p i) * ‖h‖ := add_le_add hterm1 hterm2
        _ = 2 * (1 - p i) * ‖h‖ := by ring
    have hprod_le : p i * (2 * (1 - p i)) ≤ 1 / 2 := by
      nlinarith [sq_nonneg (p i - 1 / 2)]
    rw [softmaxJacobian_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg i)]
    calc
      p i * |h i - ∑ j : ι, p j * h j|
        ≤ p i * (2 * (1 - p i) * ‖h‖) := mul_le_mul_of_nonneg_left hdiff_le (hp_nonneg i)
      _ = (p i * (2 * (1 - p i))) * ‖h‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖h‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg h)

/-- Global `(1 / 2 : ℝ≥0)`-Lipschitz continuity of `Finset.univ.softmax` with respect to the
supremum norm on `ι → ℝ`. -/
theorem lipschitzWith_softmax [Fintype ι] :
    LipschitzWith (1 / 2 : ℝ≥0) ((univ : Finset ι).softmax : (ι → ℝ) → (ι → ℝ)) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hxy : (univ : Finset ι).softmax x = (univ : Finset ι).softmax y := by
      ext i
      exact hEmpty.elim i
    rw [hxy, dist_self]
    positivity
  · refine lipschitzWith_of_nnNorm_fderiv_le
      (fun z ↦ (hasFDerivAt_softmax univ_nonempty z).differentiableAt) fun z ↦ ?_
    rw [(hasFDerivAt_softmax univ_nonempty z).fderiv, ContinuousLinearMap.opNNNorm_le_iff]
    intro h
    exact NNReal.coe_le_coe.mp (by simpa using norm_softmaxJacobian_le z h)

/-- Euclidean $L^2$ operator bound on `Finset.univ.softmaxJacobian`:
`‖WithLp.toLp 2 (Finset.univ.softmaxJacobian z h.ofLp)‖ ≤ ‖h‖` for `h : EuclideanSpace ℝ ι`. -/
theorem norm_softmaxJacobian_euclidean_le [Fintype ι] (z : ι → ℝ) (h : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 ((univ : Finset ι).softmaxJacobian z h.ofLp)‖ ≤ ‖h‖ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hz : WithLp.toLp 2 ((univ : Finset ι).softmaxJacobian z h.ofLp) = 0 := by
      ext i
      exact hEmpty.elim i
    rw [hz, norm_zero]
    exact norm_nonneg h
  · let p : ι → ℝ := (univ : Finset ι).softmax z
    let μ : ℝ := ∑ j : ι, p j * h j
    have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ softmax_nonneg univ z i
    have hp_le_one : ∀ i, p i ≤ 1 := fun i ↦ softmax_le_one z (mem_univ i)
    have hp_sum : ∑ i : ι, p i = 1 := sum_softmax univ_nonempty z
    have hsq : ‖WithLp.toLp 2 ((univ : Finset ι).softmaxJacobian z h.ofLp)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hterm1 : ∀ i : ι, ‖((univ : Finset ι).softmaxJacobian z h.ofLp) i‖ ^ 2 ≤
          p i * (h i - μ) ^ 2 := fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs, softmaxJacobian_apply]
        have hpi_sq : p i ^ 2 ≤ p i := by nlinarith [hp_nonneg i, hp_le_one i]
        calc
          (p i * (h i - μ)) ^ 2 = p i ^ 2 * (h i - μ) ^ 2 := by ring
          _ ≤ p i * (h i - μ) ^ 2 := mul_le_mul_of_nonneg_right hpi_sq (sq_nonneg _)
      have hvar : ∑ i : ι, p i * (h i - μ) ^ 2 = ∑ i : ι, p i * h i ^ 2 - μ ^ 2 := by
        have hexp : ∀ i : ι, p i * (h i - μ) ^ 2 =
            p i * h i ^ 2 - 2 * μ * (p i * h i) + μ ^ 2 * p i := fun i ↦ by ring
        simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp_sum]
        dsimp only [μ]
        ring
      have hterm2 : ∑ i : ι, p i * h i ^ 2 ≤ ∑ i : ι, ‖h i‖ ^ 2 :=
        sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          exact mul_le_of_le_one_left (sq_nonneg _) (hp_le_one i)
      calc
        ∑ i : ι, ‖((univ : Finset ι).softmaxJacobian z h.ofLp) i‖ ^ 2
          ≤ ∑ i : ι, p i * (h i - μ) ^ 2 := sum_le_sum fun i _ ↦ hterm1 i
        _ = ∑ i : ι, p i * h i ^ 2 - μ ^ 2 := hvar
        _ ≤ ∑ i : ι, p i * h i ^ 2 := sub_le_self _ (sq_nonneg μ)
        _ ≤ ∑ i : ι, ‖h i‖ ^ 2 := hterm2
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg h)).2

/-- Global `1`-Lipschitz continuity of `Finset.univ.softmax` on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_softmax_euclidean [Fintype ι] :
    LipschitzWith 1
      (fun z : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 ((univ : Finset ι).softmax z.ofLp)) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hxy : WithLp.toLp 2 ((univ : Finset ι).softmax x.ofLp) =
        WithLp.toLp 2 ((univ : Finset ι).softmax y.ofLp) := by
      ext i
      exact hEmpty.elim i
    rw [hxy, dist_self]
    positivity
  · let toL : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearMap
    let ofL : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap
    have hdiff : ∀ z : EuclideanSpace ℝ ι,
        HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 ((univ : Finset ι).softmax w.ofLp))
          ((toL.comp ((univ : Finset ι).softmaxJacobian z.ofLp)).comp ofL) z := fun z ↦
      toL.hasFDerivAt.comp z ((hasFDerivAt_softmax univ_nonempty z.ofLp).comp z ofL.hasFDerivAt)
    refine lipschitzWith_of_nnNorm_fderiv_le (fun z ↦ (hdiff z).differentiableAt) fun z ↦ ?_
    rw [(hdiff z).fderiv, ContinuousLinearMap.opNNNorm_le_iff]
    intro h
    exact NNReal.coe_le_coe.mp
      (by simpa [toL, ofL] using norm_softmaxJacobian_euclidean_le z.ofLp h)

/-- Sharpness of `s = Finset.univ` in `lipschitzWith_softmax`: whenever `s` is nonempty and omits
some coordinate `i₀ ∉ s`, `s.softmax : (ι → ℝ) → (ι → ℝ)` is not `K`-Lipschitz for any
`K : ℝ≥0`. -/
theorem not_lipschitzWith_softmax_of_notMem [Fintype ι] {s : Finset ι}
    (hs : s.Nonempty) {i₀ : ι} (hi₀ : i₀ ∉ s) (K : ℝ≥0) :
    ¬ LipschitzWith K (s.softmax : (ι → ℝ) → (ι → ℝ)) := by
  classical
  intro hK
  let t : ℝ := max 2 (2 * K * s.card + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let z : ι → ℝ := fun i ↦ if i = i₀ then t else 0
  have hdist_z : dist z 0 = t := by
    rw [dist_zero_right]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg ht_pos.le]
      intro i
      by_cases hi : i = i₀
      · simp [z, hi, abs_of_pos ht_pos]
      · simp [z, hi, ht_pos.le]
    · simpa [z, abs_of_pos ht_pos] using norm_le_pi_norm z i₀
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hs_sum : ∑ j ∈ s, Real.exp (z j) = s.card := by
    calc
      ∑ j ∈ s, Real.exp (z j) = ∑ _ ∈ s, Real.exp 0 :=
        sum_congr rfl fun j hj ↦ by
          have hne : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
          simp [z, hne]
      _ = s.card := by simp
  have hs0_sum : ∑ j ∈ s, Real.exp ((0 : ι → ℝ) j) = s.card := by simp
  have hsm_z : s.softmax z i₀ = Real.exp t / s.card := by
    rw [softmax_apply, hs_sum]
    simp [z]
  have hsm_0 : s.softmax 0 i₀ = 1 / s.card := by
    rw [softmax_apply, hs0_sum]
    simp
  have hdist_sm : (Real.exp t - 1) / s.card ≤ dist (s.softmax z) (s.softmax 0) := by
    have hcoord := norm_le_pi_norm (s.softmax z - s.softmax 0) i₀
    rw [Pi.sub_apply, hsm_z, hsm_0, ← sub_div, Real.norm_eq_abs] at hcoord
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht_pos.le
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hexp_ge) hcard_pos.le)] at hcoord
    rwa [dist_eq_norm]
  have hlip := hK.dist_le_mul z 0
  rw [hdist_z] at hlip
  have hquad : t ^ 2 / 2 + t + 1 ≤ Real.exp t := by
    have hsum_pow := Real.sum_le_exp_of_nonneg ht_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum_pow
    linarith
  have hle_prod : Real.exp t - 1 ≤ (K * s.card) * t := by
    have h1 := (div_le_iff₀ hcard_pos).mp (hdist_sm.trans hlip)
    linarith
  have ht_ge : 2 * (K : ℝ) * s.card + 1 ≤ t := le_max_right _ _
  have hmul : (t / 2 + 1) * t ≤ (K * s.card) * t := by linarith
  have hlin : t / 2 + 1 ≤ (K : ℝ) * s.card := le_of_mul_le_mul_right hmul ht_pos
  linarith

end SoftmaxLipschitz

/-! ### Simplex bridges, log-ratio inversion, and low-dimensional representability -/

section SimplexAndRepresentability

variable {ι : Type*}

/-- For any finite nonempty index type `ι` and `z : ι → ℝ`, `Finset.univ.softmax z` lies in the
standard simplex `Convexity.StdSimplex ℝ ι` (embedded into `ι → ℝ`). -/
theorem softmax_mem_range_stdSimplex [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    (univ : Finset ι).softmax z ∈
      Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun i ↦ softmax_nonneg univ z i, sum_softmax univ_nonempty z⟩

/-- For any finite nonempty index type `ι` and `z : ι → ℝ`, `Finset.univ.softmax z` is a finite
probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_softmax [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    ProbabilityTheory.IsProbDist ((univ : Finset ι).softmax z) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mpr (softmax_mem_range_stdSimplex z)

/-- Log-sum-exp recovery: on a nonempty finite set `s`, `z i = Real.log (s.softmax z i) +
s.logSumExp z` for every `i : ι`. -/
theorem eq_log_softmax_add_logSumExp {s : Finset ι} (hs : s.Nonempty) (z : ι → ℝ) (i : ι) :
    z i = Real.log (s.softmax z i) + s.logSumExp z := by
  rw [log_softmax hs z i, sub_add_cancel]

/-- Shift-invariance characterization of softmax equality: on a nonempty finite set `s`,
`s.softmax z = s.softmax w` if and only if `z` and `w` differ by a global additive constant. -/
theorem softmax_eq_softmax_iff {s : Finset ι} (hs : s.Nonempty) {z w : ι → ℝ} :
    s.softmax z = s.softmax w ↔ ∃ c : ℝ, ∀ i, z i = w i + c := by
  refine ⟨fun h ↦ ⟨s.logSumExp z - s.logSumExp w, fun i ↦ ?_⟩, ?_⟩
  · have hlog : Real.log (s.softmax z i) = Real.log (s.softmax w i) :=
      congrArg (fun f ↦ Real.log (f i)) h
    rw [log_softmax hs z i, log_softmax hs w i] at hlog
    linarith
  · rintro ⟨c, hc⟩
    have hz : z = fun i ↦ w i + c := funext hc
    rw [hz, softmax_add_const]

/-- Positive simplex distributions are recovered by taking `Finset.univ.softmax` of their
coordinatewise logarithm. -/
theorem softmax_log_eq_of_isProbDist [Fintype ι] {p : ι → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hpos : ∀ i, 0 < p i) :
    (univ : Finset ι).softmax (fun i ↦ Real.log (p i)) = p := by
  ext i
  rw [softmax_apply]
  have hexp : ∀ j : ι, Real.exp (Real.log (p j)) = p j := fun j ↦ Real.exp_log (hpos j)
  simp_rw [hexp, hp.sum_eq_one, div_one]

/-- On any nonempty finite index type `ι`, `s.softmax : (ι → ℝ) → (ι → ℝ)` is not injective. -/
theorem not_injective_softmax [Nonempty ι] (s : Finset ι) :
    ¬ Function.Injective (s.softmax : (ι → ℝ) → (ι → ℝ)) := by
  intro hinj
  have h1 : s.softmax (fun _ ↦ (1 : ℝ)) = s.softmax (fun _ ↦ (0 : ℝ)) := by
    simpa only [zero_add] using s.softmax_add_const (fun _ ↦ (0 : ℝ)) 1
  have h01 : (fun _ : ι ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := hinj h1
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact one_ne_zero (congrFun h01 i₀)

/-- On any nontrivial finite type `ι`, `Finset.univ.softmax` does not map onto the full probability
simplex `{p : ι → ℝ | ProbabilityTheory.IsProbDist p}`, because every softmax coordinate is
strictly positive. -/
theorem not_surjective_softmax_stdSimplex [Fintype ι] [Nontrivial ι] :
    ¬ ∀ p : ι → ℝ, ProbabilityTheory.IsProbDist p →
        ∃ z : ι → ℝ, (univ : Finset ι).softmax z = p := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj (Pi.single i₀ (1 : ℝ)) (ProbabilityTheory.isProbDist_pi_single i₀)
  have hpos : 0 < (univ : Finset ι).softmax z i₁ := softmax_pos univ_nonempty z i₁
  have hzero : (univ : Finset ι).softmax z i₁ = 0 := by
    rw [hz]
    exact Pi.single_eq_of_ne hne.symm 1
  linarith

/-- Zeroth coordinate of `Finset.univ.softmax` on `Fin 2` equals `Real.sigmoid (z 0 - z 1)`. -/
theorem softmax_fin_two_zero (z : Fin 2 → ℝ) :
    (univ : Finset (Fin 2)).softmax z 0 = Real.sigmoid (z 0 - z 1) := by
  rw [softmax_apply, Fin.sum_univ_two, Real.sigmoid_def]
  have hmul : Real.exp (z 0) * (1 + Real.exp (-(z 0 - z 1))) = Real.exp (z 0) + Real.exp (z 1) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    ring_nf
  have hpos1 : 0 < Real.exp (z 0) + Real.exp (z 1) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-(z 0 - z 1)) := by positivity
  rw [eq_comm, inv_eq_one_div, div_eq_div_iff hpos2.ne' hpos1.ne', one_mul]
  exact hmul.symm

/-- First coordinate of `Finset.univ.softmax` on `Fin 2` equals `Real.sigmoid (z 1 - z 0)`. -/
theorem softmax_fin_two_one (z : Fin 2 → ℝ) :
    (univ : Finset (Fin 2)).softmax z 1 = Real.sigmoid (z 1 - z 0) := by
  rw [softmax_apply, Fin.sum_univ_two, Real.sigmoid_def]
  have hmul : Real.exp (z 1) * (1 + Real.exp (-(z 1 - z 0))) = Real.exp (z 0) + Real.exp (z 1) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    ring_nf
  have hpos1 : 0 < Real.exp (z 0) + Real.exp (z 1) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-(z 1 - z 0)) := by positivity
  rw [eq_comm, inv_eq_one_div, div_eq_div_iff hpos2.ne' hpos1.ne', one_mul]
  exact hmul.symm

/-- Binary softmax on `Fin 2` is realized exactly as a coordinatewise `Real.sigmoid` layer on
the pairwise-difference matrix `W = [[1, -1], [-1, 1]]`. -/
theorem softmax_fin_two_eq_coordwise_sigmoid (z : Fin 2 → ℝ) (i : Fin 2) :
    (univ : Finset (Fin 2)).softmax z i =
      Real.sigmoid (((Matrix.of fun r c : Fin 2 ↦ if r = c then (1 : ℝ) else -1) *ᵥ z) i) := by
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using
      softmax_fin_two_zero z
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, add_comm] using
      softmax_fin_two_one z

/-- On `Fin 3`, no scalar activation `σ : ℝ → ℝ` and affine map `z ↦ W *ᵥ z + b` (for any
`W : Matrix (Fin 3) (Fin 3) ℝ` and `b : Fin 3 → ℝ`) can represent `Finset.univ.softmax`
coordinatewise. -/
theorem not_exists_coordwise_affine_eq_softmax_fin_three :
    ¬ ∃ (σ : ℝ → ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ),
        ∀ z : Fin 3 → ℝ, ∀ i : Fin 3, σ ((W *ᵥ z + b) i) = (univ : Finset (Fin 3)).softmax z i := by
  rintro ⟨σ, W, b, hrep⟩
  let u : Fin 3 → ℝ :=
    if W 0 1 = 0 ∧ W 0 2 = 0 then ![0, 1, 0]
    else if 0 < max (W 0 2) (-W 0 1) then ![0, W 0 2, -W 0 1]
    else ![0, -W 0 2, W 0 1]
  have hu0 : u 0 = 0 := by
    dsimp only [u]
    split_ifs <;> rfl
  have hWu0 : (W *ᵥ u) 0 = 0 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hu0, mul_zero, zero_add]
    dsimp only [u]
    split_ifs with h0
    · change W 0 1 * 1 + W 0 2 * 0 = 0
      simp [h0.1]
    · change W 0 1 * W 0 2 + W 0 2 * (-W 0 1) = 0
      ring
    · change W 0 1 * (-W 0 2) + W 0 2 * W 0 1 = 0
      ring
  have hmax_pos : 0 < max (u 1) (u 2) := by
    dsimp only [u]
    split_ifs with h0 hpos
    · change 0 < max (1 : ℝ) 0
      norm_num
    · change 0 < max (W 0 2) (-W 0 1)
      exact hpos
    · change 0 < max (-W 0 2) (W 0 1)
      have hle : max (W 0 2) (-W 0 1) ≤ 0 := not_lt.mp hpos
      have hW02 : W 0 2 ≤ 0 := (le_max_left _ _).trans hle
      have hW01 : -W 0 1 ≤ 0 := (le_max_right _ _).trans hle
      rcases lt_or_eq_of_le hW02 with hlt2 | heq2
      · exact lt_max_of_lt_left (neg_pos.mpr hlt2)
      · have hW1_ne : W 0 1 ≠ 0 := fun h ↦ h0 ⟨h, heq2⟩
        have hW1_nonneg : 0 ≤ W 0 1 := neg_nonpos.mp hW01
        exact lt_max_of_lt_right (lt_of_le_of_ne hW1_nonneg hW1_ne.symm)
  let t : ℝ := 2 / max (u 1) (u 2)
  have ht_pos : 0 < t := div_pos zero_lt_two hmax_pos
  have hconst :
      (univ : Finset (Fin 3)).softmax (t • u) 0 = (univ : Finset (Fin 3)).softmax 0 0 := by
    rw [← hrep (t • u) 0, ← hrep 0 0]
    have hrow : (W *ᵥ (t • u) + b) 0 = (W *ᵥ (0 : Fin 3 → ℝ) + b) 0 := by
      simp only [Pi.add_apply, Matrix.mulVec_smul, Matrix.mulVec_zero, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, hWu0, mul_zero, zero_add]
    rw [hrow]
  have hsm0 : (univ : Finset (Fin 3)).softmax (0 : Fin 3 → ℝ) 0 = 1 / 3 := by
    have h0 : (0 : Fin 3 → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0, softmax_const univ_nonempty (0 : ℝ) 0]
    norm_num
  have hexp_ge : 3 ≤ Real.exp (t * u 1) + Real.exp (t * u 2) := by
    have hm_eq : t * max (u 1) (u 2) = 2 := by
      dsimp only [t]
      exact div_mul_cancel₀ 2 hmax_pos.ne'
    rcases le_total (u 1) (u 2) with h12 | h21
    · have hmax : max (u 1) (u 2) = u 2 := max_eq_right h12
      rw [hmax] at hm_eq
      have h3 : (3 : ℝ) ≤ Real.exp (t * u 2) := by
        linarith [Real.add_one_le_exp (t * u 2)]
      linarith [Real.exp_pos (t * u 1)]
    · have hmax : max (u 1) (u 2) = u 1 := max_eq_left h21
      rw [hmax] at hm_eq
      have h3 : (3 : ℝ) ≤ Real.exp (t * u 1) := by
        linarith [Real.add_one_le_exp (t * u 1)]
      linarith [Real.exp_pos (t * u 2)]
  have hsmt : (univ : Finset (Fin 3)).softmax (t • u) 0 ≤ 1 / 4 := by
    rw [softmax_apply, Fin.sum_univ_three, Pi.smul_apply, hu0, smul_zero, Real.exp_zero]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  linarith

/-- On `Fin 3`, no scalar activation `σ : ℝ → ℝ` and invertible affine layer `(W, b)`
(`W.det ≠ 0`) can represent `Finset.univ.softmax` coordinatewise. -/
theorem not_exists_coordwise_affine_eq_softmax_comp_of_det_ne_zero :
    ¬ ∃ (σ : ℝ → ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ),
        W.det ≠ 0 ∧ ∀ z : Fin 3 → ℝ, ∀ i : Fin 3,
          σ ((W *ᵥ z + b) i) = (univ : Finset (Fin 3)).softmax z i := by
  rintro ⟨σ, W, b, _, hrep⟩
  exact not_exists_coordwise_affine_eq_softmax_fin_three ⟨σ, W, b, hrep⟩

end SimplexAndRepresentability

end Finset
