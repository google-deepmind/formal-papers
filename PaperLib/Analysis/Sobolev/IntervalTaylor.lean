module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Higher-Order Interval Sobolev Representatives and Taylor Approximation Bounds

This module develops classical `C^k([a, b])` representatives, iterated weak-to-classical
derivative identification, degree-`k` Taylor polynomials, and quantitative `L¹`, `L²`, and `L^∞`
subinterval Taylor error estimates on `TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)` for
`1 ≤ p ≤ ∞` and `a < b`.

## Main declarations

* `Sobolev.weakDerivLpL`: bounded linear `L^p(a, b)` projection of the `j`-th scalar weak
  derivative of `u ∈ W^{k, p}(a, b)` (`0 ≤ j ≤ k`), with `Sobolev.norm_weakDerivLpL_top_eq`.
* `Sobolev.nthDerivW1pL`, `Sobolev.nthDerivReprL`, `Sobolev.intervalRepr`: `W^{1, p}` and
  `C([a, b], ℝ)` representatives of derivatives up to order `k` for `u ∈ W^{k+1, p}(a, b)`,
  proving `C^k([a, b])` regularity (`Sobolev.contDiffOn_intervalRepr`) and absolute continuity of
  the `k`-th derivative (`Sobolev.absolutelyContinuousOnInterval_iteratedDerivWithin_intervalRepr`).
* `Sobolev.taylorPoly`, `Sobolev.intervalRepr_sub_taylorPoly_eq_integral`: degree-`≤ k` Taylor
  polynomial and exact integral remainder on `[a, b]`.
* `Sobolev.abs_intervalRepr_sub_taylorPoly_le_integral_abs`,
  `Sobolev.setIntegral_abs_intervalRepr_sub_taylorPoly_le_one`,
  `Sobolev.sq_intervalRepr_sub_taylorPoly_le_two`,
  `Sobolev.setIntegral_sq_intervalRepr_sub_taylorPoly_le_two`,
  `Sobolev.abs_intervalRepr_sub_taylorPoly_le_of_ae_le`,
  `Sobolev.abs_intervalRepr_sub_taylorPoly_le_top`: pointwise and cellwise `L¹`, `L²`, and `L^∞`
  Taylor approximation bounds on `[c, d] ⊆ [a, b]`.
* `Sobolev.exists_wkp_of_contDiffOn`, `Sobolev.intervalRepr_sub_taylorPoly_poly`,
  `Sobolev.exists_wkp_monomial_Ioo`: classical `C^k` constructor, polynomial exactness, and
  nontrivial monomial witness.

## References

* Tong Sun, *Numerical Smoothness and Error Analysis for Evolution Equations*, arXiv:2610.12888
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Sobolev

/-! ### Section 1: Scalar iterated gradients and `L^p` weak derivatives -/

section IteratedScalarDerivs

private def evalIteratedGradient : (j : ℕ) → IteratedGradient ℝ j →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | j + 1 =>
      (evalIteratedGradient j).comp (ContinuousLinearMap.apply ℝ (IteratedGradient ℝ j) (1 : ℝ))

private theorem evalIteratedGradient_zero_apply (x : IteratedGradient ℝ 0) :
    evalIteratedGradient 0 x = x := rfl

private theorem evalIteratedGradient_succ_apply (j : ℕ) (A : IteratedGradient ℝ (j + 1)) :
    evalIteratedGradient (j + 1) A = evalIteratedGradient j (A 1) := rfl

private theorem abs_evalIteratedGradient_eq_norm : ∀ (j : ℕ) (A : IteratedGradient ℝ j),
    |evalIteratedGradient j A| = ‖A‖
  | 0, x => by rw [evalIteratedGradient_zero_apply, Real.norm_eq_abs]
  | j + 1, A => by
      have h1 : ‖A‖ = ‖A (1 : ℝ)‖ := by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg (A 1)) fun v ↦ ?_
          have hv : A v = v • A (1 : ℝ) := by
            simpa only [smul_eq_mul, mul_one] using map_smul A v (1 : ℝ)
          rw [hv, norm_smul, Real.norm_eq_abs, mul_comm]
        · simpa only [norm_one, mul_one] using A.le_opNorm (1 : ℝ)
      rw [evalIteratedGradient_succ_apply, abs_evalIteratedGradient_eq_norm j (A 1), h1]

private def singletonSMulL : (j : ℕ) → ℝ →L[ℝ] IteratedGradient ℝ j
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | j + 1 =>
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (IteratedGradient ℝ j) (1 : ℝ →L[ℝ] ℝ)).comp
        (singletonSMulL j)

private theorem singletonSMulL_zero_apply (c : ℝ) : singletonSMulL 0 c = c := rfl

private theorem singletonSMulL_succ_apply (j : ℕ) (c v : ℝ) :
    singletonSMulL (j + 1) c v = v • singletonSMulL j c := rfl

private theorem evalIteratedGradient_singletonSMulL : ∀ (j : ℕ) (c : ℝ),
    evalIteratedGradient j (singletonSMulL j c) = c
  | 0, c => rfl
  | j + 1, c => by
      rw [evalIteratedGradient_succ_apply, singletonSMulL_succ_apply, one_smul]
      exact evalIteratedGradient_singletonSMulL j c

variable (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Bounded linear projection extracting the `j`-th scalar weak derivative in `L^p(a, b)`
from `u : W^{k, p}(a, b)` for `0 ≤ j ≤ k` (returning `0` when `k < j`). -/
def weakDerivLpL : (k j : ℕ) →
    TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k →L[ℝ] Lp ℝ p (volume.restrict (Ioo a b))
  | _, 0 => Wkp.valueL _
  | 0, _ + 1 => 0
  | r + 1, j + 1 =>
      if _h : j = r then
        ((evalIteratedGradient r).compLpL p (volume.restrict (Ioo a b))).comp
          (Wkp.iteratedGradientL r)
      else
        (weakDerivLpL r (j + 1)).comp (Wkp.lowerOrderL r)

/-- At `j = 0`, `weakDerivLpL a b p k 0` is `Wkp.valueL k`. -/
@[simp]
theorem weakDerivLpL_zero (k : ℕ) :
    weakDerivLpL a b p k 0 = Wkp.valueL k := by
  cases k <;> rw [weakDerivLpL]

/-- At order `k = 0` and positive derivative order `j + 1`, `weakDerivLpL` is zero. -/
@[simp]
theorem weakDerivLpL_zero_succ (j : ℕ) :
    weakDerivLpL a b p 0 (j + 1) = 0 := by
  rw [weakDerivLpL]

/-- At the top order `j = k = r + 1`, `|weakDerivLpL a b p (r + 1) (r + 1) u|` agrees almost
everywhere on `(a, b)` with `‖Wkp.iteratedGradient r u‖`. -/
theorem abs_weakDerivLpL_top_ae_eq (r : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (r + 1)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      |weakDerivLpL a b p (r + 1) (r + 1) u x| = ‖Wkp.iteratedGradient r u x‖ := by
  have hcomp : weakDerivLpL a b p (r + 1) (r + 1) u =
      (evalIteratedGradient r).compLp (Wkp.iteratedGradient r u) := by
    rw [weakDerivLpL, dite_eq_left rfl, ContinuousLinearMap.comp_apply,
      Wkp.iteratedGradientL_apply]
    rfl
  rw [hcomp]
  filter_upwards [(evalIteratedGradient r).coeFn_compLp (Wkp.iteratedGradient r u)] with x hx
  rw [hx, abs_evalIteratedGradient_eq_norm]

/-- At the top order `j = k = r + 1`, the `L^p(a, b)` norm of `weakDerivLpL` equals
`‖Wkp.iteratedGradient r u‖`. -/
theorem norm_weakDerivLpL_top_eq (r : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (r + 1)) :
    ‖weakDerivLpL a b p (r + 1) (r + 1) u‖ = ‖Wkp.iteratedGradient r u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [abs_weakDerivLpL_top_ae_eq a b p r u] with x hx
  simpa only [Real.norm_eq_abs] using hx

/-- At order `1`, `weakDerivLpL a b p 1 1 u` agrees almost everywhere on `(a, b)` with
`W1p.gradient u`. -/
theorem weakDerivLpL_one_one_ae_eq (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1) :
    (weakDerivLpL a b p 1 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] W1p.gradient u := by
  have hcomp : weakDerivLpL a b p 1 1 u =
      (evalIteratedGradient 0).compLp (Wkp.iteratedGradient 0 u) := by
    rw [weakDerivLpL, dite_eq_left rfl, ContinuousLinearMap.comp_apply,
      Wkp.iteratedGradientL_apply]
    rfl
  rw [hcomp, Wkp.iteratedGradient_zero]
  filter_upwards [(evalIteratedGradient 0).coeFn_compLp (W1p.gradient u)] with x hx
  rw [hx, evalIteratedGradient_zero_apply]

/-- Lowering the ambient Sobolev order preserves `weakDerivLpL a b p · j` whenever `j ≤ r`. -/
theorem weakDerivLpL_lowerOrder {r j : ℕ} (hj : j ≤ r)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (r + 1)) :
    weakDerivLpL a b p (r + 1) j u = weakDerivLpL a b p r j (Wkp.lowerOrder r u) := by
  cases j with
  | zero =>
      rw [weakDerivLpL_zero, weakDerivLpL_zero, Wkp.valueL_apply, Wkp.valueL_apply, Wkp.value_succ]
  | succ m =>
      rw [weakDerivLpL, dite_eq_right (by omega), ContinuousLinearMap.comp_apply,
        Wkp.lowerOrderL_apply]

/-- Adjacent scalar weak derivatives extracted by `weakDerivLpL` satisfy `HasWeakLineDerivOn`
in direction `1` on `(a, b)`. -/
theorem hasWeakLineDerivOn_weakDerivLpL : ∀ {k j : ℕ}, j + 1 ≤ k →
    ∀ u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k,
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (weakDerivLpL a b p k j u) (weakDerivLpL a b p k (j + 1) u) 1
  | 0, _, hj, _ => by omega
  | r + 1, j, hj, u => by
      rcases eq_or_lt_of_le hj with heq | hlt
      · have hjr : j = r := by omega
        subst j
        cases r with
        | zero =>
            have hu : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
                (W1p.value u) (W1p.gradient u) 1 := by
              simpa only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul] using
                (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
            rw [weakDerivLpL_zero, Wkp.valueL_apply, Wkp.value_one]
            exact hu.congr_ae_deriv (weakDerivLpL_one_one_ae_eq a b p u).symm
        | succ m =>
            have hF := (Wkp.hasWeakFDerivOn_iteratedGradient m u).hasWeakLineDerivOn (1 : ℝ)
            have hw := hF.clm_comp (evalIteratedGradient m)
            have hlow_comp : weakDerivLpL a b p (m + 2) (m + 1) u =
                (evalIteratedGradient m).compLp
                  (Wkp.iteratedGradient m (Wkp.lowerOrder (m + 1) u)) := by
              rw [weakDerivLpL_lowerOrder a b p (by omega : m + 1 ≤ m + 1) u, weakDerivLpL,
                dite_eq_left rfl, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
              rfl
            have htop_comp : weakDerivLpL a b p (m + 2) (m + 2) u =
                (evalIteratedGradient (m + 1)).compLp (Wkp.iteratedGradient (m + 1) u) := by
              rw [weakDerivLpL, dite_eq_left rfl, ContinuousLinearMap.comp_apply,
                Wkp.iteratedGradientL_apply]
              rfl
            rw [hlow_comp, htop_comp]
            refine (hw.congr_ae ?_).congr_ae_deriv ?_
            · exact Filter.EventuallyEq.symm ((evalIteratedGradient m).coeFn_compLp _)
            · filter_upwards [(evalIteratedGradient (m + 1)).coeFn_compLp
                  (Wkp.iteratedGradient (m + 1) u)] with x hx
              rw [hx, evalIteratedGradient_succ_apply]
      · have hjr : j + 1 ≤ r := by omega
        rw [weakDerivLpL_lowerOrder a b p (by omega : j ≤ r) u,
          weakDerivLpL_lowerOrder a b p hjr u]
        exact hasWeakLineDerivOn_weakDerivLpL hjr (Wkp.lowerOrder r u)

end IteratedScalarDerivs

/-! ### Section 2: Classical `C^k([a, b])` representatives and AC highest derivatives -/

section RepresentativesExplicit

variable (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

private def nthDerivW1pFun (k j : ℕ) (hj : j ≤ k)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  let g := weakDerivLpL a b p (k + 1) j u
  let dg := weakDerivLpL a b p (k + 1) (j + 1) u
  have hweak : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g (fun x ↦ innerSL ℝ (dg x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hline :=
      (hasWeakLineDerivOn_weakDerivLpL a b p (by omega : j + 1 ≤ k + 1) u).smul_direction v
    simp only [smul_eq_mul, mul_one] at hline
    refine hline.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g, dg]
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  TauCeti.W1p.mk g dg hweak

/-- Continuous linear map lifting the `j`-th scalar weak derivative of
`u ∈ W^{k+1, p}(a, b)` into `W^{1, p}(a, b)` for `j ≤ k`. -/
def nthDerivW1pL (k j : ℕ) (hj : j ≤ k) :
    TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1) →L[ℝ]
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  LinearMap.mkContinuous
    { toFun := nthDerivW1pFun a b p k j hj
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext_value
        dsimp only [nthDerivW1pFun]
        rw [TauCeti.W1p.value_mk, map_add, map_add, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk]
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext_value
        dsimp only [nthDerivW1pFun]
        rw [RingHom.id_apply, TauCeti.W1p.value_mk, map_smul, map_smul, TauCeti.W1p.value_mk] }
    (‖weakDerivLpL a b p (k + 1) j‖ + ‖weakDerivLpL a b p (k + 1) (j + 1)‖) fun u ↦ by
      have hsum := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (nthDerivW1pFun a b p k j hj u)
      have hv : TauCeti.W1p.value (nthDerivW1pFun a b p k j hj u) =
          weakDerivLpL a b p (k + 1) j u := TauCeti.W1p.value_mk _ _ _
      have hg : TauCeti.W1p.gradient (nthDerivW1pFun a b p k j hj u) =
          weakDerivLpL a b p (k + 1) (j + 1) u := TauCeti.W1p.gradient_mk _ _ _
      rw [hv, hg] at hsum
      have h1 := ContinuousLinearMap.le_opNorm (weakDerivLpL a b p (k + 1) j) u
      have h2 := ContinuousLinearMap.le_opNorm (weakDerivLpL a b p (k + 1) (j + 1)) u
      change ‖nthDerivW1pFun a b p k j hj u‖ ≤ _
      linarith

end RepresentativesExplicit

section Representatives

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem value_nthDerivW1pFun {k j : ℕ} (hj : j ≤ k)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    TauCeti.W1p.value (nthDerivW1pFun a b p k j hj u) = weakDerivLpL a b p (k + 1) j u :=
  TauCeti.W1p.value_mk _ _ _

private theorem gradient_nthDerivW1pFun {k j : ℕ} (hj : j ≤ k)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    TauCeti.W1p.gradient (nthDerivW1pFun a b p k j hj u) =
      weakDerivLpL a b p (k + 1) (j + 1) u :=
  TauCeti.W1p.gradient_mk _ _ _

/-- The `L^p` value of `nthDerivW1pL a b p k j hj u` equals `weakDerivLpL a b p (k + 1) j u`. -/
theorem value_nthDerivW1pL {k j : ℕ} (hj : j ≤ k)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    TauCeti.W1p.value (nthDerivW1pL a b p k j hj u) = weakDerivLpL a b p (k + 1) j u :=
  value_nthDerivW1pFun hj u

/-- The weak gradient of `nthDerivW1pL a b p k j hj u` equals
`weakDerivLpL a b p (k + 1) (j + 1) u`. -/
theorem gradient_nthDerivW1pL {k j : ℕ} (hj : j ≤ k)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    TauCeti.W1p.gradient (nthDerivW1pL a b p k j hj u) =
      weakDerivLpL a b p (k + 1) (j + 1) u :=
  gradient_nthDerivW1pFun hj u

/-- Continuous linear map taking `u ∈ W^{k+1, p}(a, b)` to the unique continuous representative
on `[a, b]` of its `j`-th derivative for `j ≤ k`. -/
def nthDerivReprL (hab : a < b) (k j : ℕ) (hj : j ≤ k) :
    TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1) →L[ℝ] C(Icc a b, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := p) hab).comp (nthDerivW1pL a b p k j hj)

/-- Definitional formula for `nthDerivReprL`. -/
theorem nthDerivReprL_def (hab : a < b) (k j : ℕ) (hj : j ≤ k) :
    nthDerivReprL (p := p) hab k j hj =
      (TauCeti.W1p.intervalRepresentativeL (p := p) hab).comp (nthDerivW1pL a b p k j hj) := by
  rfl

/-- Evaluation formula for `nthDerivReprL`. -/
theorem nthDerivReprL_apply (hab : a < b) (k j : ℕ) (hj : j ≤ k)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    nthDerivReprL hab k j hj u =
      TauCeti.W1p.intervalRepresentativeL (p := p) hab (nthDerivW1pL a b p k j hj u) := by
  rfl

/-- Almost everywhere on `(a, b)`, `weakDerivLpL a b p (k + 1) j u` agrees with
`nthDerivReprL hab k j hj u`. -/
theorem weakDerivLpL_ae_eq_nthDerivReprL (hab : a < b) {k j : ℕ} (hj : j ≤ k)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    (weakDerivLpL a b p (k + 1) j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ nthDerivReprL hab k j hj u (projIcc a b hab.le t) := by
  rw [← value_nthDerivW1pL hj u]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (nthDerivW1pL a b p k j hj u)

/-- Canonical `C^k([a, b])` representative of `u ∈ W^{k+1, p}(a, b)` extended constantly outside
`[a, b]`. -/
def intervalRepr (hab : a < b) (k : ℕ) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1))
    (t : ℝ) : ℝ :=
  nthDerivReprL hab k 0 (Nat.zero_le k) u (projIcc a b hab.le t)

/-- Definitional formula for `intervalRepr`. -/
theorem intervalRepr_def (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) (t : ℝ) :
    intervalRepr hab k u t =
      nthDerivReprL hab k 0 (Nat.zero_le k) u (projIcc a b hab.le t) := by
  rfl

/-- Almost everywhere on `(a, b)`, `Wkp.value (k + 1) u` agrees with `intervalRepr hab k u`. -/
theorem value_ae_eq_intervalRepr (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    (Wkp.value (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] intervalRepr hab k u := by
  have h := weakDerivLpL_ae_eq_nthDerivReprL hab (Nat.zero_le k) u
  rw [weakDerivLpL_zero, Wkp.valueL_apply] at h
  exact h

/-- Linearity: `intervalRepr` preserves addition pointwise. -/
theorem intervalRepr_add (hab : a < b) (k : ℕ)
    (u v : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) (t : ℝ) :
    intervalRepr hab k (u + v) t = intervalRepr hab k u t + intervalRepr hab k v t := by
  simp [intervalRepr_def, map_add]

/-- Linearity: `intervalRepr` preserves scalar multiplication pointwise. -/
theorem intervalRepr_smul (hab : a < b) (k : ℕ) (c : ℝ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) (t : ℝ) :
    intervalRepr hab k (c • u) t = c * intervalRepr hab k u t := by
  simp [intervalRepr_def, map_smul]

/-- Continuity of `intervalRepr hab k u` on `ℝ`. -/
theorem continuous_intervalRepr (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    Continuous (intervalRepr hab k u) :=
  (nthDerivReprL hab k 0 (Nat.zero_le k) u).continuous.comp continuous_projIcc

/-- Every extended derivative representative `t ↦ nthDerivReprL hab k j (by omega) u (projIcc t)`
has derivative within `[c, d] ⊆ [a, b]` equal to `nthDerivReprL hab k (j + 1) hj u` whenever
`j + 1 ≤ k`. -/
theorem hasDerivWithinAt_nthDerivReprL (hab : a < b) {k j : ℕ} (hj : j + 1 ≤ k)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc c d) :
    HasDerivWithinAt
      (fun s ↦ nthDerivReprL hab k j (by omega) u (projIcc a b hab.le s))
      (nthDerivReprL hab k (j + 1) hj u ⟨t, Icc_subset_Icc hc.1 hd.2 ht⟩) (Icc c d) t := by
  set F : ℝ → ℝ := fun s ↦ nthDerivReprL hab k j (by omega) u (projIcc a b hab.le s)
  set G : ℝ → ℝ := fun s ↦ nthDerivReprL hab k (j + 1) hj u (projIcc a b hab.le s)
  have hGcont : Continuous G :=
    (nthDerivReprL hab k (j + 1) hj u).continuous.comp continuous_projIcc
  have hGae : (TauCeti.W1p.gradient (nthDerivW1pL a b p k j (by omega) u) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo a b)] G := by
    rw [gradient_nthDerivW1pL]
    exact weakDerivLpL_ae_eq_nthDerivReprL hab hj u
  have hprim : HasDerivAt (fun s ↦ F a + ∫ r in a..s, G r) (G t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hGcont.intervalIntegrable a t)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 t)) hGcont.continuousAt
    simpa using h1.const_add (F a)
  have hEq : EqOn F (fun s ↦ F a + ∫ r in a..s, G r) (Icc c d) := by
    intro s hs
    have hsab : s ∈ Icc a b := Icc_subset_Icc hc.1 hd.2 hs
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab
      (nthDerivW1pL a b p k j (by omega) u) ⟨a, left_mem_Icc.2 hab.le⟩ ⟨s, hsab⟩
    have hint : ∫ r in a..s,
        (TauCeti.W1p.gradient (nthDerivW1pL a b p k j (by omega) u) : ℝ → ℝ) r =
        ∫ r in a..s, G r := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hGae
      filter_upwards [hae, volume.ae_ne b] with r hr hneb hrI
      rw [uIoc_of_le hsab.1] at hrI
      exact hr ⟨hrI.1, lt_of_le_of_ne (le_trans hrI.2 hsab.2) hneb⟩
    have hFa : F a = nthDerivReprL hab k j (by omega) u ⟨a, left_mem_Icc.2 hab.le⟩ := by
      simp only [F, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
    have hFs : F s = nthDerivReprL hab k j (by omega) u ⟨s, hsab⟩ := by
      simp only [F, projIcc_of_mem hab.le hsab]
    rw [← nthDerivReprL_apply hab k j (by omega) u] at hftc
    rw [← hFs, ← hFa, hint] at hftc
    linarith
  have ht_ab : t ∈ Icc a b := Icc_subset_Icc hc.1 hd.2 ht
  have hGt : G t = nthDerivReprL hab k (j + 1) hj u ⟨t, ht_ab⟩ := by
    simp only [G, projIcc_of_mem hab.le ht_ab]
  rw [← hGt]
  exact (hprim.hasDerivWithinAt).congr hEq (hEq ht)

/-- On any nondegenerate closed subinterval `[c, d] ⊆ [a, b]` (`c < d`), the `j`-th
within-interval derivative of `intervalRepr hab k u` agrees pointwise with
`nthDerivReprL hab k j hj u` for every `j ≤ k`. -/
theorem iteratedDerivWithin_intervalRepr_eq (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) :
    ∀ (j : ℕ) (hj : j ≤ k) {t : ℝ} (ht : t ∈ Icc c d),
      iteratedDerivWithin j (intervalRepr hab k u) (Icc c d) t =
        nthDerivReprL hab k j hj u ⟨t, Icc_subset_Icc hc.1 hd.2 ht⟩
  | 0, _, t, ht => by
      simp only [iteratedDerivWithin_zero, intervalRepr_def,
        projIcc_of_mem hab.le (Icc_subset_Icc hc.1 hd.2 ht)]
  | j + 1, hj, t, ht => by
      have hu : UniqueDiffOn ℝ (Icc c d) := uniqueDiffOn_Icc hcd
      have hprev : EqOn (iteratedDerivWithin j (intervalRepr hab k u) (Icc c d))
          (fun s ↦ nthDerivReprL hab k j (by omega) u (projIcc a b hab.le s)) (Icc c d) := by
        intro s hs
        dsimp only
        rw [iteratedDerivWithin_intervalRepr_eq hab k u hc hd hcd j (by omega) hs,
          projIcc_of_mem hab.le (Icc_subset_Icc hc.1 hd.2 hs)]
      have hderiv := (hasDerivWithinAt_nthDerivReprL hab hj u hc hd ht).derivWithin (hu t ht)
      rw [iteratedDerivWithin_succ, derivWithin_congr hprev (hprev ht), hderiv]

/-- The canonical representative `intervalRepr hab k u` belongs to `C^k([c, d])` for every
nondegenerate `[c, d] ⊆ [a, b]`. -/
theorem contDiffOn_intervalRepr_Icc (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) :
    ContDiffOn ℝ k (intervalRepr hab k u) (Icc c d) := by
  have haux : ∀ (j : ℕ) (hj : j ≤ k),
      ContDiffOn ℝ (k - j : ℕ)
        (fun s ↦ nthDerivReprL hab k j hj u (projIcc a b hab.le s)) (Icc c d) := by
    intro j hj
    induction hdiff : k - j generalizing j with
    | zero =>
        rw [Nat.cast_zero, contDiffOn_zero]
        exact ((nthDerivReprL hab k j hj u).continuous.comp continuous_projIcc).continuousOn
    | succ m ih =>
        have hjk : j + 1 ≤ k := by omega
        have hkm : k - (j + 1) = m := by omega
        have hih := ih (j + 1) hjk hkm
        set F : ℝ → ℝ := fun s ↦ nthDerivReprL hab k j hj u (projIcc a b hab.le s)
        set G : ℝ → ℝ := fun s ↦ nthDerivReprL hab k (j + 1) hjk u (projIcc a b hab.le s)
        have hhas : ∀ s ∈ Icc c d, HasDerivWithinAt F (G s) (Icc c d) s := fun s hs ↦ by
          have hsab : s ∈ Icc a b := Icc_subset_Icc hc.1 hd.2 hs
          have hGs : G s = nthDerivReprL hab k (j + 1) hjk u ⟨s, hsab⟩ := by
            simp only [G, projIcc_of_mem hab.le hsab]
          rw [hGs]
          exact hasDerivWithinAt_nthDerivReprL hab hjk u hc hd hs
        have hdiffF : DifferentiableOn ℝ F (Icc c d) := fun s hs ↦
          (hhas s hs).differentiableWithinAt
        have hderivF : EqOn (derivWithin F (Icc c d)) G (Icc c d) := fun s hs ↦
          (hhas s hs).derivWithin (uniqueDiffOn_Icc hcd s hs)
        rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 by norm_cast,
          contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hcd)]
        exact ⟨hdiffF, fun h ↦ by simp at h, hih.congr hderivF⟩
  exact (haux 0 (Nat.zero_le k)).congr fun s _ ↦ (intervalRepr_def hab k u s).symm

/-- The canonical representative `intervalRepr hab k u` belongs to `C^k([a, b])`. -/
theorem contDiffOn_intervalRepr (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    ContDiffOn ℝ k (intervalRepr hab k u) (Icc a b) :=
  contDiffOn_intervalRepr_Icc hab k u (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

/-- The `k`-th within-interval derivative of `intervalRepr hab k u` is absolutely continuous
on every subinterval `[c, d] ⊆ [a, b]` (`c < d`). -/
theorem absolutelyContinuousOnInterval_iteratedDerivWithin_intervalRepr (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) :
    AbsolutelyContinuousOnInterval
      (iteratedDerivWithin k (intervalRepr hab k u) (uIcc c d)) c d := by
  have hAC := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab
    (nthDerivW1pL a b p k k le_rfl u)
  have hsub : uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hcd.le, uIcc_of_le hab.le]
    exact Icc_subset_Icc hc.1 hd.2
  have hACcd := hAC.mono hsub
  refine hACcd.congr fun t ht ↦ ?_
  rw [uIcc_of_le hcd.le] at ht ⊢
  dsimp only
  rw [iteratedDerivWithin_intervalRepr_eq hab k u hc hd hcd k le_rfl ht,
    projIcc_of_mem hab.le (Icc_subset_Icc hc.1 hd.2 ht), nthDerivReprL_apply]

/-- Almost everywhere on `(c, d) ⊆ (a, b)`, the `(k + 1)`-st within-interval derivative of
`intervalRepr hab k u` agrees with the `(k + 1)`-st weak derivative `weakDerivLpL`. -/
theorem ae_iteratedDerivWithin_succ_intervalRepr (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) :
    ∀ᵐ t ∂volume, t ∈ uIoc c d →
      iteratedDerivWithin (k + 1) (intervalRepr hab k u) (uIcc c d) t =
        weakDerivLpL a b p (k + 1) (k + 1) u t := by
  have hae := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab
    (nthDerivW1pL a b p k k le_rfl u)
  filter_upwards [hae, volume.ae_ne c, volume.ae_ne d] with t ht hne_c hne_d hmem
  rw [uIoc_of_le hcd.le] at hmem
  have hmem_Ioo : t ∈ Ioo c d := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne_d⟩
  have hmem_ab : t ∈ uIoc a b := by
    rw [uIoc_of_le hab.le]
    exact ⟨lt_of_le_of_lt hc.1 hmem_Ioo.1, hmem_Ioo.2.le.trans hd.2⟩
  have hderivAt := ht hmem_ab
  have hcongr : iteratedDerivWithin k (intervalRepr hab k u) (uIcc c d) =ᶠ[𝓝 t]
      fun s ↦ nthDerivReprL hab k k le_rfl u (projIcc a b hab.le s) := by
    filter_upwards [Ioo_mem_nhds hmem_Ioo.1 hmem_Ioo.2] with s hs
    have hs_Icc : s ∈ Icc c d := Ioo_subset_Icc_self hs
    rw [uIcc_of_le hcd.le,
      iteratedDerivWithin_intervalRepr_eq hab k u hc hd hcd k le_rfl hs_Icc,
      projIcc_of_mem hab.le (Icc_subset_Icc hc.1 hd.2 hs_Icc)]
  have hnhds : uIcc c d ∈ 𝓝 t := by
    rw [uIcc_of_le hcd.le]
    exact Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hnhds, hcongr.deriv_eq]
  change deriv (fun s ↦ TauCeti.W1p.intervalRepresentativeL hab
    (nthDerivW1pL a b p k k le_rfl u) (projIcc a b hab.le s)) t = _
  rw [hderivAt.deriv, gradient_nthDerivW1pL]

end Representatives

/-! ### Section 3: Taylor polynomials and `L^1`, `L^2`, `L^\infty` subinterval bounds -/

section TaylorApproximation

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Degree-`≤ k` Taylor polynomial of `u ∈ W^{k+1, p}(a, b)` centered at `x₀ ∈ [a, b]`. -/
def taylorPoly (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) (x₀ : Icc a b) : ℝ[X] :=
  ∑ j : Fin (k + 1),
    Polynomial.C (nthDerivReprL hab k j.val (Nat.le_of_lt_succ j.isLt) u x₀ /
      (j.val.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀.val) ^ j.val

/-- Definitional formula for `taylorPoly`. -/
theorem taylorPoly_def (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) (x₀ : Icc a b) :
    taylorPoly hab k u x₀ =
      ∑ j : Fin (k + 1),
        Polynomial.C (nthDerivReprL hab k j.val (Nat.le_of_lt_succ j.isLt) u x₀ /
          (j.val.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀.val) ^ j.val := by
  rfl

/-- Evaluation formula for `taylorPoly`. -/
@[simp]
theorem taylorPoly_eval (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) (x₀ : Icc a b) (x : ℝ) :
    (taylorPoly hab k u x₀).eval x =
      ∑ j : Fin (k + 1),
        (nthDerivReprL hab k j.val (Nat.le_of_lt_succ j.isLt) u x₀ / (j.val.factorial : ℝ)) *
          (x - x₀.val) ^ j.val := by
  simp [taylorPoly_def, Polynomial.eval_finsetSum]

/-- `taylorPoly hab k u x₀` belongs to `Polynomial.degreeLE ℝ k`. -/
theorem taylorPoly_mem_degreeLE (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) (x₀ : Icc a b) :
    taylorPoly hab k u x₀ ∈ Polynomial.degreeLE ℝ k := by
  rw [taylorPoly_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Polynomial.mem_degreeLE]
  have h1 : (Polynomial.C (nthDerivReprL hab k j.val (Nat.le_of_lt_succ j.isLt) u x₀ /
      (j.val.factorial : ℝ))).degree ≤ 0 := Polynomial.degree_C_le
  have h2 : ((Polynomial.X - Polynomial.C x₀.val) ^ j.val).degree ≤ (j.val : WithBot ℕ) := by
    calc ((Polynomial.X - Polynomial.C x₀.val) ^ j.val).degree
        ≤ j.val • (Polynomial.X - Polynomial.C x₀.val).degree :=
          Polynomial.degree_pow_le (Polynomial.X - Polynomial.C x₀.val) j.val
      _ = j.val • (1 : WithBot ℕ) := by rw [Polynomial.degree_X_sub_C]
      _ = (j.val : WithBot ℕ) := by simp [nsmul_eq_mul]
  calc (Polynomial.C (nthDerivReprL hab k j.val (Nat.le_of_lt_succ j.isLt) u x₀ /
        (j.val.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀.val) ^ j.val).degree
      ≤ (Polynomial.C (nthDerivReprL hab k j.val (Nat.le_of_lt_succ j.isLt) u x₀ /
          (j.val.factorial : ℝ))).degree +
          ((Polynomial.X - Polynomial.C x₀.val) ^ j.val).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ 0 + (j.val : WithBot ℕ) := add_le_add h1 h2
    _ = (j.val : WithBot ℕ) := zero_add _
    _ ≤ (k : WithBot ℕ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)

private theorem taylorPoly_eval_eq_taylorWithinEval (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) {x₀ : Icc a b}
    (hx₀ : x₀.val ∈ Icc c d) (x : ℝ) :
    (taylorPoly hab k u x₀).eval x =
      taylorWithinEval (intervalRepr hab k u) k (Icc c d) x₀.val x := by
  rw [taylorPoly_eval, taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_intervalRepr_eq hab k u hc hd hcd j.val (Nat.le_of_lt_succ j.isLt) hx₀,
    smul_eq_mul]
  have hx₀eq : (⟨x₀.val, Icc_subset_Icc hc.1 hd.2 hx₀⟩ : Icc a b) = x₀ := Subtype.ext rfl
  rw [hx₀eq]
  ring

/-- Evaluating `taylorPoly hab k u x₀` at `x₀` recovers `intervalRepr hab k u x₀`. -/
theorem taylorPoly_eval_self (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) (x₀ : Icc a b) :
    (taylorPoly hab k u x₀).eval x₀.val = intervalRepr hab k u x₀.val := by
  rw [taylorPoly_eval, Fin.sum_univ_succ]
  have h0 : nthDerivReprL hab k 0 (Nat.le_of_lt_succ (0 : Fin (k + 1)).isLt) u x₀ =
      intervalRepr hab k u x₀.val := by
    rw [intervalRepr_def, projIcc_of_mem hab.le x₀.property]
  simp [h0, zero_pow (Nat.succ_ne_zero _)]

/-- **Integral Taylor remainder formula for `W^{k+1, p}(a, b)`.**
For any `x₀, x ∈ [a, b]`,
`intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x` equals the integral of
`((x - t) ^ k / k!) * weakDerivLpL a b p (k + 1) (k + 1) u t` from `x₀` to `x`. -/
theorem intervalRepr_sub_taylorPoly_eq_integral (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1))
    {x₀ : Icc a b} {x : ℝ} (hx : x ∈ Icc a b) :
    intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x =
      ∫ t in x₀.val..x, ((x - t) ^ k / (k.factorial : ℝ)) *
        weakDerivLpL a b p (k + 1) (k + 1) u t := by
  rcases eq_or_ne x₀.val x with heq | hne
  · rw [← heq, taylorPoly_eval_self, sub_self, intervalIntegral.integral_same]
  · set c := min x₀.val x
    set d := max x₀.val x
    have hcd : c < d := lt_of_le_of_ne min_le_max fun h ↦
      hne (by rcases le_total x₀.val x with hle | hle <;> simp_all [c, d])
    have hc : c ∈ Icc a b := ⟨le_min x₀.property.1 hx.1, (min_le_left _ _).trans x₀.property.2⟩
    have hd : d ∈ Icc a b := ⟨x₀.property.1.trans (le_max_left _ _), max_le x₀.property.2 hx.2⟩
    have hx₀cd : x₀.val ∈ Icc c d := ⟨min_le_left _ _, le_max_left _ _⟩
    have hIcc : uIcc x₀.val x = Icc c d := rfl
    have hcont : ContDiffOn ℝ k (intervalRepr hab k u) (uIcc x₀.val x) := by
      rw [hIcc]
      exact contDiffOn_intervalRepr_Icc hab k u hc hd hcd
    have hAC' : AbsolutelyContinuousOnInterval
        (iteratedDerivWithin k (intervalRepr hab k u) (uIcc c d)) c d :=
      absolutelyContinuousOnInterval_iteratedDerivWithin_intervalRepr hab k u hc hd hcd
    have hAC : AbsolutelyContinuousOnInterval
        (iteratedDerivWithin k (intervalRepr hab k u) (uIcc x₀.val x)) x₀.val x := by
      rcases le_or_gt x₀.val x with hle | hgt
      · have hceq : c = x₀.val := min_eq_left hle
        have hdeq : d = x := max_eq_right hle
        simpa [c, d, hceq, hdeq] using hAC'
      · have hceq : c = x := min_eq_right hgt.le
        have hdeq : d = x₀.val := max_eq_left hgt.le
        have hx₀x : x₀.val = d := hdeq.symm
        have hxx : x = c := hceq.symm
        rw [hIcc, hx₀x, hxx, ← uIcc_of_le hcd.le]
        exact hAC'.symm
    have hrem := taylor_integral_remainder_of_absolutelyContinuous hcont hAC
    have hpoly : taylorWithinEval (intervalRepr hab k u) k (uIcc x₀.val x) x₀.val x =
        (taylorPoly hab k u x₀).eval x := by
      rw [hIcc]
      exact (taylorPoly_eval_eq_taylorWithinEval hab k u hc hd hcd hx₀cd x).symm
    rw [← hpoly, hrem]
    refine intervalIntegral.integral_congr_ae ?_
    have hae := ae_iteratedDerivWithin_succ_intervalRepr hab k u hc hd hcd
    filter_upwards [hae] with t ht hmem
    have hmem_cd : t ∈ uIoc c d := by
      rcases le_or_gt x₀.val x with hle | hgt
      · simpa [c, d, min_eq_left hle, max_eq_right hle] using hmem
      · simpa [c, d, min_eq_right hgt.le, max_eq_left hgt.le, uIoc_comm] using hmem
    have huIcc : uIcc x₀.val x = uIcc c d := by rw [hIcc, uIcc_of_le hcd.le]
    rw [huIcc, ht hmem_cd]

/-- Pointwise `L¹`-remainder bound on a subinterval `[c, d] ⊆ [a, b]` (`c < d`) for any
`u ∈ W^{k+1, p}(a, b)` and center `x₀ ∈ [c, d]`. -/
theorem abs_intervalRepr_sub_taylorPoly_le_integral_abs (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) {x₀ : Icc a b}
    (hx₀ : x₀.val ∈ Icc c d) {x : ℝ} (hx : x ∈ Icc c d) :
    |intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x| ≤
      ((d - c) ^ k / (k.factorial : ℝ)) *
        ∫ t in Ioo c d, |weakDerivLpL a b p (k + 1) (k + 1) u t| := by
  set g : ℝ → ℝ := ⇑(weakDerivLpL a b p (k + 1) (k + 1) u)
  have hxab : x ∈ Icc a b := Icc_subset_Icc hc.1 hd.2 hx
  rw [intervalRepr_sub_taylorPoly_eq_integral hab k u hxab]
  have hg_int_ab : IntegrableOn g (Ioo a b) volume :=
    (Lp.memLp (weakDerivLpL a b p (k + 1) (k + 1) u)).integrable Fact.out
  have hg_int_cd : IntegrableOn g (Ioo c d) volume :=
    hg_int_ab.mono_set (Ioo_subset_Ioo hc.1 hd.2)
  have hg_int_Icc : IntegrableOn g (Icc c d) volume := by
    simpa only [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc] using hg_int_cd
  have hsub : uIoc x₀.val x ⊆ Icc c d := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx₀ hx)
  set c' := min x₀.val x
  set d' := max x₀.val x
  have hc'd' : c' ≤ d' := min_le_max
  have hIoc_sub : Ioc c' d' ⊆ Icc c d := by
    change uIoc x₀.val x ⊆ Icc c d
    exact hsub
  have hint_prod : IntegrableOn (fun t ↦ ((x - t) ^ k / (k.factorial : ℝ)) * g t)
      (Ioc c' d') volume := by
    have hcont : ContinuousOn (fun t ↦ (x - t) ^ k / (k.factorial : ℝ)) (Icc c d) := by fun_prop
    exact (hg_int_Icc.continuousOn_mul hcont isCompact_Icc).mono_set hIoc_sub
  have hsym : |∫ t in x₀.val..x, ((x - t) ^ k / (k.factorial : ℝ)) * g t| =
      |∫ t in c'..d', ((x - t) ^ k / (k.factorial : ℝ)) * g t| := by
    rcases le_or_gt x₀.val x with hle | hgt
    · simp [c', d', min_eq_left hle, max_eq_right hle]
    · rw [intervalIntegral.integral_symm, abs_neg]
      simp [c', d', min_eq_right hgt.le, max_eq_left hgt.le]
  rw [hsym, intervalIntegral.integral_of_le hc'd']
  have hle_Ioc : |∫ t in Ioc c' d', ((x - t) ^ k / (k.factorial : ℝ)) * g t| ≤
      ∫ t in Ioc c' d', ((d - c) ^ k / (k.factorial : ℝ)) * |g t| := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint_prod.norm
        ((IntegrableOn.mono_set hg_int_Icc.abs hIoc_sub).const_mul _)
        measurableSet_Ioc fun t ht ↦ ?_)
    have ht_cd : t ∈ Icc c d := hIoc_sub ht
    have hxt : |x - t| ≤ d - c := abs_sub_le_iff.2 ⟨by linarith [hx.2, ht_cd.1],
      by linarith [hx.1, ht_cd.2]⟩
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (g t))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxt k) hfac_pos.le
  refine hle_Ioc.trans ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∫ t in Ioc c' d', |g t| ≤ ∫ t in Icc c d, |g t| :=
    setIntegral_mono_set hg_int_Icc.abs (ae_of_all _ fun _ ↦ abs_nonneg _) hIoc_sub.eventuallySubset
  have h2 : ∫ t in Icc c d, |g t| = ∫ t in Ioo c d, |g t| := by
    simp only [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact h1.trans_eq h2

/-- Cellwise `L¹` Taylor approximation bound on `[c, d] ⊆ [a, b]` (`c < d`) for any
`u ∈ W^{k+1, p}(a, b)` and center `x₀ ∈ [c, d]`. -/
theorem setIntegral_abs_intervalRepr_sub_taylorPoly_le_one (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) {x₀ : Icc a b}
    (hx₀ : x₀.val ∈ Icc c d) :
    ∫ x in Ioo c d, |intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x| ≤
      ((d - c) ^ (k + 1) / (k.factorial : ℝ)) *
        ∫ t in Ioo c d, |weakDerivLpL a b p (k + 1) (k + 1) u t| := by
  set M := ((d - c) ^ k / (k.factorial : ℝ)) *
    ∫ t in Ioo c d, |weakDerivLpL a b p (k + 1) (k + 1) u t|
  have hpoly_cont : Continuous fun x ↦ (taylorPoly hab k u x₀).eval x := by
    simp only [taylorPoly_eval]
    fun_prop
  have hcont : Continuous fun x ↦ |intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x| :=
    ((continuous_intervalRepr hab k u).sub hpoly_cont).abs
  have hint : IntegrableOn
      (fun x ↦ |intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x|) (Ioo c d) volume :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hle : ∫ x in Ioo c d, |intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x| ≤
      ∫ _ in Ioo c d, M :=
    setIntegral_mono_on hint (integrableOn_const (C := M) (by simp)) measurableSet_Ioo fun x hx ↦
      abs_intervalRepr_sub_taylorPoly_le_integral_abs hab k u hc hd hcd hx₀
        (Ioo_subset_Icc_self hx)
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hcd.le)]
  dsimp only [M]
  rw [pow_succ]
  ring

/-- Pointwise squared `L²` Taylor approximation bound on `[c, d] ⊆ [a, b]` (`c < d`) when the
`(k + 1)`-st weak derivative belongs to `L²(c, d)`. -/
theorem sq_intervalRepr_sub_taylorPoly_le_two (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) {x₀ : Icc a b}
    (hx₀ : x₀.val ∈ Icc c d)
    (hg₂ : MemLp (weakDerivLpL a b p (k + 1) (k + 1) u : ℝ → ℝ) 2 (volume.restrict (Ioo c d)))
    {x : ℝ} (hx : x ∈ Icc c d) :
    (intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x) ^ 2 ≤
      ((d - c) ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2) *
        ∫ t in Ioo c d, (weakDerivLpL a b p (k + 1) (k + 1) u t) ^ 2 := by
  set g : ℝ → ℝ := ⇑(weakDerivLpL a b p (k + 1) (k + 1) u)
  have hpt := abs_intervalRepr_sub_taylorPoly_le_integral_abs hab k u hc hd hcd hx₀ hx
  have hsq1 : (intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x) ^ 2 ≤
      (((d - c) ^ k / (k.factorial : ℝ)) * ∫ t in Ioo c d, |g t|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
  rw [← MeasureTheory.integral_const_mul] at hsq1
  have hfin : IsFiniteMeasure (volume.restrict (Ioo c d)) := ⟨by simp⟩
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const ((d - c) ^ k / (k.factorial : ℝ)) :
      MemLp (fun _ : ℝ ↦ (d - c) ^ k / (k.factorial : ℝ)) 2 (volume.restrict (Ioo c d)))
    hg₂.norm
  have hvol : ∫ _ in Ioo c d, ((d - c) ^ k / (k.factorial : ℝ)) ^ 2 =
      (d - c) * ((d - c) ^ k / (k.factorial : ℝ)) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hcd.le)]
  have hgsq : ∫ t in Ioo c d, ‖g t‖ ^ 2 = ∫ t in Ioo c d, (g t) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  calc (intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x) ^ 2
      ≤ (∫ t in Ioo c d, ((d - c) ^ k / (k.factorial : ℝ)) * |g t|) ^ 2 := hsq1
    _ ≤ (∫ t in Ioo c d, ((d - c) ^ k / (k.factorial : ℝ)) ^ 2) *
          (∫ t in Ioo c d, ‖g t‖ ^ 2) := by
        simpa only [Real.norm_eq_abs] using hcs
    _ = ((d - c) * ((d - c) ^ k / (k.factorial : ℝ)) ^ 2) * ∫ t in Ioo c d, (g t) ^ 2 := by
        rw [hvol, hgsq]
    _ = ((d - c) ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2) * ∫ t in Ioo c d, (g t) ^ 2 := by
        rw [div_pow, ← pow_mul, mul_comm k 2, pow_succ']
        ring

/-- Cellwise `L²` Taylor approximation bound on `[c, d] ⊆ [a, b]` (`c < d`) when the
`(k + 1)`-st weak derivative belongs to `L²(c, d)`. -/
theorem setIntegral_sq_intervalRepr_sub_taylorPoly_le_two (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) {x₀ : Icc a b}
    (hx₀ : x₀.val ∈ Icc c d)
    (hg₂ : MemLp (weakDerivLpL a b p (k + 1) (k + 1) u : ℝ → ℝ) 2 (volume.restrict (Ioo c d))) :
    ∫ x in Ioo c d, (intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x) ^ 2 ≤
      ((d - c) ^ (2 * (k + 1)) / (k.factorial : ℝ) ^ 2) *
        ∫ t in Ioo c d, (weakDerivLpL a b p (k + 1) (k + 1) u t) ^ 2 := by
  set M := ((d - c) ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2) *
    ∫ t in Ioo c d, (weakDerivLpL a b p (k + 1) (k + 1) u t) ^ 2
  have hpoly_cont : Continuous fun x ↦ (taylorPoly hab k u x₀).eval x := by
    simp only [taylorPoly_eval]
    fun_prop
  have hcont : Continuous fun x ↦ (intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x) ^ 2 :=
    ((continuous_intervalRepr hab k u).sub hpoly_cont).pow 2
  have hint : IntegrableOn
      (fun x ↦ (intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x) ^ 2) (Ioo c d) volume :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hle : ∫ x in Ioo c d, (intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x) ^ 2 ≤
      ∫ _ in Ioo c d, M :=
    setIntegral_mono_on hint (integrableOn_const (C := M) (by simp)) measurableSet_Ioo fun x hx ↦
      sq_intervalRepr_sub_taylorPoly_le_two hab k u hc hd hcd hx₀ hg₂ (Ioo_subset_Icc_self hx)
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hcd.le)]
  dsimp only [M]
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
  ring

/-- Pointwise `L^∞`-style Taylor approximation bound on `[c, d] ⊆ [a, b]` (`c < d`) from an
almost-everywhere upper bound `M` on `|weakDerivLpL a b p (k + 1) (k + 1) u|` on `(c, d)`. -/
theorem abs_intervalRepr_sub_taylorPoly_le_of_ae_le (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {c d M : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) {x₀ : Icc a b}
    (hx₀ : x₀.val ∈ Icc c d)
    (hM : ∀ᵐ t ∂volume.restrict (Ioo c d), |weakDerivLpL a b p (k + 1) (k + 1) u t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc c d) :
    |intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x| ≤
      ((d - c) ^ (k + 1) / (k.factorial : ℝ)) * M := by
  set g : ℝ → ℝ := ⇑(weakDerivLpL a b p (k + 1) (k + 1) u)
  have hg_int_ab : IntegrableOn g (Ioo a b) volume :=
    (Lp.memLp (weakDerivLpL a b p (k + 1) (k + 1) u)).integrable Fact.out
  have hg_int : IntegrableOn (fun t ↦ |g t|) (Ioo c d) volume :=
    (hg_int_ab.mono_set (Ioo_subset_Ioo hc.1 hd.2)).abs
  have hpt := abs_intervalRepr_sub_taylorPoly_le_integral_abs hab k u hc hd hcd hx₀ hx
  have hint_le : ∫ t in Ioo c d, |g t| ≤ ∫ _ in Ioo c d, M :=
    setIntegral_mono_ae_restrict hg_int (integrableOn_const (C := M) (by simp)) hM
  have hconst : ∫ _ in Ioo c d, M = (d - c) * M := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hcd.le)]
  calc |intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x|
      ≤ ((d - c) ^ k / (k.factorial : ℝ)) * ∫ t in Ioo c d, |g t| := hpt
    _ ≤ ((d - c) ^ k / (k.factorial : ℝ)) * ((d - c) * M) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hconst) (by positivity)
    _ = ((d - c) ^ (k + 1) / (k.factorial : ℝ)) * M := by rw [pow_succ]; ring

/-- Pointwise `L^∞` Taylor approximation bound on `[c, d] ⊆ [a, b]` (`c < d`) for
`u ∈ W^{k+1, ∞}(a, b)` and center `x₀ ∈ [c, d]`. -/
theorem abs_intervalRepr_sub_taylorPoly_le_top (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ (k + 1)) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) {x₀ : Icc a b}
    (hx₀ : x₀.val ∈ Icc c d) {x : ℝ} (hx : x ∈ Icc c d) :
    |intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x| ≤
      ((d - c) ^ (k + 1) / (k.factorial : ℝ)) *
        ‖weakDerivLpL a b ⊤ (k + 1) (k + 1) u‖ := by
  have hae : ∀ᵐ t ∂volume.restrict (Ioo a b),
      |weakDerivLpL a b ⊤ (k + 1) (k + 1) u t| ≤
        ‖weakDerivLpL a b ⊤ (k + 1) (k + 1) u‖ := by
    simpa only [Real.norm_eq_abs] using
      Lp.ae_norm_le_norm_top (weakDerivLpL a b ⊤ (k + 1) (k + 1) u)
  exact abs_intervalRepr_sub_taylorPoly_le_of_ae_le hab k u hc hd hcd hx₀
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hc.1 hd.2) hae) hx

end TaylorApproximation

/-! ### Section 4: Classical constructors, polynomial exactness, and monomial witness -/

section ConstructorsAndWitnesses

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem contDiffAt_of_contDiffOn_Ioo {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Ioo a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ k f x :=
  (hf x hx).contDiffAt (isOpen_Ioo.mem_nhds hx)

private theorem contDiffOn_iteratedDeriv_Ioo {f : ℝ → ℝ} :
    ∀ (j n : ℕ), ContDiffOn ℝ ((n + j : ℕ) : ℕ∞ω) f (Ioo a b) →
      ContDiffOn ℝ (n : ℕ∞ω) (iteratedDeriv j f) (Ioo a b)
  | 0, n, hf => by simpa using hf
  | j + 1, n, hf => by
      have hd : ContDiffOn ℝ ((n + j : ℕ) : ℕ∞ω) (deriv f) (Ioo a b) :=
        hf.deriv_of_isOpen isOpen_Ioo (by norm_cast)
      exact (contDiffOn_iteratedDeriv_Ioo j n hd).congr fun x _ ↦ congrFun iteratedDeriv_succ' x

private theorem exists_wkp_succ_aux : ∀ (r : ℕ) {f : ℝ → ℝ},
    ContDiffOn ℝ (r + 1 : ℕ) f (Ioo a b) →
    (∀ j ≤ r + 1, MemLp (iteratedDeriv j f) p (volume.restrict (Ioo a b))) →
    ∃ u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (r + 1),
      (∀ (j : ℕ), j ≤ r + 1 →
        (weakDerivLpL a b p (r + 1) j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          iteratedDeriv j f) ∧
      (Wkp.iteratedGradient r u : ℝ → IteratedGradient ℝ r) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ singletonSMulL r (iteratedDeriv (r + 1) f x)
  | 0, f, hf, hmem => by
      have h0 := hmem 0 (by omega)
      have h1 := hmem 1 (by omega)
      have hd₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (iteratedDeriv 1 f) 1 := by
        have hcont0 : LocallyIntegrableOn f (Ioo a b) volume :=
          hf.continuousOn.locallyIntegrableOn measurableSet_Ioo
        have hderiv_eq : EqOn (iteratedDeriv 1 f) (deriv f) (Ioo a b) := fun x _ ↦ by
          rw [iteratedDeriv_one]
        have hcont1 : ContinuousOn (deriv f) (Ioo a b) :=
          hf.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
        have hloc1 : LocallyIntegrableOn (iteratedDeriv 1 f) (Ioo a b) volume :=
          (hcont1.congr hderiv_eq).locallyIntegrableOn measurableSet_Ioo
        refine hasWeakLineDerivOn_of_hasLineDerivAt hcont0 hloc1 fun x hx ↦ ?_
        have hdiff : DifferentiableAt ℝ f x :=
          (contDiffAt_of_contDiffOn_Ioo hf hx).differentiableAt one_ne_zero
        rw [iteratedDeriv_one]
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
      have hF : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (h0.toLp f)
          (fun x ↦ innerSL ℝ (h1.toLp (iteratedDeriv 1 f) x)) := by
        refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
        have hsmul := hd₁.smul_direction v
        simp only [smul_eq_mul, mul_one] at hsmul
        refine (hsmul.congr_ae h0.coeFn_toLp.symm).congr_ae_deriv ?_
        filter_upwards [h1.coeFn_toLp] with x hx
        simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
          conj_trivial]
      let u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1 :=
        TauCeti.W1p.mk (h0.toLp f) (h1.toLp (iteratedDeriv 1 f)) hF
      refine ⟨u, fun j hj ↦ ?_, ?_⟩
      · have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · rw [weakDerivLpL_zero, Wkp.valueL_apply, Wkp.value_one, TauCeti.W1p.value_mk]
          exact h0.coeFn_toLp
        · rw [weakDerivLpL, dite_eq_left rfl, ContinuousLinearMap.comp_apply,
            Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_zero, TauCeti.W1p.gradient_mk]
          change ((evalIteratedGradient 0).compLp (h1.toLp (iteratedDeriv 1 f)) : ℝ → ℝ) =ᵐ[
              volume.restrict (Ioo a b)] iteratedDeriv 1 f
          filter_upwards [(evalIteratedGradient 0).coeFn_compLp (h1.toLp (iteratedDeriv 1 f)),
            h1.coeFn_toLp] with x hx1 hx2
          rw [hx1, evalIteratedGradient_zero_apply, hx2]
      · rw [Wkp.iteratedGradient_zero, TauCeti.W1p.gradient_mk]
        filter_upwards [h1.coeFn_toLp] with x hx
        rw [hx, singletonSMulL_zero_apply]
  | r + 1, f, hf, hmem => by
      have hf_prev : ContDiffOn ℝ (r + 1 : ℕ) f (Ioo a b) :=
        hf.of_le (by exact_mod_cast Nat.le_succ (r + 1))
      have hmem_prev : ∀ j ≤ r + 1, MemLp (iteratedDeriv j f) p (volume.restrict (Ioo a b)) :=
        fun j hj ↦ hmem j (hj.trans (Nat.le_succ (r + 1)))
      obtain ⟨u, hu_weak, hu_grad⟩ := exists_wkp_succ_aux r hf_prev hmem_prev
      have htop := hmem (r + 2) le_rfl
      let D : Lp (IteratedGradient ℝ (r + 1)) p (volume.restrict (Ioo a b)) :=
        (singletonSMulL (r + 1)).compLpL p (volume.restrict (Ioo a b))
          (htop.toLp (iteratedDeriv (r + 2) f))
      have hDae : (D : ℝ → IteratedGradient ℝ (r + 1)) =ᵐ[volume.restrict (Ioo a b)]
          fun x ↦ singletonSMulL (r + 1) (iteratedDeriv (r + 2) f x) := by
        filter_upwards [(singletonSMulL (r + 1)).coeFn_compLpL (μ := volume.restrict (Ioo a b))
          (p := p) (htop.toLp (iteratedDeriv (r + 2) f)), htop.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
      have hf_iter_cd : ContDiffOn ℝ 1 (iteratedDeriv (r + 1) f) (Ioo a b) := by
        simpa using contDiffOn_iteratedDeriv_Ioo (r + 1) 1 (by simpa [add_comm] using hf)
      have hcont0 : LocallyIntegrableOn (fun x ↦ singletonSMulL r (iteratedDeriv (r + 1) f x))
          (Ioo a b) volume :=
        ((singletonSMulL r).continuous.comp_continuousOn
          hf_iter_cd.continuousOn).locallyIntegrableOn measurableSet_Ioo
      have hderiv_eq : EqOn (iteratedDeriv (r + 2) f) (deriv (iteratedDeriv (r + 1) f))
          (Ioo a b) := fun x _ ↦ by rw [iteratedDeriv_succ]
      have hcont1 : ContinuousOn (iteratedDeriv (r + 2) f) (Ioo a b) :=
        (hf_iter_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).congr hderiv_eq
      have hF : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.iteratedGradient r u) D := by
        refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
        have hloc1 : LocallyIntegrableOn
            (fun x ↦ singletonSMulL (r + 1) (iteratedDeriv (r + 2) f x) v) (Ioo a b) volume := by
          have hc : ContinuousOn (fun x ↦ v • singletonSMulL r (iteratedDeriv (r + 2) f x))
              (Ioo a b) :=
            continuousOn_const.smul ((singletonSMulL r).continuous.comp_continuousOn hcont1)
          exact (hc.congr fun x _ ↦ singletonSMulL_succ_apply r _ v).locallyIntegrableOn
            measurableSet_Ioo
        have hline := hasWeakLineDerivOn_of_hasLineDerivAt (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := v)
          hcont0 hloc1 fun x hx ↦ ?_
        · refine (hline.congr_ae hu_grad.symm).congr_ae_deriv ?_
          filter_upwards [hDae] with x hx
          rw [hx]
        · have hdiff : DifferentiableAt ℝ (iteratedDeriv (r + 1) f) x :=
            (contDiffAt_of_contDiffOn_Ioo hf_iter_cd hx).differentiableAt one_ne_zero
          have hd : HasDerivAt (fun t ↦ singletonSMulL r (iteratedDeriv (r + 1) f t))
              (singletonSMulL r (iteratedDeriv (r + 2) f x)) x := by
            rw [show iteratedDeriv (r + 2) f x = deriv (iteratedDeriv (r + 1) f) x from
              congrFun iteratedDeriv_succ x]
            exact (singletonSMulL r).hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt
          have hld := hd.hasFDerivAt.hasLineDerivAt v
          simp only [ContinuousLinearMap.toSpanSingleton_apply] at hld
          rw [← singletonSMulL_succ_apply] at hld
          exact hld
      let w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (r + 2) := Wkp.mk r u D hF
      refine ⟨w, fun j hj ↦ ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · rw [weakDerivLpL_lowerOrder a b p (by omega : j ≤ r + 1) w, Wkp.lowerOrder_mk]
          exact hu_weak j (by omega)
        · rw [weakDerivLpL, dite_eq_left rfl, ContinuousLinearMap.comp_apply,
            Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_mk]
          change ((evalIteratedGradient (r + 1)).compLp D : ℝ → ℝ) =ᵐ[
              volume.restrict (Ioo a b)] iteratedDeriv (r + 2) f
          filter_upwards [(evalIteratedGradient (r + 1)).coeFn_compLp D, hDae] with x hx1 hx2
          rw [hx1, hx2, evalIteratedGradient_singletonSMulL]
      · rw [Wkp.iteratedGradient_mk]
        exact hDae

/-- **Classical `C^k(a, b)` constructor for `W^{k, p}(a, b)`.**
If `f ∈ C^k(a, b)` and `iteratedDeriv j f ∈ L^p(a, b)` for every `0 ≤ j ≤ k`, then there exists
`u ∈ W^{k, p}(a, b)` whose scalar weak derivatives `weakDerivLpL a b p k j u` agree almost
everywhere on `(a, b)` with `iteratedDeriv j f` for all `0 ≤ j ≤ k`. -/
theorem exists_wkp_of_contDiffOn {k : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Ioo a b))
    (hmem : ∀ j ≤ k, MemLp (iteratedDeriv j f) p (volume.restrict (Ioo a b))) :
    ∃ u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k,
      ∀ (j : ℕ), j ≤ k →
        (weakDerivLpL a b p k j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv j f := by
  cases k with
  | zero =>
      have h0 := hmem 0 le_rfl
      refine ⟨h0.toLp f, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      rw [weakDerivLpL_zero, Wkp.valueL_apply, Wkp.value_zero, iteratedDeriv_zero]
      exact h0.coeFn_toLp
  | succ r =>
      obtain ⟨u, hu, -⟩ := exists_wkp_succ_aux r hf hmem
      exact ⟨u, hu⟩

/-- If `f` is continuous on `[a, b]` and agrees almost everywhere on `(a, b)` with `Wkp.value`, then
`intervalRepr hab k u` agrees pointwise with `f` on `[a, b]`. -/
theorem intervalRepr_eq_on_Icc_of_ae_eq (hab : a < b) (k : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hae : (Wkp.value (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f) :
    EqOn (intervalRepr hab k u) f (Icc a b) := by
  have hae' : intervalRepr hab k u =ᵐ[volume.restrict (Icc a b)] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (value_ae_eq_intervalRepr hab k u).symm.trans hae
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne hae'
    (continuous_intervalRepr hab k u).continuousOn hf

private theorem iteratedDeriv_polynomial_eval (n : ℕ) (P : ℝ[X]) :
    iteratedDeriv n (fun x ↦ P.eval x) = fun x ↦ (Polynomial.derivative^[n] P).eval x := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ',
        show deriv (fun x ↦ P.eval x) = fun x ↦ P.derivative.eval x from funext fun x ↦ P.deriv,
        ih, Function.iterate_succ_apply]

/-- **Polynomial exactness of Taylor approximation in `W^{k+1, p}(a, b)`.**
If `P : ℝ[X]` has degree at most `k` and `u ∈ W^{k+1, p}(a, b)` represents `P.eval` on `(a, b)`,
then `intervalRepr hab k u` equals `(taylorPoly hab k u x₀).eval` everywhere on `[a, b]`. -/
theorem intervalRepr_sub_taylorPoly_poly (hab : a < b) (k : ℕ) {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ k) (x₀ : Icc a b) :
    ∃ u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1),
      (Wkp.value (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ P.eval x) ∧
      ∀ x ∈ Icc a b, intervalRepr hab k u x - (taylorPoly hab k u x₀).eval x = 0 := by
  have hPcd : ContDiff ℝ (k + 1 : ℕ) (fun x ↦ P.eval x) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have hmem : ∀ j ≤ k + 1, MemLp (iteratedDeriv j (fun x ↦ P.eval x)) p
      (volume.restrict (Ioo a b)) := fun j hj ↦ by
    have hc : Continuous (iteratedDeriv j fun x ↦ P.eval x) :=
      hPcd.continuous_iteratedDeriv j (by exact_mod_cast hj)
    exact hc.continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p
  obtain ⟨u, hu⟩ := exists_wkp_of_contDiffOn hPcd.contDiffOn hmem
  have h0 : (Wkp.value (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ P.eval x := by
    have h0' := hu 0 (Nat.zero_le _)
    rw [weakDerivLpL_zero, Wkp.valueL_apply, iteratedDeriv_zero] at h0'
    exact h0'
  have hdeg : P.natDegree < k + 1 := by
    rw [Polynomial.mem_degreeLE] at hP
    exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hP)
  have htop : ∀ x, iteratedDeriv (k + 1) (fun t ↦ P.eval t) x = 0 := fun x ↦ by
    rw [iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_eq_zero hdeg]
    simp
  have hu_top : (weakDerivLpL a b p (k + 1) (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun _ ↦ 0 := by
    filter_upwards [hu (k + 1) le_rfl] with x hx
    rw [hx, htop x]
  refine ⟨u, h0, fun x hx ↦ ?_⟩
  have hle := abs_intervalRepr_sub_taylorPoly_le_integral_abs hab k u (left_mem_Icc.2 hab.le)
    (right_mem_Icc.2 hab.le) hab x₀.property hx
  have hint0 : ∫ t in Ioo a b, |weakDerivLpL a b p (k + 1) (k + 1) u t| = 0 := by
    have h0' : (fun t ↦ |weakDerivLpL a b p (k + 1) (k + 1) u t|) =ᵐ[volume.restrict (Ioo a b)]
        fun _ ↦ (0 : ℝ) := hu_top.mono fun t ht ↦ by simp [ht]
    rw [MeasureTheory.integral_congr_ae h0', MeasureTheory.integral_zero]
  rw [hint0, mul_zero] at hle
  exact abs_nonpos_iff.mp hle

private theorem iteratedDeriv_pow_self (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ n) x = (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      have hd : deriv (fun t : ℝ ↦ t ^ (n + 1)) = fun t ↦ (n + 1 : ℝ) * t ^ n := by
        ext t
        simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
          (hasDerivAt_pow (n + 1) t).deriv
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, ih]
      push_cast [Nat.factorial_succ]
      ring

/-- **Nontrivial higher-order witness on `(0, 1)`:** for every `k : ℕ`, `x ↦ x ^ (k + 1)` defines
a nonzero element `u ∈ W^{k+1, p}(0, 1)` whose top weak derivative agrees almost everywhere on
`(0, 1)` with the nonzero constant `(k + 1)!`. -/
theorem exists_wkp_monomial_Ioo (k : ℕ) :
    ∃ u : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ p (k + 1),
      u ≠ 0 ∧
      (Wkp.value (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun x ↦ x ^ (k + 1)) ∧
      (weakDerivLpL 0 1 p (k + 1) (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun _ ↦ ((k + 1).factorial : ℝ)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (k + 1)
  have hf : ContDiff ℝ (k + 1 : ℕ) f := contDiff_id.pow (k + 1)
  have hmem : ∀ j ≤ k + 1, MemLp (iteratedDeriv j f) p (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun j hj ↦ by
      have hc : Continuous (iteratedDeriv j f) :=
        hf.continuous_iteratedDeriv j (by exact_mod_cast hj)
      exact hc.continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p
  obtain ⟨u, hu⟩ := exists_wkp_of_contDiffOn hf.contDiffOn hmem
  have hv : (Wkp.value (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
    have hv' := hu 0 (Nat.zero_le _)
    rw [weakDerivLpL_zero, Wkp.valueL_apply, iteratedDeriv_zero] at hv'
    exact hv'
  have htop : (weakDerivLpL 0 1 p (k + 1) (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun _ ↦ ((k + 1).factorial : ℝ) := by
    filter_upwards [hu (k + 1) le_rfl] with x hx
    rw [hx]
    exact iteratedDeriv_pow_self (k + 1) x
  refine ⟨u, ?_, hv, htop⟩
  intro hzero
  have h0ae : (Wkp.value (k + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ) := by
    rw [hzero, ← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ p _
  have hpow0 : (fun x : ℝ ↦ x ^ (k + 1)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ) :=
    hv.symm.trans h0ae
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_restrict_neBot.2 (by simp)
  obtain ⟨x, hx0, hxI⟩ := (hpow0.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hx0' : x ^ (k + 1) = 0 := hx0
  have hpos : (0 : ℝ) < x ^ (k + 1) := pow_pos hxI.1 (k + 1)
  linarith

end ConstructorsAndWitnesses

end Sobolev
