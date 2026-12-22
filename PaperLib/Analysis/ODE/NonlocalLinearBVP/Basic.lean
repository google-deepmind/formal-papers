module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-!
# Linear Operators, Solution Spaces, and Green's Function Predicates for Nonlocal BVPs

This module defines the basic functional-analytic and differential infrastructure for `n`-th order
monic linear ordinary differential equations on `[a, b]` with two-point linear boundary conditions
and rank-one nonlocal continuous linear functional perturbations:
```
  T_n[M] u(t) := u^(n)(t) + ∑_{k=0}^{n-1} c_k(t) u^(k)(t) + M u(t) = σ(t),   t ∈ [a, b],
  B_i(u)      := ∑_{j=0}^{n-1} (α_{i,j} u^(j)(a) + β_{i,j} u^(j)(b)) = δ_i C(u),  i ∈ Fin n.
```

## Main declarations

* Continuous restriction and integral functional:
  `ODE.restrictIccContinuous`, `ODE.restrictIccContinuous_def`, `ODE.restrictIccContinuous_apply`,
  `ODE.integralFunctional`, `ODE.integralFunctional_def`, `ODE.integralFunctional_apply`.
* Operators and linearity:
  `ODE.monicNthOrderOpOn`, `ODE.monicNthOrderOpOn_def`, `ODE.monicNthOrderOpOn_apply`,
  `ODE.monicNthOrderOpOn_{zero,add,smul,sub,sum,congr}`, `ODE.twoPointBoundaryFunctional`,
  `ODE.twoPointBoundaryFunctional_def`, `ODE.twoPointBoundaryFunctional_apply`,
  `ODE.twoPointBoundaryFunctional_{zero,add,smul,sub,sum,congr}`.
* Solution predicates and superposition:
  `ODE.IsHomTwoPointBVPSol`, `ODE.IsInhomTwoPointBVPSol`, `ODE.IsNonlocalTwoPointBVPSol`,
  with `_def`, `_iff`, and superposition lemmas.
* Homogeneous Green's function predicate:
  `ODE.IsHomGreenFunctionOn`, `ODE.isHomGreenFunctionOn_def`, `ODE.isHomGreenFunctionOn_iff`.

## References

* Alberto Cabada, Lucía López-Somoza, Mouhcine Yousfi, *Constant sign Green's function of a
  second order perturbed periodic problem*, arXiv:2201.09843 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

namespace ODE

/-! ### 1. Continuous Restriction on `[a, b]` and the Integral Functional -/

section ContinuousRestriction

/-- Restrict a function `u : ℝ → ℝ` that is continuous on `Set.Icc a b` to an element of
`C(Set.Icc a b, ℝ)`. -/
def restrictIccContinuous {a b : ℝ} (u : ℝ → ℝ) (hu : ContinuousOn u (Icc a b)) :
    C(Icc a b, ℝ) :=
  ⟨fun x ↦ u x, hu.domRestrict⟩

/-- Unfolded definition of `ODE.restrictIccContinuous`. -/
theorem restrictIccContinuous_def {a b : ℝ} (u : ℝ → ℝ) (hu : ContinuousOn u (Icc a b)) :
    restrictIccContinuous u hu = ⟨fun x ↦ u x, hu.domRestrict⟩ := rfl

/-- Pointwise evaluation of `ODE.restrictIccContinuous`. -/
@[simp, grind =]
theorem restrictIccContinuous_apply {a b : ℝ} (u : ℝ → ℝ) (hu : ContinuousOn u (Icc a b))
    (x : Icc a b) : restrictIccContinuous u hu x = u x := rfl

/-- The continuous linear functional `f ↦ ∫ t in a..b, f (Set.projIcc a b hab t)` on
`C(Set.Icc a b, ℝ)` for `a ≤ b`. -/
noncomputable def integralFunctional (a b : ℝ) (hab : a ≤ b) : C(Icc a b, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t in a..b, f (Set.projIcc a b hab t)
      map_add' := fun f g ↦ by
        have hf : IntervalIntegrable (fun t ↦ f (Set.projIcc a b hab t)) volume a b :=
          (f.continuous.comp continuous_projIcc).intervalIntegrable a b
        have hg : IntervalIntegrable (fun t ↦ g (Set.projIcc a b hab t)) volume a b :=
          (g.continuous.comp continuous_projIcc).intervalIntegrable a b
        simpa [add_apply] using intervalIntegral.integral_add hf hg
      map_smul' := fun c f ↦ by
        simp [intervalIntegral.integral_const_mul] }
    (b - a)
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun t ↦ f (Set.projIcc a b hab t)) (C := ‖f‖) (fun t _ ↦ by
          simpa using ContinuousMap.norm_coe_le_norm f (Set.projIcc a b hab t))
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using hbound)

/-- Unfolded formula for `ODE.integralFunctional`. -/
theorem integralFunctional_def (a b : ℝ) (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    integralFunctional a b hab f = ∫ t in a..b, f (Set.projIcc a b hab t) := rfl

/-- Evaluating `ODE.integralFunctional` on `ODE.restrictIccContinuous u hu` recovers the interval
integral `∫ t in a..b, u t`. -/
@[simp, grind =]
theorem integralFunctional_apply {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ)
    (hu : ContinuousOn u (Icc a b)) :
    integralFunctional a b hab (restrictIccContinuous u hu) = ∫ t in a..b, u t := by
  rw [integralFunctional_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  simp [Set.projIcc_of_mem hab ht]

end ContinuousRestriction

/-! ### 2. `n`-th Order Monic Differential Operator and Two-Point Boundary Functionals -/

section Operators

/-- The **`n`-th order monic linear differential operator on `[a, b]`** with shift parameter `M`:
`T_n[M] u(t) = u^(n)(t) + ∑ k : Fin n, coeff k t * u^(k)(t) + M * u t`, using derivatives within
`Set.Icc a b`. -/
noncomputable def monicNthOrderOpOn (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDerivWithin n u (Icc a b) t +
    (∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) u (Icc a b) t) + M * u t

/-- Function-level unfolding of `ODE.monicNthOrderOpOn`. -/
theorem monicNthOrderOpOn_def (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ) (u : ℝ → ℝ) :
    monicNthOrderOpOn a b n coeff M u = fun t ↦
      iteratedDerivWithin n u (Icc a b) t +
        (∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) u (Icc a b) t) + M * u t := rfl

/-- Pointwise evaluation of `ODE.monicNthOrderOpOn`. -/
@[simp, grind =]
theorem monicNthOrderOpOn_apply (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (u : ℝ → ℝ) (t : ℝ) :
    monicNthOrderOpOn a b n coeff M u t =
      iteratedDerivWithin n u (Icc a b) t +
        (∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) u (Icc a b) t) + M * u t := rfl

/-- Two-point linear boundary functional on `[a, b]` of order `< n`:
`B(u) = ∑ j : Fin n, (α j * u^(j)(a) + β j * u^(j)(b))`, using derivatives within `Set.Icc a b`. -/
noncomputable def twoPointBoundaryFunctional (a b : ℝ) (n : ℕ) (α β : Fin n → ℝ)
    (u : ℝ → ℝ) : ℝ :=
  ∑ j : Fin n,
    (α j * iteratedDerivWithin (j : ℕ) u (Icc a b) a +
      β j * iteratedDerivWithin (j : ℕ) u (Icc a b) b)

/-- Unfolded definition of `ODE.twoPointBoundaryFunctional`. -/
theorem twoPointBoundaryFunctional_def (a b : ℝ) (n : ℕ) (α β : Fin n → ℝ) (u : ℝ → ℝ) :
    twoPointBoundaryFunctional a b n α β u =
      ∑ j : Fin n,
        (α j * iteratedDerivWithin (j : ℕ) u (Icc a b) a +
          β j * iteratedDerivWithin (j : ℕ) u (Icc a b) b) := rfl

/-- Pointwise evaluation of `ODE.twoPointBoundaryFunctional`. -/
@[simp, grind =]
theorem twoPointBoundaryFunctional_apply (a b : ℝ) (n : ℕ) (α β : Fin n → ℝ) (u : ℝ → ℝ) :
    twoPointBoundaryFunctional a b n α β u =
      ∑ j : Fin n,
        (α j * iteratedDerivWithin (j : ℕ) u (Icc a b) a +
          β j * iteratedDerivWithin (j : ℕ) u (Icc a b) b) := rfl

private lemma iteratedDerivWithin_Icc_add {a b t : ℝ} (hab : a < b) {m n : ℕ} (hmn : m ≤ n)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ n u (Icc a b)) (hv : ContDiffOn ℝ n v (Icc a b))
    (ht : t ∈ Icc a b) :
    iteratedDerivWithin m (u + v) (Icc a b) t =
      iteratedDerivWithin m u (Icc a b) t + iteratedDerivWithin m v (Icc a b) t :=
  iteratedDerivWithin_add ht (uniqueDiffOn_Icc hab)
    ((hu.of_le (Nat.cast_le.mpr hmn)) t ht) ((hv.of_le (Nat.cast_le.mpr hmn)) t ht)

private lemma iteratedDerivWithin_Icc_sub {a b t : ℝ} (hab : a < b) {m n : ℕ} (hmn : m ≤ n)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ n u (Icc a b)) (hv : ContDiffOn ℝ n v (Icc a b))
    (ht : t ∈ Icc a b) :
    iteratedDerivWithin m (u - v) (Icc a b) t =
      iteratedDerivWithin m u (Icc a b) t - iteratedDerivWithin m v (Icc a b) t :=
  iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hab)
    ((hu.of_le (Nat.cast_le.mpr hmn)) t ht) ((hv.of_le (Nat.cast_le.mpr hmn)) t ht)

/-- `ODE.monicNthOrderOpOn` vanishes on the zero function. -/
theorem monicNthOrderOpOn_zero (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ) (t : ℝ) :
    monicNthOrderOpOn a b n coeff M 0 t = 0 := by
  simp [monicNthOrderOpOn_apply]

/-- Additivity of `ODE.monicNthOrderOpOn` on `Cⁿ([a, b])` functions when `a < b`. -/
theorem monicNthOrderOpOn_add {a b t : ℝ} (hab : a < b) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ n u (Icc a b)) (hv : ContDiffOn ℝ n v (Icc a b))
    (ht : t ∈ Icc a b) :
    monicNthOrderOpOn a b n coeff M (u + v) t =
      monicNthOrderOpOn a b n coeff M u t + monicNthOrderOpOn a b n coeff M v t := by
  simp only [monicNthOrderOpOn_apply, Pi.add_apply]
  rw [iteratedDerivWithin_Icc_add hab le_rfl hu hv ht]
  have hsum :
      (∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) (u + v) (Icc a b) t) =
        (∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) u (Icc a b) t) +
          ∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) v (Icc a b) t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_Icc_add hab (le_of_lt k.isLt) hu hv ht, mul_add]
  rw [hsum]
  ring

/-- Scalar homogeneity of `ODE.monicNthOrderOpOn`. -/
theorem monicNthOrderOpOn_smul (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M c : ℝ)
    (u : ℝ → ℝ) (t : ℝ) :
    monicNthOrderOpOn a b n coeff M (c • u) t = c * monicNthOrderOpOn a b n coeff M u t := by
  simp only [monicNthOrderOpOn_apply, Pi.smul_apply, smul_eq_mul,
    iteratedDerivWithin_const_smul_field]
  have hsum :
      (∑ k : Fin n, coeff k t * (c * iteratedDerivWithin (k : ℕ) u (Icc a b) t)) =
        c * ∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) u (Icc a b) t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- Subtractivity of `ODE.monicNthOrderOpOn` on `Cⁿ([a, b])` functions when `a < b`. -/
theorem monicNthOrderOpOn_sub {a b t : ℝ} (hab : a < b) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ n u (Icc a b)) (hv : ContDiffOn ℝ n v (Icc a b))
    (ht : t ∈ Icc a b) :
    monicNthOrderOpOn a b n coeff M (u - v) t =
      monicNthOrderOpOn a b n coeff M u t - monicNthOrderOpOn a b n coeff M v t := by
  simp only [monicNthOrderOpOn_apply, Pi.sub_apply]
  rw [iteratedDerivWithin_Icc_sub hab le_rfl hu hv ht]
  have hsum :
      (∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) (u - v) (Icc a b) t) =
        (∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) u (Icc a b) t) -
          ∑ k : Fin n, coeff k t * iteratedDerivWithin (k : ℕ) v (Icc a b) t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_Icc_sub hab (le_of_lt k.isLt) hu hv ht, mul_sub]
  rw [hsum]
  ring

/-- Finite-sum additivity of `ODE.monicNthOrderOpOn` on `Cⁿ([a, b])` functions when `a < b`. -/
theorem monicNthOrderOpOn_sum {ι : Type*} (s : Finset ι) {a b t : ℝ} (hab : a < b) (n : ℕ)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) {u : ι → ℝ → ℝ}
    (hu : ∀ i ∈ s, ContDiffOn ℝ n (u i) (Icc a b)) (ht : t ∈ Icc a b) :
    monicNthOrderOpOn a b n coeff M (∑ i ∈ s, u i) t =
      ∑ i ∈ s, monicNthOrderOpOn a b n coeff M (u i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hui : ContDiffOn ℝ n (u i) (Icc a b) := hu i (Finset.mem_insert_self i s)
    have hus : ∀ j ∈ s, ContDiffOn ℝ n (u j) (Icc a b) :=
      fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    have hsum_cd : ContDiffOn ℝ n (∑ j ∈ s, u j) (Icc a b) := by
      have : (∑ j ∈ s, u j) = fun x ↦ ∑ j ∈ s, u j x := by ext x; simp
      rw [this]
      exact ContDiffOn.sum hus
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      monicNthOrderOpOn_add hab n coeff M hui hsum_cd ht, ih hus]

/-- `ODE.monicNthOrderOpOn` depends only on the values of `u` on `Set.Icc a b`. -/
theorem monicNthOrderOpOn_congr {a b t : ℝ} (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    {u v : ℝ → ℝ} (huv : EqOn u v (Icc a b)) (ht : t ∈ Icc a b) :
    monicNthOrderOpOn a b n coeff M u t = monicNthOrderOpOn a b n coeff M v t := by
  simp only [monicNthOrderOpOn_apply, huv ht]
  rw [iteratedDerivWithin_congr huv ht]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_congr huv ht]

/-- `ODE.twoPointBoundaryFunctional` vanishes on the zero function. -/
theorem twoPointBoundaryFunctional_zero (a b : ℝ) (n : ℕ) (α β : Fin n → ℝ) :
    twoPointBoundaryFunctional a b n α β 0 = 0 := by
  simp [twoPointBoundaryFunctional_apply]

/-- Additivity of `ODE.twoPointBoundaryFunctional` on `Cⁿ([a, b])` functions when `a < b`. -/
theorem twoPointBoundaryFunctional_add {a b : ℝ} (hab : a < b) (n : ℕ) (α β : Fin n → ℝ)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ n u (Icc a b)) (hv : ContDiffOn ℝ n v (Icc a b)) :
    twoPointBoundaryFunctional a b n α β (u + v) =
      twoPointBoundaryFunctional a b n α β u + twoPointBoundaryFunctional a b n α β v := by
  simp only [twoPointBoundaryFunctional_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_Icc_add hab (le_of_lt j.isLt) hu hv (left_mem_Icc.mpr hab.le),
    iteratedDerivWithin_Icc_add hab (le_of_lt j.isLt) hu hv (right_mem_Icc.mpr hab.le)]
  ring

/-- Scalar homogeneity of `ODE.twoPointBoundaryFunctional`. -/
theorem twoPointBoundaryFunctional_smul (a b : ℝ) (n : ℕ) (α β : Fin n → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    twoPointBoundaryFunctional a b n α β (c • u) =
      c * twoPointBoundaryFunctional a b n α β u := by
  simp only [twoPointBoundaryFunctional_apply, iteratedDerivWithin_const_smul_field,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Subtractivity of `ODE.twoPointBoundaryFunctional` on `Cⁿ([a, b])` functions when `a < b`. -/
theorem twoPointBoundaryFunctional_sub {a b : ℝ} (hab : a < b) (n : ℕ) (α β : Fin n → ℝ)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ n u (Icc a b)) (hv : ContDiffOn ℝ n v (Icc a b)) :
    twoPointBoundaryFunctional a b n α β (u - v) =
      twoPointBoundaryFunctional a b n α β u - twoPointBoundaryFunctional a b n α β v := by
  simp only [twoPointBoundaryFunctional_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_Icc_sub hab (le_of_lt j.isLt) hu hv (left_mem_Icc.mpr hab.le),
    iteratedDerivWithin_Icc_sub hab (le_of_lt j.isLt) hu hv (right_mem_Icc.mpr hab.le)]
  ring

/-- Finite-sum additivity of `ODE.twoPointBoundaryFunctional` on `Cⁿ([a, b])` when `a < b`. -/
theorem twoPointBoundaryFunctional_sum {ι : Type*} (s : Finset ι) {a b : ℝ} (hab : a < b) (n : ℕ)
    (α β : Fin n → ℝ) {u : ι → ℝ → ℝ} (hu : ∀ i ∈ s, ContDiffOn ℝ n (u i) (Icc a b)) :
    twoPointBoundaryFunctional a b n α β (∑ i ∈ s, u i) =
      ∑ i ∈ s, twoPointBoundaryFunctional a b n α β (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hui : ContDiffOn ℝ n (u i) (Icc a b) := hu i (Finset.mem_insert_self i s)
    have hus : ∀ j ∈ s, ContDiffOn ℝ n (u j) (Icc a b) :=
      fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    have hsum_cd : ContDiffOn ℝ n (∑ j ∈ s, u j) (Icc a b) := by
      have : (∑ j ∈ s, u j) = fun x ↦ ∑ j ∈ s, u j x := by ext x; simp
      rw [this]
      exact ContDiffOn.sum hus
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      twoPointBoundaryFunctional_add hab n α β hui hsum_cd, ih hus]

/-- `ODE.twoPointBoundaryFunctional` depends only on the values of `u` on `Set.Icc a b` when
`a ≤ b`. -/
theorem twoPointBoundaryFunctional_congr {a b : ℝ} (hab : a ≤ b) (n : ℕ) (α β : Fin n → ℝ)
    {u v : ℝ → ℝ} (huv : EqOn u v (Icc a b)) :
    twoPointBoundaryFunctional a b n α β u = twoPointBoundaryFunctional a b n α β v := by
  simp only [twoPointBoundaryFunctional_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_congr huv (left_mem_Icc.mpr hab),
    iteratedDerivWithin_congr huv (right_mem_Icc.mpr hab)]

end Operators

/-! ### 3. Solution Predicates and Superposition -/

section SolutionPredicates

/-- `u` is a **`Cⁿ` solution of the homogeneous two-point BVP** `T_n[M] u = 0` on `[a, b]` with
`B_i(u) = 0` for all `i : Fin n`. -/
def IsHomTwoPointBVPSol (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n u (Icc a b) ∧
    (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = 0) ∧
    (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u = 0)

/-- Unfolded definition of `ODE.IsHomTwoPointBVPSol`. -/
theorem isHomTwoPointBVPSol_def (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (u : ℝ → ℝ) :
    IsHomTwoPointBVPSol a b n coeff M α β u =
      (ContDiffOn ℝ n u (Icc a b) ∧
        (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = 0) ∧
        (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u = 0)) := rfl

/-- Equivalence characterization of `ODE.IsHomTwoPointBVPSol`. -/
@[simp, grind =]
theorem isHomTwoPointBVPSol_iff (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (u : ℝ → ℝ) :
    IsHomTwoPointBVPSol a b n coeff M α β u ↔
      ContDiffOn ℝ n u (Icc a b) ∧
        (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = 0) ∧
        (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u = 0) := Iff.rfl

/-- `u` is a **`Cⁿ` solution of the inhomogeneous two-point BVP** `T_n[M] u = σ` on `[a, b]` with
`B_i(u) = r i` for all `i : Fin n`. -/
def IsInhomTwoPointBVPSol (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (σ : ℝ → ℝ) (r : Fin n → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n u (Icc a b) ∧
    (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = σ t) ∧
    (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u = r i)

/-- Unfolded definition of `ODE.IsInhomTwoPointBVPSol`. -/
theorem isInhomTwoPointBVPSol_def (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (σ : ℝ → ℝ) (r : Fin n → ℝ) (u : ℝ → ℝ) :
    IsInhomTwoPointBVPSol a b n coeff M α β σ r u =
      (ContDiffOn ℝ n u (Icc a b) ∧
        (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = σ t) ∧
        (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u = r i)) := rfl

/-- Equivalence characterization of `ODE.IsInhomTwoPointBVPSol`. -/
@[simp, grind =]
theorem isInhomTwoPointBVPSol_iff (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (σ : ℝ → ℝ) (r : Fin n → ℝ) (u : ℝ → ℝ) :
    IsInhomTwoPointBVPSol a b n coeff M α β σ r u ↔
      ContDiffOn ℝ n u (Icc a b) ∧
        (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = σ t) ∧
        (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u = r i) := Iff.rfl

/-- `u` is a **`Cⁿ` solution of the nonlocal two-point BVP** `T_n[M] u = σ` on `[a, b]` with
rank-one functional boundary conditions `B_i(u) = δ i * C(u)` for all `i : Fin n`. -/
def IsNonlocalTwoPointBVPSol (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (C : C(Icc a b, ℝ) →L[ℝ] ℝ) (δ : Fin n → ℝ)
    (σ : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ hu : ContDiffOn ℝ n u (Icc a b),
    (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = σ t) ∧
    (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u =
      δ i * C (restrictIccContinuous u hu.continuousOn))

/-- Unfolded definition of `ODE.IsNonlocalTwoPointBVPSol`. -/
theorem isNonlocalTwoPointBVPSol_def (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (C : C(Icc a b, ℝ) →L[ℝ] ℝ) (δ : Fin n → ℝ)
    (σ : ℝ → ℝ) (u : ℝ → ℝ) :
    IsNonlocalTwoPointBVPSol a b n coeff M α β C δ σ u =
      (∃ hu : ContDiffOn ℝ n u (Icc a b),
        (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = σ t) ∧
        (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u =
          δ i * C (restrictIccContinuous u hu.continuousOn))) := rfl

/-- Equivalence characterization of `ODE.IsNonlocalTwoPointBVPSol`. -/
@[simp, grind =]
theorem isNonlocalTwoPointBVPSol_iff (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (C : C(Icc a b, ℝ) →L[ℝ] ℝ) (δ : Fin n → ℝ)
    (σ : ℝ → ℝ) (u : ℝ → ℝ) :
    IsNonlocalTwoPointBVPSol a b n coeff M α β C δ σ u ↔
      ∃ hu : ContDiffOn ℝ n u (Icc a b),
        (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = σ t) ∧
        (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u =
          δ i * C (restrictIccContinuous u hu.continuousOn)) := Iff.rfl

/-- Homogeneous solutions coincide with inhomogeneous solutions for zero forcing and zero boundary
data. -/
theorem isHomTwoPointBVPSol_iff_inhom_zero (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (u : ℝ → ℝ) :
    IsHomTwoPointBVPSol a b n coeff M α β u ↔
      IsInhomTwoPointBVPSol a b n coeff M α β 0 0 u := by
  simp

/-- The difference of two inhomogeneous solutions with the same forcing and boundary data solves the
homogeneous two-point BVP. -/
theorem isHomTwoPointBVPSol_sub {a b : ℝ} (hab : a < b) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) {σ : ℝ → ℝ} {r : Fin n → ℝ} {u v : ℝ → ℝ}
    (hu : IsInhomTwoPointBVPSol a b n coeff M α β σ r u)
    (hv : IsInhomTwoPointBVPSol a b n coeff M α β σ r v) :
    IsHomTwoPointBVPSol a b n coeff M α β (u - v) := by
  refine ⟨hu.1.sub hv.1, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · rw [monicNthOrderOpOn_sub hab n coeff M hu.1 hv.1 ht, hu.2.1 t ht, hv.2.1 t ht, sub_self]
  · rw [twoPointBoundaryFunctional_sub hab n (α i) (β i) hu.1 hv.1, hu.2.2 i, hv.2.2 i, sub_self]

/-- Superposition of two inhomogeneous two-point BVP solutions. -/
theorem isInhomTwoPointBVPSol_add {a b : ℝ} (hab : a < b) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) {σ₁ σ₂ : ℝ → ℝ} {r₁ r₂ : Fin n → ℝ} {u v : ℝ → ℝ}
    (hu : IsInhomTwoPointBVPSol a b n coeff M α β σ₁ r₁ u)
    (hv : IsInhomTwoPointBVPSol a b n coeff M α β σ₂ r₂ v) :
    IsInhomTwoPointBVPSol a b n coeff M α β (σ₁ + σ₂) (r₁ + r₂) (u + v) := by
  refine ⟨hu.1.add hv.1, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · rw [monicNthOrderOpOn_add hab n coeff M hu.1 hv.1 ht, hu.2.1 t ht, hv.2.1 t ht]; rfl
  · rw [twoPointBoundaryFunctional_add hab n (α i) (β i) hu.1 hv.1, hu.2.2 i, hv.2.2 i]; rfl

/-- Scalar scaling of an inhomogeneous two-point BVP solution. -/
theorem isInhomTwoPointBVPSol_smul (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M c : ℝ)
    (α β : Fin n → Fin n → ℝ) {σ : ℝ → ℝ} {r : Fin n → ℝ} {u : ℝ → ℝ}
    (hu : IsInhomTwoPointBVPSol a b n coeff M α β σ r u) :
    IsInhomTwoPointBVPSol a b n coeff M α β (c • σ) (c • r) (c • u) := by
  refine ⟨hu.1.const_smul c, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · rw [monicNthOrderOpOn_smul, hu.2.1 t ht]; rfl
  · rw [twoPointBoundaryFunctional_smul, hu.2.2 i]; rfl

end SolutionPredicates

/-! ### 4. Homogeneous Green's Function Predicate -/

section GreenPredicate

/-- `G` is a **homogeneous Green's function** for `(T_n[M], B)` on `[a, b]` if it is continuous on
the closed lower triangle `{(t, s) ∈ [a, b]² | s ≤ t}`, agrees on `{(t, s) ∈ [a, b]² | t < s}`
with a function `G_upper` continuous on the closed upper triangle `{(t, s) ∈ [a, b]² | t ≤ s}`,
and for every `σ` continuous on `[a, b]`, the integral operator `u(t) = ∫ s in a..b, G t s * σ s`
produces the unique solution of `T_n[M] u = σ`, `B_i(u) = 0` on `[a, b]`. -/
def IsHomGreenFunctionOn (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry G) {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.2 ≤ p.1} ∧
  (∃ G_upper : ℝ → ℝ → ℝ,
    ContinuousOn (Function.uncurry G_upper) {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} ∧
    ∀ p ∈ Icc a b ×ˢ Icc a b, p.1 < p.2 → G p.1 p.2 = G_upper p.1 p.2) ∧
  ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc a b) →
    IsInhomTwoPointBVPSol a b n coeff M α β σ 0 (fun t ↦ ∫ s in a..b, G t s * σ s) ∧
    ∀ v : ℝ → ℝ, IsInhomTwoPointBVPSol a b n coeff M α β σ 0 v →
      EqOn v (fun t ↦ ∫ s in a..b, G t s * σ s) (Icc a b)

/-- Unfolded definition of `ODE.IsHomGreenFunctionOn`. -/
theorem isHomGreenFunctionOn_def (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (G : ℝ → ℝ → ℝ) :
    IsHomGreenFunctionOn a b n coeff M α β G =
      (ContinuousOn (Function.uncurry G) {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.2 ≤ p.1} ∧
      (∃ G_upper : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry G_upper) {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} ∧
        ∀ p ∈ Icc a b ×ˢ Icc a b, p.1 < p.2 → G p.1 p.2 = G_upper p.1 p.2) ∧
      ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc a b) →
        IsInhomTwoPointBVPSol a b n coeff M α β σ 0 (fun t ↦ ∫ s in a..b, G t s * σ s) ∧
        ∀ v : ℝ → ℝ, IsInhomTwoPointBVPSol a b n coeff M α β σ 0 v →
          EqOn v (fun t ↦ ∫ s in a..b, G t s * σ s) (Icc a b)) := rfl

/-- Equivalence characterization of `ODE.IsHomGreenFunctionOn`. -/
@[simp, grind =]
theorem isHomGreenFunctionOn_iff (a b : ℝ) (n : ℕ) (coeff : Fin n → ℝ → ℝ) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (G : ℝ → ℝ → ℝ) :
    IsHomGreenFunctionOn a b n coeff M α β G ↔
      ContinuousOn (Function.uncurry G) {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.2 ≤ p.1} ∧
      (∃ G_upper : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry G_upper) {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} ∧
        ∀ p ∈ Icc a b ×ˢ Icc a b, p.1 < p.2 → G p.1 p.2 = G_upper p.1 p.2) ∧
      ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc a b) →
        IsInhomTwoPointBVPSol a b n coeff M α β σ 0 (fun t ↦ ∫ s in a..b, G t s * σ s) ∧
        ∀ v : ℝ → ℝ, IsInhomTwoPointBVPSol a b n coeff M α β σ 0 v →
          EqOn v (fun t ↦ ∫ s in a..b, G t s * σ s) (Icc a b) := Iff.rfl

end GreenPredicate

end ODE
