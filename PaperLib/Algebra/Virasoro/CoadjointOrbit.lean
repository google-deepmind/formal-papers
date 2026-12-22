/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Virasoro.Basic
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Monotone

/-!
# Smooth Virasoro Coadjoint Orbits, Gelfand–Fuchs Cocycle, and Third-Order Bol Operator

Develops the smooth analytic representation of the Virasoro group and Lie algebra on the circle
together with the algebraic linear-central-shift identity:

1. **Shifted algebraic Virasoro 2-cocycle**: general two-parameter central cocycle
   `generalCocycle c h m n` (`(c m^3 + h m) δ_{m+n,0}`), antisymmetry, Jacobi 2-cocycle identity,
   and exact coboundary elimination of the linear term `h m` via shifting the zero mode by `h / 2`.
2. **Universal-cover circle diffeomorphism group**: `SmoothCircleDiffeo`
   ($\widetilde{\mathrm{Diff}}_+(S^1)$) consisting of smooth maps `f : ℝ → ℝ` with `f' > 0` and
   `f(x + 2π) = f(x) + 2π`, equipped with its full `Group` structure via smooth homeomorphism
   inversion, the three-jet pointed isotropy subgroup `basedSubgroup` ($\mathrm{Diff}_0(S^1)$), and
   nontrivial rigid-shift and periodic-perturbation witnesses.
3. **Smooth circle vector fields and Gelfand–Fuchs central extension**: `SmoothCircleVect`
   ($\mathrm{Vect}(S^1)$) as a real Lie algebra under `⁅ξ, η⁆ = ξ η' - ξ' η`, the Gelfand–Fuchs
   2-cocycle `gelfandFuchsCocycle`, integration-by-parts equivalence, antisymmetry, Jacobi
   2-cocycle identity, Fourier mode evaluation, and the centrally extended Lie algebra
   `SmoothVirasoro`.
4. **Smooth dual, finite/infinitesimal coadjoint actions, and third-order Bol operator**:
   `SmoothVirasoroDual`, the $L^2(S^1)$ pairing `smoothPairing`, active and passive finite
   diffeomorphism coadjoint actions via `Dynamics.schwarzian`, the Schwarzian chain rule
   `coadjointAct_mul`, finite adjoint action and exact pairing invariance
   `smoothPairing_passiveCoadjointAct_adjointAct`, the third-order Bol/isotropy operator
   `bolOperator3` ($\nabla^{(3)}_{u,q}$), infinitesimal pairing invariance, Kirillov form identity,
   coadjoint commutator identity, and Korteweg–de Vries specialization.

## Main declarations

* `LieAlgebra.Virasoro.generalCocycle`, `LieAlgebra.Virasoro.generalCocycle_neg`,
  `LieAlgebra.Virasoro.generalCocycle_jacobi`, `LieAlgebra.Virasoro.shiftZero`,
  `LieAlgebra.Virasoro.generalCocycle_eq_cubic_add_coboundary`.
* `LieAlgebra.Virasoro.SmoothCircleDiffeo`, `LieAlgebra.Virasoro.SmoothCircleDiffeo.instGroup`,
  `LieAlgebra.Virasoro.SmoothCircleDiffeo.basedSubgroup`,
  `LieAlgebra.Virasoro.SmoothCircleDiffeo.circleShift`,
  `LieAlgebra.Virasoro.SmoothCircleDiffeo.basedPerturb`,
  `LieAlgebra.Virasoro.SmoothCircleDiffeo.basedPerturb_mem_basedSubgroup`,
  `LieAlgebra.Virasoro.SmoothCircleDiffeo.basedPerturb_ne_one`.
* `LieAlgebra.Virasoro.SmoothCircleVect`, `LieAlgebra.Virasoro.gelfandFuchsCocycle`,
  `LieAlgebra.Virasoro.gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two`,
  `LieAlgebra.Virasoro.gelfandFuchsCocycle_eq_skew_integral`,
  `LieAlgebra.Virasoro.gelfandFuchsCocycle_swap`, `LieAlgebra.Virasoro.gelfandFuchsCocycle_jacobi`,
  `LieAlgebra.Virasoro.SmoothVirasoro`.
* `LieAlgebra.Virasoro.SmoothVirasoroDual`, `LieAlgebra.Virasoro.smoothPairing`,
  `LieAlgebra.Virasoro.coadjointAct`, `LieAlgebra.Virasoro.coadjointAct_mul`,
  `LieAlgebra.Virasoro.passiveCoadjointAct`, `LieAlgebra.Virasoro.adjointAct`,
  `LieAlgebra.Virasoro.smoothPairing_passiveCoadjointAct_adjointAct`,
  `LieAlgebra.Virasoro.bolOperator3`, `LieAlgebra.Virasoro.infinitesimalCoadjoint`,
  `LieAlgebra.Virasoro.smoothPairing_infinitesimalCoadjoint`,
  `LieAlgebra.Virasoro.kirillov_eq_skew_bolOperator3`,
  `LieAlgebra.Virasoro.bolOperator3_commutator`, `LieAlgebra.Virasoro.bolOperator3_self`.

## References

* Viacheslav Goncharov, *An easier way to compute 2-cocycles coming from a reduction for
  semidirect products*, arXiv:2509.16169 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory
open scoped ContDiff Topology

namespace LieAlgebra.Virasoro

private lemma contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  have hlt : ((m + k : ℕ) : ℕ∞ω) < ∞ :=
    WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m + k))
  exact hf.differentiable_iteratedDeriv (m + k) hlt

private lemma contDiff_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  simpa using contDiff_iteratedDeriv_top hf 1

private lemma differentiableAt_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    DifferentiableAt ℝ (deriv f) x :=
  (contDiff_deriv_top hf).differentiable (by simp) x

/-! ### 1. General Two-Parameter Virasoro Cocycle and Zero-Mode Shift -/

section GeneralCocycle

variable {K : Type*} [CommRing K]

/-- Two-parameter algebraic Virasoro 2-cocycle `(c * m^3 + h * m) * δ_{m+n,0}` over `K`. -/
def generalCocycle (c h : K) (m n : ℤ) : K :=
  if m + n = 0 then c * (m : K) ^ 3 + h * (m : K) else 0

/-- Definitional formula for `LieAlgebra.Virasoro.generalCocycle`. -/
theorem generalCocycle_def (c h : K) (m n : ℤ) :
    generalCocycle c h m n = if m + n = 0 then c * (m : K) ^ 3 + h * (m : K) else 0 := by rfl

@[simp, grind =]
theorem generalCocycle_apply_of_add_eq_zero (c h : K) {m n : ℤ} (hmn : m + n = 0) :
    generalCocycle c h m n = c * (m : K) ^ 3 + h * (m : K) := by
  simp [generalCocycle_def, hmn]

@[simp, grind =]
theorem generalCocycle_apply_of_add_ne_zero (c h : K) {m n : ℤ} (hmn : m + n ≠ 0) :
    generalCocycle c h m n = 0 := by
  simp [generalCocycle_def, hmn]

/-- Antisymmetry of `generalCocycle`: `generalCocycle c h n m = -generalCocycle c h m n`. -/
theorem generalCocycle_neg (c h : K) (m n : ℤ) :
    generalCocycle c h n m = -generalCocycle c h m n := by
  by_cases hmn : m + n = 0
  · have hnm : n + m = 0 := by omega
    have hn : (n : K) = -(m : K) := by rw [show n = -m by omega, Int.cast_neg]
    rw [generalCocycle_apply_of_add_eq_zero c h hnm, generalCocycle_apply_of_add_eq_zero c h hmn,
      hn]
    ring
  · have hnm : n + m ≠ 0 := by omega
    rw [generalCocycle_apply_of_add_ne_zero c h hnm, generalCocycle_apply_of_add_ne_zero c h hmn,
      neg_zero]

@[simp, grind =]
theorem generalCocycle_self (c h : K) (m : ℤ) : generalCocycle c h m m = 0 := by
  by_cases hm : m + m = 0
  · have hm0 : m = 0 := by omega
    subst hm0
    simp
  · exact generalCocycle_apply_of_add_ne_zero c h hm

/-- Cyclic 2-cocycle Jacobi identity for `generalCocycle` over any commutative ring `K`. -/
theorem generalCocycle_jacobi (c h : K) (m n k : ℤ) :
    (m - n : K) * generalCocycle c h (m + n) k +
      (n - k : K) * generalCocycle c h (n + k) m +
      (k - m : K) * generalCocycle c h (k + m) n = 0 := by
  by_cases hsum : m + n + k = 0
  · have h1 : m + n + k = 0 := hsum
    have h2 : n + k + m = 0 := by omega
    have h3 : k + m + n = 0 := by omega
    have hk : (k : K) = -(m : K) - (n : K) := by
      rw [show k = -m - n by omega, Int.cast_sub, Int.cast_neg]
    rw [generalCocycle_apply_of_add_eq_zero c h h1,
      generalCocycle_apply_of_add_eq_zero c h h2,
      generalCocycle_apply_of_add_eq_zero c h h3]
    push_cast
    rw [hk]
    ring
  · have h1 : m + n + k ≠ 0 := hsum
    have h2 : n + k + m ≠ 0 := by omega
    have h3 : k + m + n ≠ 0 := by omega
    simp [h1, h2, h3]

/-- Linear functional on Witt modes shifting only the `0`-th mode by `h / 2`. -/
def shiftZero [Algebra ℚ K] (h : K) (m : ℤ) : K :=
  if m = 0 then algebraMap ℚ K (1 / 2) * h else 0

/-- Definitional formula for `LieAlgebra.Virasoro.shiftZero`. -/
theorem shiftZero_def [Algebra ℚ K] (h : K) (m : ℤ) :
    shiftZero h m = if m = 0 then algebraMap ℚ K (1 / 2) * h else 0 := by rfl

@[simp, grind =]
theorem shiftZero_zero [Algebra ℚ K] (h : K) : shiftZero h 0 = algebraMap ℚ K (1 / 2) * h := by
  simp [shiftZero_def]

@[simp, grind =]
theorem shiftZero_of_ne_zero [Algebra ℚ K] (h : K) {m : ℤ} (hm : m ≠ 0) : shiftZero h m = 0 := by
  simp [shiftZero_def, hm]

/-- **Elimination of the linear central-extension parameter `h` by shifting `L_0`**.
Over any commutative `ℚ`-algebra `K`, the two-parameter cocycle `(c m^3 + h m) δ_{m+n,0}` differs
from the pure cubic cocycle `c m^3 δ_{m+n,0}` by `(m - n) * shiftZero h (m + n)`. -/
theorem generalCocycle_eq_cubic_add_coboundary [Algebra ℚ K] (c h : K) (m n : ℤ) :
    generalCocycle c h m n =
      generalCocycle c 0 m n + ((m : K) - (n : K)) * shiftZero h (m + n) := by
  by_cases hmn : m + n = 0
  · have hn : (n : K) = -(m : K) := by rw [show n = -m by omega, Int.cast_neg]
    have htwo : (2 : K) * algebraMap ℚ K (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num,
        map_one]
    rw [generalCocycle_apply_of_add_eq_zero c h hmn,
      generalCocycle_apply_of_add_eq_zero c 0 hmn, hmn, shiftZero_zero, hn]
    calc
      c * (m : K) ^ 3 + h * (m : K)
          = c * (m : K) ^ 3 + 0 * (m : K) +
              ((2 : K) * algebraMap ℚ K (1 / 2)) * (m : K) * h := by
            rw [htwo]; ring
      _ = c * (m : K) ^ 3 + 0 * (m : K) + ((m : K) - -(m : K)) * (algebraMap ℚ K (1 / 2) * h) := by
            ring
  · simp [hmn]

end GeneralCocycle

/-! ### 2. Universal-Cover Smooth Circle Diffeomorphism Group -/

/-- Universal-cover orientation-preserving smooth diffeomorphisms of the circle
$\widetilde{\mathrm{Diff}}_+(S^1)$: smooth maps `f : ℝ → ℝ` satisfying `f'(x) > 0` and
`f(x + 2π) = f(x) + 2π` for all `x ∈ ℝ`. -/
@[ext]
structure SmoothCircleDiffeo where
  /-- Underlying smooth map `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Smoothness (`C^∞`) on `ℝ`. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- Strict positivity of the first derivative everywhere. -/
  deriv_pos : ∀ x : ℝ, 0 < deriv toFun x
  /-- Degree-one circle lift equivariance `f(x + 2π) = f(x) + 2π`. -/
  periodic_shift : ∀ x : ℝ, toFun (x + 2 * Real.pi) = toFun x + 2 * Real.pi

namespace SmoothCircleDiffeo

instance instCoeFun : CoeFun SmoothCircleDiffeo (fun _ ↦ ℝ → ℝ) := ⟨toFun⟩

/-- Every `SmoothCircleDiffeo` is differentiable everywhere on `ℝ`. -/
theorem differentiable (f : SmoothCircleDiffeo) : Differentiable ℝ f :=
  f.contDiff.differentiable (by simp)

/-- Every `SmoothCircleDiffeo` is continuous on `ℝ`. -/
theorem continuous (f : SmoothCircleDiffeo) : Continuous f := f.contDiff.continuous

/-- Every `SmoothCircleDiffeo` has nowhere-vanishing derivative. -/
theorem deriv_ne_zero (f : SmoothCircleDiffeo) (x : ℝ) : deriv f x ≠ 0 :=
  (f.deriv_pos x).ne'

/-- Natural-period equivariance `f(x + n * 2π) = f(x) + n * 2π`. -/
theorem periodic_shift_nat (f : SmoothCircleDiffeo) (x : ℝ) (n : ℕ) :
    f (x + (n : ℝ) * (2 * Real.pi)) = f x + (n : ℝ) * (2 * Real.pi) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    have hstep : x + ((k : ℝ) + 1) * (2 * Real.pi) =
        (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [hstep, f.periodic_shift, ih]
    ring

/-- Negative natural-period equivariance `f(x - n * 2π) = f(x) - n * 2π`. -/
theorem periodic_shift_neg_nat (f : SmoothCircleDiffeo) (x : ℝ) (n : ℕ) :
    f (x - (n : ℝ) * (2 * Real.pi)) = f x - (n : ℝ) * (2 * Real.pi) := by
  have h := f.periodic_shift_nat (x - (n : ℝ) * (2 * Real.pi)) n
  have harg : (x - (n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi) = x := by ring
  rw [harg] at h
  linarith

/-- Every `SmoothCircleDiffeo` is strictly monotone on `ℝ`. -/
theorem strictMono (f : SmoothCircleDiffeo) : StrictMono f :=
  strictMono_of_deriv_pos f.deriv_pos

/-- Every `SmoothCircleDiffeo` is surjective onto `ℝ`. -/
theorem surjective (f : SmoothCircleDiffeo) : Surjective f := by
  intro y
  have htwo_pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (|y - f 0| / (2 * Real.pi))
  have hbound : |y - f 0| < (N : ℝ) * (2 * Real.pi) := by
    rwa [div_lt_iff₀ htwo_pi] at hN
  let a : ℝ := 0 - (N : ℝ) * (2 * Real.pi)
  let b : ℝ := 0 + (N : ℝ) * (2 * Real.pi)
  have hlow : f a ≤ y := by
    have hsh := f.periodic_shift_neg_nat 0 N
    linarith [abs_lt.mp hbound]
  have hhigh : y ≤ f b := by
    have hsh := f.periodic_shift_nat 0 N
    linarith [abs_lt.mp hbound]
  have hab : a ≤ b := by dsimp [a, b]; nlinarith [Real.pi_pos]
  rcases intermediate_value_Icc hab f.continuous.continuousOn ⟨hlow, hhigh⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Every `SmoothCircleDiffeo` is bijective on `ℝ`. -/
theorem bijective (f : SmoothCircleDiffeo) : Bijective f :=
  ⟨f.strictMono.injective, f.surjective⟩

/-- Underlying order-preserving homeomorphism `ℝ ≃ₜ ℝ` of a `SmoothCircleDiffeo`. -/
noncomputable def toHomeomorph (f : SmoothCircleDiffeo) : ℝ ≃ₜ ℝ :=
  (f.strictMono.orderIsoOfSurjective f f.surjective).toHomeomorph

@[simp, grind =]
theorem toHomeomorph_apply (f : SmoothCircleDiffeo) (x : ℝ) : f.toHomeomorph x = f x := by rfl

@[simp, grind =]
theorem apply_toHomeomorph_symm (f : SmoothCircleDiffeo) (y : ℝ) :
    f (f.toHomeomorph.symm y) = y :=
  f.toHomeomorph.apply_symm_apply y

@[simp, grind =]
theorem toHomeomorph_symm_apply (f : SmoothCircleDiffeo) (x : ℝ) :
    f.toHomeomorph.symm (f x) = x :=
  f.toHomeomorph.symm_apply_apply x

/-- Smoothness (`C^∞`) of the inverse map `f.toHomeomorph.symm`. -/
theorem contDiff_symm (f : SmoothCircleDiffeo) : ContDiff ℝ ∞ f.toHomeomorph.symm :=
  f.toHomeomorph.contDiff_symm_deriv f.deriv_ne_zero
    (fun x ↦ (f.differentiable x).hasDerivAt) f.contDiff

/-- Derivative formula `(f⁻¹)'(y) = (f'(f⁻¹(y)))⁻¹`. -/
theorem deriv_symm_apply (f : SmoothCircleDiffeo) (y : ℝ) :
    deriv f.toHomeomorph.symm y = (deriv f (f.toHomeomorph.symm y))⁻¹ := by
  have hcomp : HasDerivAt (f ∘ f.toHomeomorph.symm) 1 y := by
    have heq : (f ∘ f.toHomeomorph.symm) = id := funext f.apply_toHomeomorph_symm
    rw [heq]
    exact hasDerivAt_id y
  have hchain : HasDerivAt (f ∘ f.toHomeomorph.symm)
      (deriv f (f.toHomeomorph.symm y) * deriv f.toHomeomorph.symm y) y :=
    (f.differentiable _).hasDerivAt.comp y
      ((f.contDiff_symm.differentiable (by simp)) y).hasDerivAt
  exact eq_inv_of_mul_eq_one_right (hchain.unique hcomp)

/-- First derivative of a `SmoothCircleDiffeo` is `2π`-periodic. -/
theorem periodic_deriv (f : SmoothCircleDiffeo) : Periodic (deriv f) (2 * Real.pi) := by
  intro x
  have hfun : (fun y ↦ f (y + 2 * Real.pi)) = fun y ↦ f y + 2 * Real.pi :=
    funext f.periodic_shift
  have h1 : deriv (fun y ↦ f (y + 2 * Real.pi)) x = deriv f (x + 2 * Real.pi) := by
    simpa using deriv_comp_add_const f (2 * Real.pi) x
  have h2 : deriv (fun y ↦ f y + 2 * Real.pi) x = deriv f x := deriv_add_const (2 * Real.pi)
  rw [← h1, hfun, h2]

/-- Iterated derivatives of order `k ≥ 1` of a `SmoothCircleDiffeo` are `2π`-periodic. -/
theorem periodic_iteratedDeriv (f : SmoothCircleDiffeo) {k : ℕ} (hk : 1 ≤ k) :
    Periodic (iteratedDeriv k f) (2 * Real.pi) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [iteratedDeriv_succ']
  have hper := f.periodic_deriv
  intro x
  have hshift : (fun y ↦ deriv f (y + 2 * Real.pi)) = deriv f := funext hper
  calc
    iteratedDeriv m (deriv f) (x + 2 * Real.pi)
        = iteratedDeriv m (fun y ↦ deriv f (y + 2 * Real.pi)) x :=
          congrFun (iteratedDeriv_comp_add_const m (deriv f) (2 * Real.pi)).symm x
    _ = iteratedDeriv m (deriv f) x := by rw [hshift]

/-- Group structure on `SmoothCircleDiffeo` under composition. -/
noncomputable instance instGroup : Group SmoothCircleDiffeo where
  one := ⟨id, contDiff_id, fun _ ↦ by simp, fun _ ↦ rfl⟩
  mul f g :=
    { toFun := f ∘ g
      contDiff := f.contDiff.comp g.contDiff
      deriv_pos := fun x ↦ by
        rw [deriv_comp x (f.differentiable (g x)) (g.differentiable x)]
        exact mul_pos (f.deriv_pos (g x)) (g.deriv_pos x)
      periodic_shift := fun x ↦ by
        simp only [Function.comp_apply, g.periodic_shift, f.periodic_shift] }
  inv f :=
    { toFun := f.toHomeomorph.symm
      contDiff := f.contDiff_symm
      deriv_pos := fun y ↦ by
        rw [f.deriv_symm_apply y]
        exact inv_pos.mpr (f.deriv_pos _)
      periodic_shift := fun y ↦ by
        apply f.bijective.1
        rw [f.apply_toHomeomorph_symm, f.periodic_shift, f.apply_toHomeomorph_symm] }
  one_mul _ := by exact SmoothCircleDiffeo.ext (funext fun _ ↦ rfl)
  mul_one _ := by exact SmoothCircleDiffeo.ext (funext fun _ ↦ rfl)
  mul_assoc _ _ _ := by exact SmoothCircleDiffeo.ext (funext fun _ ↦ rfl)
  inv_mul_cancel f := by exact SmoothCircleDiffeo.ext (funext fun x ↦ f.toHomeomorph_symm_apply x)

@[simp] theorem coe_one : ⇑(1 : SmoothCircleDiffeo) = id := by rfl

@[simp] theorem coe_mul (f g : SmoothCircleDiffeo) : ⇑(f * g) = ⇑f ∘ ⇑g := by rfl

@[simp] theorem coe_inv (f : SmoothCircleDiffeo) : ⇑f⁻¹ = ⇑f.toHomeomorph.symm := by rfl

@[simp, grind =] theorem one_apply (x : ℝ) : (1 : SmoothCircleDiffeo) x = x := by rfl

@[simp, grind =] theorem mul_apply (f g : SmoothCircleDiffeo) (x : ℝ) : (f * g) x = f (g x) := by
  rfl

@[grind =] theorem apply_inv_self (f : SmoothCircleDiffeo) (y : ℝ) : f (f⁻¹ y) = y := by
  rw [coe_inv]; exact f.apply_toHomeomorph_symm y

@[simp, grind =] theorem inv_apply_self (f : SmoothCircleDiffeo) (x : ℝ) : f⁻¹ (f x) = x := by
  rw [coe_inv]; exact f.toHomeomorph_symm_apply x

theorem deriv_inv_apply (f : SmoothCircleDiffeo) (y : ℝ) :
    deriv (⇑f⁻¹) y = (deriv f (f⁻¹ y))⁻¹ := by
  rw [coe_inv]; exact f.deriv_symm_apply y

/-- The Schwarzian derivative of any `SmoothCircleDiffeo` is `2π`-periodic. -/
theorem periodic_schwarzian (f : SmoothCircleDiffeo) :
    Periodic (Dynamics.schwarzian f) (2 * Real.pi) := by
  intro x
  rw [Dynamics.schwarzian_def, Dynamics.schwarzian_def,
    f.periodic_iteratedDeriv (by decide : 1 ≤ 3) x,
    f.periodic_iteratedDeriv (by decide : 1 ≤ 2) x,
    f.periodic_deriv x]

/-- The Schwarzian derivative of any `SmoothCircleDiffeo` is smooth (`C^∞`). -/
theorem contDiff_schwarzian (f : SmoothCircleDiffeo) :
    ContDiff ℝ ∞ (Dynamics.schwarzian f) := by
  have h1 : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_top f.contDiff
  have h2 : ContDiff ℝ ∞ (iteratedDeriv 2 f) := contDiff_iteratedDeriv_top f.contDiff 2
  have h3 : ContDiff ℝ ∞ (iteratedDeriv 3 f) := contDiff_iteratedDeriv_top f.contDiff 3
  have hfun : Dynamics.schwarzian f = fun x ↦
      iteratedDeriv 3 f x / deriv f x - (3 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) ^ 2 :=
    funext (Dynamics.schwarzian_def f)
  rw [hfun]
  exact (h3.div h1 f.deriv_ne_zero).sub
    (contDiff_const.mul ((h2.div h1 f.deriv_ne_zero).pow 2))

/-- Three-jet pointed isotropy subgroup $\mathrm{Diff}_0(S^1) \le \widetilde{\mathrm{Diff}}_+(S^1)$
defined by `f 0 = 0`, `f' 0 = 1`, and `f'' 0 = 0`. -/
def basedSubgroup : Subgroup SmoothCircleDiffeo where
  carrier := {f | f 0 = 0 ∧ deriv f 0 = 1 ∧ iteratedDeriv 2 f 0 = 0}
  one_mem' := by simp [coe_one, iteratedDeriv_succ]
  mul_mem' := by
    intro f g hf hg
    rcases hf with ⟨hf0, hf1, hf2⟩
    rcases hg with ⟨hg0, hg1, hg2⟩
    have hcomp_deriv : deriv (⇑(f * g)) = fun x ↦ deriv f (g x) * deriv g x := by
      ext x
      rw [coe_mul]
      exact deriv_comp x (f.differentiable (g x)) (g.differentiable x)
    refine ⟨by simp [hg0, hf0], ?_, ?_⟩
    · rw [hcomp_deriv]
      simp [hg0, hf1, hg1]
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hcomp_deriv]
      have hdf := differentiableAt_deriv_top f.contDiff (g 0)
      have hdg := differentiableAt_deriv_top g.contDiff 0
      have hd1 : HasDerivAt (fun x ↦ deriv f (g x)) (deriv (deriv f) (g 0) * deriv g 0) 0 :=
        hdf.hasDerivAt.comp 0 (g.differentiable 0).hasDerivAt
      have hd2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hdg.hasDerivAt
      have hmul : deriv (fun x ↦ deriv f (g x) * deriv g x) 0 =
          deriv (deriv f) (g 0) * deriv g 0 * deriv g 0 + deriv f (g 0) * deriv (deriv g) 0 :=
        (hd1.mul hd2).deriv
      rw [hmul]
      have hf2' : deriv (deriv f) 0 = 0 := by simpa [iteratedDeriv_succ] using hf2
      have hg2' : deriv (deriv g) 0 = 0 := by simpa [iteratedDeriv_succ] using hg2
      simp [hg0, hf1, hg1, hf2', hg2']
  inv_mem' := by
    intro f hf
    rcases hf with ⟨hf0, hf1, hf2⟩
    have hinv0 : f⁻¹ 0 = 0 := by
      calc f⁻¹ 0 = f⁻¹ (f 0) := by rw [hf0]
      _ = 0 := f.inv_apply_self 0
    refine ⟨hinv0, ?_, ?_⟩
    · rw [f.deriv_inv_apply 0, hinv0, hf1, inv_one]
    · have hprod : f⁻¹ * f = 1 := inv_mul_cancel f
      have hcomp_deriv : deriv (⇑(f⁻¹ * f)) = fun x ↦ deriv (⇑f⁻¹) (f x) * deriv f x := by
        ext x
        rw [coe_mul]
        exact deriv_comp x (f⁻¹.differentiable (f x)) (f.differentiable x)
      have h2zero : iteratedDeriv 2 (⇑(f⁻¹ * f)) 0 = 0 := by
        rw [hprod, coe_one]
        simp [iteratedDeriv_succ]
      rw [iteratedDeriv_succ, iteratedDeriv_one, hcomp_deriv] at h2zero
      have hdf_inv := differentiableAt_deriv_top f⁻¹.contDiff (f 0)
      have hdf := differentiableAt_deriv_top f.contDiff 0
      have hd1 : HasDerivAt (fun x ↦ deriv (⇑f⁻¹) (f x))
          (deriv (deriv (⇑f⁻¹)) (f 0) * deriv f 0) 0 :=
        hdf_inv.hasDerivAt.comp 0 (f.differentiable 0).hasDerivAt
      have hd2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := hdf.hasDerivAt
      have hmul : deriv (fun x ↦ deriv (⇑f⁻¹) (f x) * deriv f x) 0 =
          deriv (deriv (⇑f⁻¹)) (f 0) * deriv f 0 * deriv f 0 +
            deriv (⇑f⁻¹) (f 0) * deriv (deriv f) 0 := (hd1.mul hd2).deriv
      rw [hmul] at h2zero
      have hf2' : deriv (deriv f) 0 = 0 := by simpa [iteratedDeriv_succ] using hf2
      have hinv1 : deriv (⇑f⁻¹) 0 = 1 := by rw [f.deriv_inv_apply 0, hinv0, hf1, inv_one]
      rw [hf0, hf1, hf2', hinv1] at h2zero
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      linarith

@[simp, grind =]
theorem mem_basedSubgroup_iff {f : SmoothCircleDiffeo} :
    f ∈ basedSubgroup ↔ f 0 = 0 ∧ deriv f 0 = 1 ∧ iteratedDeriv 2 f 0 = 0 := Iff.rfl

/-- Endpoint `2π` values of any element of `basedSubgroup`. -/
theorem basedSubgroup_eval_two_pi {f : SmoothCircleDiffeo} (hf : f ∈ basedSubgroup) :
    f (2 * Real.pi) = 2 * Real.pi ∧ deriv f (2 * Real.pi) = 1 ∧
      iteratedDeriv 2 f (2 * Real.pi) = 0 := by
  rcases hf with ⟨hf0, hf1, hf2⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [hf0] using f.periodic_shift 0
  · simpa [hf1] using f.periodic_deriv 0
  · simpa [hf2] using f.periodic_iteratedDeriv (by decide : 1 ≤ 2) 0

/-- Rigid circle translation `x ↦ x + a` in `SmoothCircleDiffeo`. -/
def circleShift (a : ℝ) : SmoothCircleDiffeo where
  toFun x := x + a
  contDiff := contDiff_id.add contDiff_const
  deriv_pos _ := by simp
  periodic_shift x := by ring

@[simp, grind =]
theorem circleShift_apply (a x : ℝ) : circleShift a x = x + a := by rfl

private lemma hasDerivAt_basedPerturbFun (x : ℝ) :
    HasDerivAt
      (fun t ↦ t + (1 / 8 : ℝ) * (Real.sin t - (1 / 2 : ℝ) * Real.sin (2 * t)))
      (1 + (1 / 8 : ℝ) * (Real.cos x - Real.cos (2 * x))) x := by
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hsin2 : HasDerivAt (fun t ↦ Real.sin (2 * t)) (Real.cos (2 * x) * 2) x :=
    h2t.sin
  have hsub : HasDerivAt (fun t ↦ Real.sin t - (1 / 2 : ℝ) * Real.sin (2 * t))
      (Real.cos x - (1 / 2 : ℝ) * (Real.cos (2 * x) * 2)) x :=
    (Real.hasDerivAt_sin x).sub (hsin2.const_mul (1 / 2 : ℝ))
  have htot : HasDerivAt
      (fun t ↦ t + (1 / 8 : ℝ) * (Real.sin t - (1 / 2 : ℝ) * Real.sin (2 * t)))
      (1 + (1 / 8 : ℝ) * (Real.cos x - (1 / 2 : ℝ) * (Real.cos (2 * x) * 2))) x :=
    (hasDerivAt_id x).add (hsub.const_mul (1 / 8 : ℝ))
  exact htot.congr_deriv (by ring)

/-- Nontrivial periodic diffeomorphism `x ↦ x + (1/8) * (sin x - (1/2) * sin (2x))` in
`basedSubgroup`. -/
noncomputable def basedPerturb : SmoothCircleDiffeo where
  toFun x := x + (1 / 8 : ℝ) * (Real.sin x - (1 / 2 : ℝ) * Real.sin (2 * x))
  contDiff := contDiff_id.add <| contDiff_const.mul <|
    Real.contDiff_sin.sub (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id)))
  deriv_pos x := by
    rw [(hasDerivAt_basedPerturbFun x).deriv]
    linarith [Real.neg_one_le_cos x, Real.cos_le_one (2 * x)]
  periodic_shift x := by
    have h1 : Real.sin (x + 2 * Real.pi) = Real.sin x := Real.sin_add_two_pi x
    have h2 : Real.sin (2 * (x + 2 * Real.pi)) = Real.sin (2 * x) := by
      rw [show 2 * (x + 2 * Real.pi) = 2 * x + 2 * (2 * Real.pi) by ring]
      simpa using Real.sin_periodic.nat_mul 2 (2 * x)
    simp only [h1, h2]
    ring

/-- `basedPerturb` belongs to the three-jet pointed subgroup `basedSubgroup`. -/
theorem basedPerturb_mem_basedSubgroup : basedPerturb ∈ basedSubgroup := by
  have hd1 : deriv (⇑basedPerturb) =
      fun x ↦ 1 + (1 / 8 : ℝ) * (Real.cos x - Real.cos (2 * x)) :=
    funext fun x ↦ (hasDerivAt_basedPerturbFun x).deriv
  refine ⟨by simp [basedPerturb], ?_, ?_⟩
  · rw [hd1]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have hcos2 : HasDerivAt (fun t ↦ Real.cos (2 * t)) (-Real.sin (2 * 0) * 2) 0 :=
      h2t.cos
    have hd2 : HasDerivAt (fun t ↦ 1 + (1 / 8 : ℝ) * (Real.cos t - Real.cos (2 * t)))
        (0 + (1 / 8 : ℝ) * (-Real.sin 0 - (-Real.sin (2 * 0) * 2))) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        (((Real.hasDerivAt_cos 0).sub hcos2).const_mul (1 / 8 : ℝ))
    rw [hd2.deriv]
    simp

/-- `basedPerturb` is non-identity (`basedPerturb ≠ 1`), witnessing nontriviality of
`basedSubgroup`. -/
theorem basedPerturb_ne_one : basedPerturb ≠ 1 := by
  intro h
  have hval := congrArg (fun f : SmoothCircleDiffeo ↦ f (Real.pi / 2)) h
  simp only [basedPerturb, one_apply, Real.sin_pi_div_two] at hval
  have hsin_pi : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  rw [hsin_pi] at hval
  linarith

end SmoothCircleDiffeo

/-! ### 3. Smooth Circle Vector Fields, Gelfand–Fuchs Cocycle, and Smooth Virasoro Algebra -/

/-- Smooth `2π`-periodic vector fields $\xi(\theta)\,\partial_\theta$ on the circle $S^1$. -/
@[ext]
structure SmoothCircleVect where
  /-- Underlying smooth `2π`-periodic coefficient function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Smoothness (`C^∞`) on `ℝ`. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- Periodicity with period `2π`. -/
  periodic : Periodic toFun (2 * Real.pi)

namespace SmoothCircleVect

instance instCoeFun : CoeFun SmoothCircleVect (fun _ ↦ ℝ → ℝ) := ⟨toFun⟩

theorem continuous (ξ : SmoothCircleVect) : Continuous ξ := ξ.contDiff.continuous

theorem differentiable (ξ : SmoothCircleVect) : Differentiable ℝ ξ :=
  ξ.contDiff.differentiable (by simp)

theorem contDiff_iteratedDeriv (ξ : SmoothCircleVect) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k ξ) :=
  contDiff_iteratedDeriv_top ξ.contDiff k

theorem contDiff_deriv (ξ : SmoothCircleVect) : ContDiff ℝ ∞ (deriv ξ) :=
  contDiff_deriv_top ξ.contDiff

theorem periodic_iteratedDeriv (ξ : SmoothCircleVect) (k : ℕ) :
    Periodic (iteratedDeriv k ξ) (2 * Real.pi) := by
  intro x
  have hshift : (fun y ↦ ξ (y + 2 * Real.pi)) = ⇑ξ := funext ξ.periodic
  calc
    iteratedDeriv k ξ (x + 2 * Real.pi)
        = iteratedDeriv k (fun y ↦ ξ (y + 2 * Real.pi)) x :=
          congrFun (iteratedDeriv_comp_add_const k ξ (2 * Real.pi)).symm x
    _ = iteratedDeriv k ξ x := by rw [hshift]

theorem periodic_deriv (ξ : SmoothCircleVect) : Periodic (deriv ξ) (2 * Real.pi) := by
  simpa using ξ.periodic_iteratedDeriv 1

instance instZero : Zero SmoothCircleVect := ⟨⟨0, contDiff_const, fun _ ↦ rfl⟩⟩

instance instAdd : Add SmoothCircleVect :=
  ⟨fun ξ η ↦ ⟨ξ + η, ContDiff.add ξ.contDiff η.contDiff, ξ.periodic.add η.periodic⟩⟩

instance instNeg : Neg SmoothCircleVect :=
  ⟨fun ξ ↦ ⟨-ξ, ContDiff.neg ξ.contDiff, fun x ↦ by simp [ξ.periodic x]⟩⟩

instance instSub : Sub SmoothCircleVect :=
  ⟨fun ξ η ↦ ⟨ξ - η, ContDiff.sub ξ.contDiff η.contDiff, ξ.periodic.sub η.periodic⟩⟩

instance instAddCommGroup : AddCommGroup SmoothCircleVect where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by exact SmoothCircleVect.ext (funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := by exact SmoothCircleVect.ext (funext fun _ ↦ zero_add _)
  add_zero _ := by exact SmoothCircleVect.ext (funext fun _ ↦ add_zero _)
  neg_add_cancel _ := by exact SmoothCircleVect.ext (funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := by exact SmoothCircleVect.ext (funext fun _ ↦ add_comm _ _)
  sub_eq_add_neg _ _ := by exact SmoothCircleVect.ext (funext fun _ ↦ sub_eq_add_neg _ _)

instance instSMulReal : SMul ℝ SmoothCircleVect :=
  ⟨fun r ξ ↦ ⟨fun x ↦ r * ξ x, ContDiff.mul contDiff_const ξ.contDiff,
    fun x ↦ by simp [ξ.periodic x]⟩⟩

instance instModule : Module ℝ SmoothCircleVect where
  one_smul _ := by exact SmoothCircleVect.ext (funext fun _ ↦ one_mul _)
  mul_smul _ _ _ := by exact SmoothCircleVect.ext (funext fun _ ↦ mul_assoc _ _ _)
  smul_zero _ := by exact SmoothCircleVect.ext (funext fun _ ↦ mul_zero _)
  smul_add _ _ _ := by exact SmoothCircleVect.ext (funext fun _ ↦ mul_add _ _ _)
  add_smul _ _ _ := by exact SmoothCircleVect.ext (funext fun _ ↦ add_mul _ _ _)
  zero_smul _ := by exact SmoothCircleVect.ext (funext fun _ ↦ zero_mul _)

@[simp] theorem coe_add (ξ η : SmoothCircleVect) : ⇑(ξ + η) = ⇑ξ + ⇑η := by rfl

@[simp] theorem coe_neg (ξ : SmoothCircleVect) : ⇑(-ξ) = -⇑ξ := by rfl

@[simp] theorem coe_sub (ξ η : SmoothCircleVect) : ⇑(ξ - η) = ⇑ξ - ⇑η := by rfl

@[simp] theorem coe_smul (r : ℝ) (ξ : SmoothCircleVect) : ⇑(r • ξ) = fun x ↦ r * ξ x := by rfl

@[simp, grind =] theorem zero_apply (x : ℝ) : (0 : SmoothCircleVect) x = 0 := by rfl

@[simp, grind =] theorem add_apply (ξ η : SmoothCircleVect) (x : ℝ) : (ξ + η) x = ξ x + η x := by
  rfl

@[simp, grind =] theorem neg_apply (ξ : SmoothCircleVect) (x : ℝ) : (-ξ) x = -ξ x := by rfl

@[simp, grind =] theorem sub_apply (ξ η : SmoothCircleVect) (x : ℝ) : (ξ - η) x = ξ x - η x := by
  rfl

@[simp, grind =] theorem smul_apply (r : ℝ) (ξ : SmoothCircleVect) (x : ℝ) :
    (r • ξ) x = r * ξ x := by rfl

/-- Spatial differentiation `ξ ↦ ξ'` as an `ℝ`-linear endomorphism of `SmoothCircleVect`. -/
noncomputable def derivVect : SmoothCircleVect →ₗ[ℝ] SmoothCircleVect where
  toFun ξ := ⟨deriv ξ, ξ.contDiff_deriv, ξ.periodic_deriv⟩
  map_add' ξ η := by
    apply SmoothCircleVect.ext; ext x
    exact deriv_add (ξ.differentiable x) (η.differentiable x)
  map_smul' r ξ := by
    apply SmoothCircleVect.ext; ext x
    simp [coe_smul, deriv_const_mul r (ξ.differentiable x)]

@[simp, grind =]
theorem derivVect_apply (ξ : SmoothCircleVect) (x : ℝ) : derivVect ξ x = deriv ξ x := by rfl

/-- Pointwise multiplication of smooth `2π`-periodic functions on $S^1$. -/
def mulVect (ξ η : SmoothCircleVect) : SmoothCircleVect where
  toFun x := ξ x * η x
  contDiff := ContDiff.mul ξ.contDiff η.contDiff
  periodic := ξ.periodic.mul η.periodic

@[simp, grind =]
theorem mulVect_apply (ξ η : SmoothCircleVect) (x : ℝ) : mulVect ξ η x = ξ x * η x := by rfl

/-- Lie ring structure on `SmoothCircleVect` given by the 1D vector-field bracket
`⁅ξ, η⁆(x) = ξ(x) η'(x) - ξ'(x) η(x)`. -/
noncomputable instance instLieRing : LieRing SmoothCircleVect where
  bracket ξ η := mulVect ξ (derivVect η) - mulVect (derivVect ξ) η
  add_lie ξ₁ ξ₂ η := by
    apply SmoothCircleVect.ext; ext x
    change (ξ₁ x + ξ₂ x) * deriv η x - deriv (⇑ξ₁ + ⇑ξ₂) x * η x =
      (ξ₁ x * deriv η x - deriv ξ₁ x * η x) + (ξ₂ x * deriv η x - deriv ξ₂ x * η x)
    rw [deriv_add (ξ₁.differentiable x) (ξ₂.differentiable x)]; ring
  lie_add ξ η₁ η₂ := by
    apply SmoothCircleVect.ext; ext x
    change ξ x * deriv (⇑η₁ + ⇑η₂) x - deriv ξ x * (η₁ x + η₂ x) =
      (ξ x * deriv η₁ x - deriv ξ x * η₁ x) + (ξ x * deriv η₂ x - deriv ξ x * η₂ x)
    rw [deriv_add (η₁.differentiable x) (η₂.differentiable x)]; ring
  lie_self ξ := by
    apply SmoothCircleVect.ext; ext x
    change ξ x * deriv ξ x - deriv ξ x * ξ x = 0
    ring
  leibniz_lie ξ η ζ := by
    apply SmoothCircleVect.ext; ext x
    have hd_lie (a b : SmoothCircleVect) :
        deriv (fun y ↦ a y * deriv b y - deriv a y * b y) x =
          a x * deriv (deriv b) x - deriv (deriv a) x * b x := by
      have ha2 := (differentiableAt_deriv_top a.contDiff x).hasDerivAt
      have hb2 := (differentiableAt_deriv_top b.contDiff x).hasDerivAt
      have h1 := (a.differentiable x).hasDerivAt.mul hb2
      have h2 := ha2.mul (b.differentiable x).hasDerivAt
      exact ((h1.sub h2).congr_deriv (by ring)).deriv
    change ξ x * deriv (fun y ↦ η y * deriv ζ y - deriv η y * ζ y) x -
        deriv ξ x * (η x * deriv ζ x - deriv η x * ζ x) =
      ((ξ x * deriv η x - deriv ξ x * η x) * deriv ζ x -
        deriv (fun y ↦ ξ y * deriv η y - deriv ξ y * η y) x * ζ x) +
      (η x * deriv (fun y ↦ ξ y * deriv ζ y - deriv ξ y * ζ y) x -
        deriv η x * (ξ x * deriv ζ x - deriv ξ x * ζ x))
    rw [hd_lie η ζ, hd_lie ξ η, hd_lie ξ ζ]
    ring

noncomputable instance instLieAlgebra : LieAlgebra ℝ SmoothCircleVect where
  lie_smul r ξ η := by
    apply SmoothCircleVect.ext; ext x
    change ξ x * deriv (fun y ↦ r * η y) x - deriv ξ x * (r * η x) =
      r * (ξ x * deriv η x - deriv ξ x * η x)
    rw [deriv_const_mul r (η.differentiable x)]; ring

@[simp, grind =]
theorem lie_apply (ξ η : SmoothCircleVect) (x : ℝ) :
    ⁅ξ, η⁆ x = ξ x * deriv η x - deriv ξ x * η x := by rfl

theorem deriv_lie_apply (ξ η : SmoothCircleVect) (x : ℝ) :
    deriv (⇑⁅ξ, η⁆) x = ξ x * iteratedDeriv 2 η x - iteratedDeriv 2 ξ x * η x := by
  have hξ2 := (differentiableAt_deriv_top ξ.contDiff x).hasDerivAt
  have hη2 := (differentiableAt_deriv_top η.contDiff x).hasDerivAt
  have hsub := ((ξ.differentiable x).hasDerivAt.mul hη2).sub
    (hξ2.mul (η.differentiable x).hasDerivAt)
  have hd : deriv (fun y ↦ ξ y * deriv η y - deriv ξ y * η y) x =
      ξ x * deriv (deriv η) x - deriv (deriv ξ) x * η x :=
    (hsub.congr_deriv (by ring)).deriv
  have hcoe : (⇑⁅ξ, η⁆) = fun y ↦ ξ y * deriv η y - deriv ξ y * η y := funext (lie_apply ξ η)
  rw [hcoe, hd, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]

end SmoothCircleVect

/-! ### 4. Gelfand–Fuchs 2-Cocycle and Smooth Virasoro Lie Algebra -/

private lemma periodic_integral_deriv_mul {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf_per : Periodic f (2 * Real.pi)) (hg_per : Periodic g (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv f θ * g θ) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * deriv g θ) := by
  have hfp : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_top hf
  have hgp : ContDiff ℝ ∞ (deriv g) := contDiff_deriv_top hg
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 2 * Real.pi)
    (u := g) (u' := deriv g) (v := f) (v' := deriv f)
    (fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt)
    (hgp.continuous.intervalIntegrable _ _)
    (hfp.continuous.intervalIntegrable _ _)
  have hbound : g (2 * Real.pi) * f (2 * Real.pi) - g 0 * f 0 = 0 := by
    have hg0 := hg_per 0
    have hf0 := hf_per 0
    simp only [zero_add] at hg0 hf0
    rw [hg0, hf0, sub_self]
  have hcomm1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv f θ * g θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * deriv f θ :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hcomm2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ * f θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * deriv g θ :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm1, hibp, hbound, zero_sub, hcomm2]

/-- The Gelfand–Fuchs 2-cocycle on `SmoothCircleVect`:
`ω_GF(ξ, η) = (1 / 2π) ∫_0^{2π} ξ(θ) η'''(θ) dθ = -(1 / 2π) ∫_0^{2π} ξ'(θ) η''(θ) dθ`. -/
noncomputable def gelfandFuchsCocycle (ξ η : SmoothCircleVect) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ξ θ * iteratedDeriv 3 η θ

/-- Definitional formula for `LieAlgebra.Virasoro.gelfandFuchsCocycle`. -/
theorem gelfandFuchsCocycle_def (ξ η : SmoothCircleVect) :
    gelfandFuchsCocycle ξ η =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ξ θ * iteratedDeriv 3 η θ := by rfl

/-- First integration-by-parts form of `gelfandFuchsCocycle`:
`gelfandFuchsCocycle ξ η = -(1 / 2π) ∫_0^{2π} ξ'(θ) η''(θ) dθ`. -/
theorem gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two (ξ η : SmoothCircleVect) :
    gelfandFuchsCocycle ξ η =
      -(1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv ξ θ * iteratedDeriv 2 η θ := by
  have h3 : iteratedDeriv 3 η = deriv (iteratedDeriv 2 η) := iteratedDeriv_succ
  have hibp := periodic_integral_deriv_mul (η.contDiff_iteratedDeriv 2) ξ.contDiff
    (η.periodic_iteratedDeriv 2) ξ.periodic
  rw [gelfandFuchsCocycle_def]
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ξ θ * iteratedDeriv 3 η θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (iteratedDeriv 2 η) θ * ξ θ := by
    rw [h3]
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 η θ * deriv ξ θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv ξ θ * iteratedDeriv 2 η θ :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [h1, hibp, h2]
  ring

/-- Antisymmetry of `gelfandFuchsCocycle`: `gelfandFuchsCocycle η ξ = -gelfandFuchsCocycle ξ η`. -/
theorem gelfandFuchsCocycle_swap (ξ η : SmoothCircleVect) :
    gelfandFuchsCocycle η ξ = -gelfandFuchsCocycle ξ η := by
  rw [gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two η ξ,
    gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two ξ η]
  have h2 : iteratedDeriv 2 ξ = deriv (deriv ξ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h2' : iteratedDeriv 2 η = deriv (deriv η) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hibp := periodic_integral_deriv_mul ξ.contDiff_deriv η.contDiff_deriv
    ξ.periodic_deriv η.periodic_deriv
  have hcomm1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv η θ * iteratedDeriv 2 ξ θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv ξ) θ * deriv η θ := by
    rw [h2]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm1, hibp, ← h2']
  ring

@[simp, grind =]
theorem gelfandFuchsCocycle_self (ξ : SmoothCircleVect) : gelfandFuchsCocycle ξ ξ = 0 := by
  linarith [gelfandFuchsCocycle_swap ξ ξ]

/-- Manifestly antisymmetric integral formula
`gelfandFuchsCocycle ξ η = (1 / 4π) ∫_0^{2π} (ξ η''' - ξ''' η) dθ`. -/
theorem gelfandFuchsCocycle_eq_skew_integral (ξ η : SmoothCircleVect) :
    gelfandFuchsCocycle ξ η = (1 / (4 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ θ * iteratedDeriv 3 η θ - iteratedDeriv 3 ξ θ * η θ) := by
  have hswap := gelfandFuchsCocycle_swap ξ η
  rw [gelfandFuchsCocycle_def, gelfandFuchsCocycle_def] at hswap
  rw [gelfandFuchsCocycle_def]
  have hi1 : IntervalIntegrable (fun θ ↦ ξ θ * iteratedDeriv 3 η θ) volume 0 (2 * Real.pi) :=
    (ξ.continuous.mul (η.contDiff_iteratedDeriv 3).continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ iteratedDeriv 3 ξ θ * η θ) volume 0 (2 * Real.pi) :=
    ((ξ.contDiff_iteratedDeriv 3).continuous.mul η.continuous).intervalIntegrable _ _
  have hcomm : (∫ θ in (0 : ℝ)..(2 * Real.pi), η θ * iteratedDeriv 3 ξ θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 3 ξ θ * η θ :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm] at hswap
  rw [intervalIntegral.integral_sub hi1 hi2]
  have h4pi : (1 / (4 * Real.pi) : ℝ) = (1 / 2 : ℝ) * (1 / (2 * Real.pi)) := by ring
  rw [h4pi]
  linarith

/-- **Gelfand–Fuchs 2-cocycle Jacobi identity** on `SmoothCircleVect`. -/
theorem gelfandFuchsCocycle_jacobi (ξ η ζ : SmoothCircleVect) :
    gelfandFuchsCocycle ⁅ξ, η⁆ ζ + gelfandFuchsCocycle ⁅η, ζ⁆ ξ +
      gelfandFuchsCocycle ⁅ζ, ξ⁆ η = 0 := by
  rw [gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two ⁅ξ, η⁆ ζ,
    gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two ⁅η, ζ⁆ ξ,
    gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two ⁅ζ, ξ⁆ η]
  have hterm (a b c : SmoothCircleVect) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (⇑⁅a, b⁆) θ * iteratedDeriv 2 c θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (a θ * iteratedDeriv 2 b θ * iteratedDeriv 2 c θ -
            iteratedDeriv 2 a θ * b θ * iteratedDeriv 2 c θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [SmoothCircleVect.deriv_lie_apply a b θ]
    ring
  rw [hterm ξ η ζ, hterm η ζ ξ, hterm ζ ξ η]
  have hint (a b c : SmoothCircleVect) :
      IntervalIntegrable
        (fun θ ↦ a θ * iteratedDeriv 2 b θ * iteratedDeriv 2 c θ -
          iteratedDeriv 2 a θ * b θ * iteratedDeriv 2 c θ) volume 0 (2 * Real.pi) :=
    (((a.continuous.mul (b.contDiff_iteratedDeriv 2).continuous).mul
      (c.contDiff_iteratedDeriv 2).continuous).sub
      (((a.contDiff_iteratedDeriv 2).continuous.mul b.continuous).mul
        (c.contDiff_iteratedDeriv 2).continuous)).intervalIntegrable _ _
  have hsum :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ θ * iteratedDeriv 2 η θ * iteratedDeriv 2 ζ θ -
          iteratedDeriv 2 ξ θ * η θ * iteratedDeriv 2 ζ θ)) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (η θ * iteratedDeriv 2 ζ θ * iteratedDeriv 2 ξ θ -
          iteratedDeriv 2 η θ * ζ θ * iteratedDeriv 2 ξ θ)) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ζ θ * iteratedDeriv 2 ξ θ * iteratedDeriv 2 η θ -
          iteratedDeriv 2 ζ θ * ξ θ * iteratedDeriv 2 η θ)) = 0 := by
    rw [← intervalIntegral.integral_add (hint ξ η ζ) (hint η ζ ξ),
      ← intervalIntegral.integral_add ((hint ξ η ζ).add (hint η ζ ξ)) (hint ζ ξ η)]
    convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 2 * Real.pi) using 2
    ext θ; ring
  linear_combination -(1 / (2 * Real.pi)) * hsum

/-- Non-vanishing benchmark of `gelfandFuchsCocycle` on fundamental trigonometric modes:
`gelfandFuchsCocycle cos sin = -1 / 2`. -/
theorem gelfandFuchsCocycle_cos_sin_one :
    gelfandFuchsCocycle
      ⟨Real.cos, Real.contDiff_cos, Real.cos_periodic⟩
      ⟨Real.sin, Real.contDiff_sin, Real.sin_periodic⟩ = -(1 / 2 : ℝ) := by
  rw [gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two]
  have hd_cos : deriv Real.cos = fun θ ↦ -Real.sin θ := Real.deriv_cos'
  have hd2_sin : iteratedDeriv 2 Real.sin = fun θ ↦ -Real.sin θ := by
    ext θ
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
  change -(1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv Real.cos θ * iteratedDeriv 2 Real.sin θ) = -(1 / 2 : ℝ)
  rw [hd_cos, hd2_sin]
  have hsq : (∫ θ in (0 : ℝ)..(2 * Real.pi), (-Real.sin θ) * (-Real.sin θ)) = Real.pi := by
    have heq : (fun θ ↦ (-Real.sin θ) * (-Real.sin θ)) = fun θ ↦ Real.sin θ ^ 2 := by
      ext θ; ring
    rw [heq, integral_sin_sq]
    simp [Real.sin_zero]
  rw [hsq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Smooth centrally extended Virasoro Lie algebra $\mathrm{Vect}(S^1) \oplus \mathbb{R}$ equipped
with the Gelfand–Fuchs 2-cocycle. -/
@[ext]
structure SmoothVirasoro where
  /-- Vector-field component in $\mathrm{Vect}(S^1)$. -/
  vect : SmoothCircleVect
  /-- Central scalar component in $\mathbb{R}$. -/
  central : ℝ

namespace SmoothVirasoro

instance instZero : Zero SmoothVirasoro := ⟨⟨0, 0⟩⟩

instance instAdd : Add SmoothVirasoro := ⟨fun x y ↦ ⟨x.vect + y.vect, x.central + y.central⟩⟩

instance instNeg : Neg SmoothVirasoro := ⟨fun x ↦ ⟨-x.vect, -x.central⟩⟩

instance instSub : Sub SmoothVirasoro := ⟨fun x y ↦ ⟨x.vect - y.vect, x.central - y.central⟩⟩

instance instAddCommGroup : AddCommGroup SmoothVirasoro where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by exact SmoothVirasoro.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := by exact SmoothVirasoro.ext (zero_add _) (zero_add _)
  add_zero _ := by exact SmoothVirasoro.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := by exact SmoothVirasoro.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := by exact SmoothVirasoro.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := by exact SmoothVirasoro.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instSMulReal : SMul ℝ SmoothVirasoro := ⟨fun r x ↦ ⟨r • x.vect, r * x.central⟩⟩

instance instModule : Module ℝ SmoothVirasoro where
  one_smul _ := by exact SmoothVirasoro.ext (one_smul _ _) (one_mul _)
  mul_smul _ _ _ := by exact SmoothVirasoro.ext (mul_smul _ _ _) (mul_assoc _ _ _)
  smul_zero _ := by exact SmoothVirasoro.ext (smul_zero _) (mul_zero _)
  smul_add _ _ _ := by exact SmoothVirasoro.ext (smul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := by exact SmoothVirasoro.ext (add_smul _ _ _) (add_mul _ _ _)
  zero_smul _ := by exact SmoothVirasoro.ext (zero_smul _ _) (zero_mul _)

private lemma gelfandFuchs_add_left (ξ₁ ξ₂ η : SmoothCircleVect) :
    gelfandFuchsCocycle (ξ₁ + ξ₂) η = gelfandFuchsCocycle ξ₁ η + gelfandFuchsCocycle ξ₂ η := by
  rw [gelfandFuchsCocycle_def, gelfandFuchsCocycle_def, gelfandFuchsCocycle_def]
  have hi1 : IntervalIntegrable (fun θ ↦ ξ₁ θ * iteratedDeriv 3 η θ) volume 0 (2 * Real.pi) :=
    (ξ₁.continuous.mul (η.contDiff_iteratedDeriv 3).continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ ξ₂ θ * iteratedDeriv 3 η θ) volume 0 (2 * Real.pi) :=
    (ξ₂.continuous.mul (η.contDiff_iteratedDeriv 3).continuous).intervalIntegrable _ _
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), (ξ₁ + ξ₂) θ * iteratedDeriv 3 η θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ₁ θ * iteratedDeriv 3 η θ + ξ₂ θ * iteratedDeriv 3 η θ) :=
    intervalIntegral.integral_congr fun _ _ ↦ add_mul _ _ _
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, mul_add]

private lemma gelfandFuchs_add_right (ξ η₁ η₂ : SmoothCircleVect) :
    gelfandFuchsCocycle ξ (η₁ + η₂) = gelfandFuchsCocycle ξ η₁ + gelfandFuchsCocycle ξ η₂ := by
  rw [← neg_neg (gelfandFuchsCocycle ξ (η₁ + η₂)), ← gelfandFuchsCocycle_swap,
    gelfandFuchs_add_left, gelfandFuchsCocycle_swap η₁ ξ, gelfandFuchsCocycle_swap η₂ ξ]
  ring

private lemma gelfandFuchs_smul_right (r : ℝ) (ξ η : SmoothCircleVect) :
    gelfandFuchsCocycle ξ (r • η) = r * gelfandFuchsCocycle ξ η := by
  rw [← neg_neg (gelfandFuchsCocycle ξ (r • η)), ← gelfandFuchsCocycle_swap,
    gelfandFuchsCocycle_def (r • η) ξ, gelfandFuchsCocycle_swap η ξ, gelfandFuchsCocycle_def]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), (r • η) θ * iteratedDeriv 3 ξ θ) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi), η θ * iteratedDeriv 3 ξ θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [mul_assoc]
  rw [hcongr]
  ring

private lemma gelfandFuchs_smul_left (r : ℝ) (ξ η : SmoothCircleVect) :
    gelfandFuchsCocycle (r • ξ) η = r * gelfandFuchsCocycle ξ η := by
  rw [← neg_neg (gelfandFuchsCocycle (r • ξ) η), ← gelfandFuchsCocycle_swap,
    gelfandFuchs_smul_right, gelfandFuchsCocycle_swap]
  ring

/-- Lie ring structure on `SmoothVirasoro` via
`⁅(ξ, a), (η, b)⁆ = (⁅ξ, η⁆, gelfandFuchsCocycle ξ η)`. -/
noncomputable instance instLieRing : LieRing SmoothVirasoro where
  bracket x y := ⟨⁅x.vect, y.vect⁆, gelfandFuchsCocycle x.vect y.vect⟩
  add_lie x y z := by exact SmoothVirasoro.ext (add_lie _ _ _) (gelfandFuchs_add_left _ _ _)
  lie_add x y z := by exact SmoothVirasoro.ext (lie_add _ _ _) (gelfandFuchs_add_right _ _ _)
  lie_self x := by exact SmoothVirasoro.ext (lie_self _) (gelfandFuchsCocycle_self _)
  leibniz_lie x y z := by
    refine SmoothVirasoro.ext (leibniz_lie _ _ _) ?_
    change gelfandFuchsCocycle x.vect ⁅y.vect, z.vect⁆ =
      gelfandFuchsCocycle ⁅x.vect, y.vect⁆ z.vect + gelfandFuchsCocycle y.vect ⁅x.vect, z.vect⁆
    have hj := gelfandFuchsCocycle_jacobi x.vect y.vect z.vect
    have hs1 := gelfandFuchsCocycle_swap ⁅y.vect, z.vect⁆ x.vect
    have hzx : ⁅z.vect, x.vect⁆ = (-1 : ℝ) • ⁅x.vect, z.vect⁆ := by
      rw [← lie_skew]
      apply SmoothCircleVect.ext; ext θ; simp
    have hs3 : gelfandFuchsCocycle ⁅z.vect, x.vect⁆ y.vect =
        gelfandFuchsCocycle y.vect ⁅x.vect, z.vect⁆ := by
      rw [hzx, gelfandFuchs_smul_left, gelfandFuchsCocycle_swap y.vect]
      ring
    linarith

noncomputable instance instLieAlgebra : LieAlgebra ℝ SmoothVirasoro where
  lie_smul r x y := by
    exact SmoothVirasoro.ext (lie_smul r x.vect y.vect)
      (gelfandFuchs_smul_right r x.vect y.vect)

@[simp, grind =]
theorem lie_vect (x y : SmoothVirasoro) : ⁅x, y⁆.vect = ⁅x.vect, y.vect⁆ := by rfl

@[simp, grind =]
theorem lie_central (x y : SmoothVirasoro) :
    ⁅x, y⁆.central = gelfandFuchsCocycle x.vect y.vect := by rfl

@[simp, grind =]
theorem neg_vect (x : SmoothVirasoro) : (-x).vect = -x.vect := by rfl

@[simp, grind =]
theorem neg_central (x : SmoothVirasoro) : (-x).central = -x.central := by rfl

end SmoothVirasoro

/-! ### 5. Smooth Dual, Finite & Infinitesimal Coadjoint Actions, and Third-Order Bol Operator -/

/-- Smooth regular dual $\widehat{\mathfrak{g}}^* \cong \Omega_2(S^1) \oplus \mathbb{R}$ of the
Virasoro algebra, consisting of a smooth `2π`-periodic quadratic-differential density `potential`
and a central dual charge `central`. -/
@[ext]
structure SmoothVirasoroDual where
  /-- Smooth `2π`-periodic quadratic differential potential $u(\theta)$. -/
  potential : SmoothCircleVect
  /-- Central dual scalar $b^* \in \mathbb{R}$. -/
  central : ℝ

/-- Invariant pairing $\langle (u, b^*) \mid (\xi, a) \rangle = b^* a + \frac{1}{2\pi}\int_0^{2\pi}
u(\theta)\xi(\theta)\,d\theta$ between `SmoothVirasoroDual` and `SmoothVirasoro`. -/
noncomputable def smoothPairing (w : SmoothVirasoroDual) (v : SmoothVirasoro) : ℝ :=
  w.central * v.central +
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w.potential θ * v.vect θ

/-- Definitional formula for `LieAlgebra.Virasoro.smoothPairing`. -/
theorem smoothPairing_def (w : SmoothVirasoroDual) (v : SmoothVirasoro) :
    smoothPairing w v = w.central * v.central +
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w.potential θ * v.vect θ := by rfl

/-- Active finite diffeomorphism coadjoint action on `SmoothVirasoroDual`:
`(Ad*_f (u, b))(x) = ((f'(x))^2 * u(f(x)) + b * S(f)(x), b)`. -/
noncomputable def coadjointAct (f : SmoothCircleDiffeo) (w : SmoothVirasoroDual) :
    SmoothVirasoroDual where
  potential :=
    { toFun := fun x ↦ (deriv f x) ^ 2 * w.potential (f x) + w.central * Dynamics.schwarzian f x
      contDiff := ContDiff.add
        (ContDiff.mul ((contDiff_deriv_top f.contDiff).pow 2)
          (w.potential.contDiff.comp f.contDiff))
        (ContDiff.mul contDiff_const f.contDiff_schwarzian)
      periodic := fun x ↦ by
        simp only [f.periodic_deriv x, f.periodic_shift x, w.potential.periodic (f x),
          f.periodic_schwarzian x] }
  central := w.central

@[simp, grind =]
theorem coadjointAct_potential_apply (f : SmoothCircleDiffeo) (w : SmoothVirasoroDual) (x : ℝ) :
    (coadjointAct f w).potential x =
      (deriv f x) ^ 2 * w.potential (f x) + w.central * Dynamics.schwarzian f x := by rfl

@[simp, grind =]
theorem coadjointAct_central (f : SmoothCircleDiffeo) (w : SmoothVirasoroDual) :
    (coadjointAct f w).central = w.central := by rfl

@[simp, grind =]
theorem coadjointAct_one (w : SmoothVirasoroDual) : coadjointAct 1 w = w := by
  refine SmoothVirasoroDual.ext (SmoothCircleVect.ext <| funext fun x ↦ ?_) rfl
  rw [coadjointAct_potential_apply, SmoothCircleDiffeo.coe_one]
  simp

/-- **Schwarzian chain / contravariant right-action law**:
`coadjointAct g (coadjointAct f w) = coadjointAct (f * g) w`. -/
theorem coadjointAct_mul (f g : SmoothCircleDiffeo) (w : SmoothVirasoroDual) :
    coadjointAct g (coadjointAct f w) = coadjointAct (f * g) w := by
  refine SmoothVirasoroDual.ext (SmoothCircleVect.ext <| funext fun x ↦ ?_) rfl
  simp only [coadjointAct_potential_apply, coadjointAct_central]
  have hd_comp : deriv (⇑(f * g)) x = deriv f (g x) * deriv g x := by
    rw [SmoothCircleDiffeo.coe_mul]
    exact deriv_comp x (f.differentiable (g x)) (g.differentiable x)
  have hS_comp : Dynamics.schwarzian (⇑(f * g)) x =
      Dynamics.schwarzian f (g x) * (deriv g x) ^ 2 + Dynamics.schwarzian g x := by
    rw [SmoothCircleDiffeo.coe_mul]
    exact Dynamics.schwarzian_comp (g.contDiff.contDiffAt.of_le (by simp))
      (f.contDiff.contDiffAt.of_le (by simp)) (f.deriv_ne_zero (g x))
  rw [hd_comp, hS_comp, SmoothCircleDiffeo.mul_apply]
  ring

/-- Orbit of a pure central element `(0, b)` under `coadjointAct`:
`(coadjointAct f ⟨0, b⟩).potential x = b * S(f)(x)`. -/
@[grind =]
theorem coadjointAct_zero_potential (f : SmoothCircleDiffeo) (b x : ℝ) :
    (coadjointAct f ⟨0, b⟩).potential x = b * Dynamics.schwarzian f x := by
  simp

/-- Passive finite coadjoint action `passiveCoadjointAct f w = coadjointAct f⁻¹ w`, satisfying
`u_f(f(θ)) = (f'(θ))⁻² * (u(θ) - b * S(f)(θ))`. -/
noncomputable def passiveCoadjointAct (f : SmoothCircleDiffeo) (w : SmoothVirasoroDual) :
    SmoothVirasoroDual :=
  coadjointAct f⁻¹ w

/-- Explicit evaluation of `passiveCoadjointAct f w` at `f θ`. -/
theorem passiveCoadjointAct_apply_image (f : SmoothCircleDiffeo) (w : SmoothVirasoroDual)
    (θ : ℝ) :
    (passiveCoadjointAct f w).potential (f θ) =
      (w.potential θ - w.central * Dynamics.schwarzian f θ) / (deriv f θ) ^ 2 := by
  simp only [passiveCoadjointAct, coadjointAct_potential_apply, SmoothCircleDiffeo.inv_apply_self]
  have hd_inv : deriv (⇑f⁻¹) (f θ) = (deriv f θ)⁻¹ := by
    rw [f.deriv_inv_apply (f θ), f.inv_apply_self]
  have hS_inv :
      Dynamics.schwarzian (⇑f⁻¹) (f θ) * (deriv f θ) ^ 2 + Dynamics.schwarzian f θ = 0 := by
    have hc := Dynamics.schwarzian_comp (f.contDiff.contDiffAt.of_le (by simp))
      (f⁻¹.contDiff.contDiffAt.of_le (by simp)) (f⁻¹.deriv_ne_zero (f θ))
    have hid : (⇑f⁻¹ ∘ ⇑f) = id := funext f.inv_apply_self
    rw [hid, Dynamics.schwarzian_id] at hc
    exact hc.symm
  have hd_ne : deriv f θ ≠ 0 := f.deriv_ne_zero θ
  have hS_eq : Dynamics.schwarzian (⇑f⁻¹) (f θ) = -Dynamics.schwarzian f θ / (deriv f θ) ^ 2 := by
    field_simp; linarith
  rw [hd_inv, hS_eq]
  field_simp
  ring

/-- Finite diffeomorphism adjoint action on `SmoothVirasoro`:
`ξ_f(f(θ)) = f'(θ) ξ(θ)` and `a_f = a + (1 / 2π) ∫_0^{2π} S(f)(θ) ξ(θ) dθ`. -/
noncomputable def adjointAct (f : SmoothCircleDiffeo) (v : SmoothVirasoro) : SmoothVirasoro where
  vect :=
    { toFun := fun y ↦ deriv f (f⁻¹ y) * v.vect (f⁻¹ y)
      contDiff := ContDiff.mul ((contDiff_deriv_top f.contDiff).comp f⁻¹.contDiff)
        (v.vect.contDiff.comp f⁻¹.contDiff)
      periodic := fun y ↦ by
        simp only [f⁻¹.periodic_shift y, f.periodic_deriv (f⁻¹ y), v.vect.periodic (f⁻¹ y)] }
  central := v.central +
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Dynamics.schwarzian f θ * v.vect θ

@[simp, grind =]
theorem adjointAct_vect_apply_image (f : SmoothCircleDiffeo) (v : SmoothVirasoro) (θ : ℝ) :
    (adjointAct f v).vect (f θ) = deriv f θ * v.vect θ := by
  change deriv f (f⁻¹ (f θ)) * v.vect (f⁻¹ (f θ)) = deriv f θ * v.vect θ
  simp

private lemma periodic_integral_shift (g : ℝ → ℝ) (hg : Continuous g)
    (hper : Periodic g (2 * Real.pi)) (c : ℝ) :
    (∫ y in c..(c + 2 * Real.pi), g y) = ∫ y in (0 : ℝ)..(2 * Real.pi), g y := by
  let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hG : ∀ x, HasDerivAt G (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hdiff : ∀ s, HasDerivAt (fun x ↦ G (x + 2 * Real.pi) - G x) 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ G (x + 2 * Real.pi)) (g (s + 2 * Real.pi)) s :=
      (HasDerivAt.scomp_of_eq s (hG (s + 2 * Real.pi))
        ((hasDerivAt_id' s).add_const (2 * Real.pi)) rfl).congr_deriv (one_smul ℝ _)
    have hsub := h1.sub (hG s)
    rw [hper s, sub_self] at hsub
    exact hsub
  have hconst : G (c + 2 * Real.pi) - G c = G (0 + 2 * Real.pi) - G 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
      (fun s ↦ (hdiff s).deriv) c 0
  have hsplit (a : ℝ) : (∫ y in a..(a + 2 * Real.pi), g y) = G (a + 2 * Real.pi) - G a := by
    dsimp [G]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 a)
      (hg.intervalIntegrable (μ := volume) a (a + 2 * Real.pi))
    linarith
  rw [hsplit c, hconst, ← hsplit 0, zero_add]

private lemma integral_deriv_mul_comp (f : SmoothCircleDiffeo) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv f θ * g (f θ)) =
      ∫ y in f 0..f (2 * Real.pi), g y := by
  let G : ℝ → ℝ := fun y ↦ ∫ t in f 0..y, g t
  have hG : ∀ y, HasDerivAt G (g y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hcomp : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ G (f s)) (deriv f θ * g (f θ)) θ := fun θ _ ↦
    ((hG (f θ)).scomp θ (f.differentiable θ).hasDerivAt).congr_deriv (smul_eq_mul _ _)
  have hint : IntervalIntegrable (fun θ ↦ deriv f θ * g (f θ)) volume 0 (2 * Real.pi) :=
    ((contDiff_deriv_top f.contDiff).continuous.mul (hg.comp f.continuous)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint
  have hG0 : G (f 0) = 0 := by simp [G]
  rw [hftc, hG0, sub_zero]

/-- **Exact finite diffeomorphism invariance of `smoothPairing`**:
`smoothPairing (passiveCoadjointAct f w) (adjointAct f v) = smoothPairing w v`. -/
theorem smoothPairing_passiveCoadjointAct_adjointAct (f : SmoothCircleDiffeo)
    (w : SmoothVirasoroDual) (v : SmoothVirasoro) :
    smoothPairing (passiveCoadjointAct f w) (adjointAct f v) = smoothPairing w v := by
  rw [smoothPairing_def, smoothPairing_def]
  let g : ℝ → ℝ := fun y ↦ (passiveCoadjointAct f w).potential y * (adjointAct f v).vect y
  have hg_cont : Continuous g :=
    (passiveCoadjointAct f w).potential.continuous.mul (adjointAct f v).vect.continuous
  have hg_per : Periodic g (2 * Real.pi) :=
    (passiveCoadjointAct f w).potential.periodic.mul (adjointAct f v).vect.periodic
  have hshift : (∫ y in (0 : ℝ)..(2 * Real.pi), g y) =
      ∫ y in f 0..f (2 * Real.pi), g y := by
    have hf2pi : f (2 * Real.pi) = f 0 + 2 * Real.pi := by simpa using f.periodic_shift 0
    rw [hf2pi]
    exact (periodic_integral_shift g hg_cont hg_per (f 0)).symm
  have hsubst : (∫ y in f 0..f (2 * Real.pi), g y) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv f θ * g (f θ) :=
    (integral_deriv_mul_comp f g hg_cont).symm
  have hint_eval : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv f θ * g (f θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (w.potential θ * v.vect θ - w.central * (Dynamics.schwarzian f θ * v.vect θ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [g, adjointAct_vect_apply_image, passiveCoadjointAct_apply_image]
    have hd_ne : deriv f θ ≠ 0 := f.deriv_ne_zero θ
    field_simp
  have hi1 : IntervalIntegrable (fun θ ↦ w.potential θ * v.vect θ) volume 0 (2 * Real.pi) :=
    (w.potential.continuous.mul v.vect.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ ↦ w.central * (Dynamics.schwarzian f θ * v.vect θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      (f.contDiff_schwarzian.continuous.mul v.vect.continuous)).intervalIntegrable _ _
  have hcent_pass : (passiveCoadjointAct f w).central = w.central := by rfl
  have hcent_adj : (adjointAct f v).central = v.central +
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Dynamics.schwarzian f θ * v.vect θ := by
    rfl
  change (passiveCoadjointAct f w).central * (adjointAct f v).central +
      (1 / (2 * Real.pi)) * (∫ y in (0 : ℝ)..(2 * Real.pi), g y) = _
  rw [hshift, hsubst, hint_eval, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, hcent_pass, hcent_adj]
  ring

/-- Third-order Bol / Virasoro coadjoint differential operator
$(\nabla^{(3)}_{u, q} \xi)(x) = \xi(x) u'(x) + 2 \xi'(x) u(x) + q \xi'''(x)$ mapping weight `-1`
vector fields to weight `+2` quadratic differentials. -/
noncomputable def bolOperator3 (u : ℝ → ℝ) (q : ℝ) (ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ξ x * deriv u x + 2 * deriv ξ x * u x + q * iteratedDeriv 3 ξ x

/-- Definitional formula for `LieAlgebra.Virasoro.bolOperator3`. -/
theorem bolOperator3_def (u : ℝ → ℝ) (q : ℝ) (ξ : ℝ → ℝ) (x : ℝ) :
    bolOperator3 u q ξ x = ξ x * deriv u x + 2 * deriv ξ x * u x + q * iteratedDeriv 3 ξ x := by
  rfl

/-- Infinitesimal coadjoint action `(u, b) ↦ (∇^(3)_{u, b} ξ, 0)` on `SmoothVirasoroDual`. -/
noncomputable def infinitesimalCoadjoint (ξ : SmoothCircleVect) (w : SmoothVirasoroDual) :
    SmoothVirasoroDual where
  potential :=
    { toFun := bolOperator3 w.potential w.central ξ
      contDiff := by
        have hfun : bolOperator3 w.potential w.central ξ = fun x ↦
            ξ x * deriv w.potential x + 2 * deriv ξ x * w.potential x +
              w.central * iteratedDeriv 3 ξ x := funext (bolOperator3_def _ _ _)
        rw [hfun]
        exact ContDiff.add
          (ContDiff.add (ContDiff.mul ξ.contDiff w.potential.contDiff_deriv)
            (ContDiff.mul (ContDiff.mul contDiff_const ξ.contDiff_deriv) w.potential.contDiff))
          (ContDiff.mul contDiff_const (ξ.contDiff_iteratedDeriv 3))
      periodic := fun x ↦ by
        simp only [bolOperator3_def, ξ.periodic x, w.potential.periodic_deriv x,
          ξ.periodic_deriv x, w.potential.periodic x, ξ.periodic_iteratedDeriv 3 x] }
  central := 0

@[simp, grind =]
theorem infinitesimalCoadjoint_potential_apply (ξ : SmoothCircleVect) (w : SmoothVirasoroDual)
    (x : ℝ) :
    (infinitesimalCoadjoint ξ w).potential x = bolOperator3 w.potential w.central ξ x := by rfl

@[simp, grind =]
theorem infinitesimalCoadjoint_central (ξ : SmoothCircleVect) (w : SmoothVirasoroDual) :
    (infinitesimalCoadjoint ξ w).central = 0 := by rfl

/-- **Infinitesimal pairing invariance** between `infinitesimalCoadjoint` and the Gelfand–Fuchs
Virasoro bracket:
`smoothPairing (infinitesimalCoadjoint v₁.vect w) v₂ + smoothPairing w ⁅v₁, v₂⁆ = 0`. -/
theorem smoothPairing_infinitesimalCoadjoint (w : SmoothVirasoroDual) (v₁ v₂ : SmoothVirasoro) :
    smoothPairing (infinitesimalCoadjoint v₁.vect w) v₂ + smoothPairing w ⁅v₁, v₂⁆ = 0 := by
  rcases v₁ with ⟨ξ, a⟩
  rcases v₂ with ⟨η, c⟩
  rw [smoothPairing_def, smoothPairing_def]
  simp only [infinitesimalCoadjoint_central, zero_mul, zero_add,
    infinitesimalCoadjoint_potential_apply, SmoothVirasoro.lie_central, SmoothVirasoro.lie_vect,
    gelfandFuchsCocycle_def]
  have hibp_u : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv w.potential θ * (ξ θ * η θ)) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi), w.potential θ * deriv (fun s ↦ ξ s * η s) θ) :=
    periodic_integral_deriv_mul w.potential.contDiff (ContDiff.mul ξ.contDiff η.contDiff)
      w.potential.periodic (ξ.periodic.mul η.periodic)
  have hd_prod : ∀ θ, deriv (fun s ↦ ξ s * η s) θ = deriv ξ θ * η θ + ξ θ * deriv η θ :=
    fun θ ↦ ((ξ.differentiable θ).hasDerivAt.mul (η.differentiable θ).hasDerivAt).deriv
  have hnoncentral :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ θ * deriv w.potential θ + 2 * deriv ξ θ * w.potential θ) * η θ) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi), w.potential θ * ⁅ξ, η⁆ θ) := by
    have hsplit1 :
        IntervalIntegrable (fun θ ↦ deriv w.potential θ * (ξ θ * η θ)) volume 0 (2 * Real.pi) :=
      (w.potential.contDiff_deriv.continuous.mul
        (ξ.continuous.mul η.continuous)).intervalIntegrable _ _
    have hsplit2 :
        IntervalIntegrable (fun θ ↦ 2 * deriv ξ θ * w.potential θ * η θ) volume 0 (2 * Real.pi) :=
      (((continuous_const.mul ξ.contDiff_deriv.continuous).mul w.potential.continuous).mul
        η.continuous).intervalIntegrable _ _
    have hrew : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ θ * deriv w.potential θ + 2 * deriv ξ θ * w.potential θ) * η θ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv w.potential θ * (ξ θ * η θ)) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * deriv ξ θ * w.potential θ * η θ) := by
      rw [← intervalIntegral.integral_add hsplit1 hsplit2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hibp_u' : -(∫ θ in (0 : ℝ)..(2 * Real.pi), w.potential θ * deriv (fun s ↦ ξ s * η s) θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), -(w.potential θ * (deriv ξ θ * η θ + ξ θ * deriv η θ)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hd_prod θ]
    have hi_neg : IntervalIntegrable
        (fun θ ↦ -(w.potential θ * (deriv ξ θ * η θ + ξ θ * deriv η θ))) volume 0 (2 * Real.pi) :=
      (w.potential.continuous.mul
        ((ξ.contDiff_deriv.continuous.mul η.continuous).add
          (ξ.continuous.mul η.contDiff_deriv.continuous))).neg.intervalIntegrable _ _
    rw [hrew, hibp_u, hibp_u', ← intervalIntegral.integral_add hi_neg hsplit2,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [SmoothCircleVect.lie_apply]
    ring
  have hcentral :
      (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), w.central * iteratedDeriv 3 ξ θ * η θ) =
        -w.central * ((1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ξ θ * iteratedDeriv 3 η θ) := by
    have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi), w.central * iteratedDeriv 3 ξ θ * η θ) =
        w.central * ∫ θ in (0 : ℝ)..(2 * Real.pi), η θ * iteratedDeriv 3 ξ θ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hpull]
    have hsw := gelfandFuchsCocycle_swap ξ η
    rw [gelfandFuchsCocycle_def, gelfandFuchsCocycle_def] at hsw
    linear_combination w.central * hsw
  have hi_bol1 : IntervalIntegrable
      (fun θ ↦ (ξ θ * deriv w.potential θ + 2 * deriv ξ θ * w.potential θ) * η θ)
      volume 0 (2 * Real.pi) :=
    (((ξ.continuous.mul w.potential.contDiff_deriv.continuous).add
      ((continuous_const.mul ξ.contDiff_deriv.continuous).mul w.potential.continuous)).mul
      η.continuous).intervalIntegrable _ _
  have hi_bol2 : IntervalIntegrable
      (fun θ ↦ w.central * iteratedDeriv 3 ξ θ * η θ) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul (ξ.contDiff_iteratedDeriv 3).continuous).mul
      η.continuous).intervalIntegrable _ _
  have hbol_split :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), bolOperator3 w.potential w.central ξ θ * η θ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (ξ θ * deriv w.potential θ + 2 * deriv ξ θ * w.potential θ) * η θ) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), w.central * iteratedDeriv 3 ξ θ * η θ) := by
    rw [← intervalIntegral.integral_add hi_bol1 hi_bol2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [bolOperator3_def]; ring
  rw [hbol_split, mul_add, hnoncentral, hcentral]
  ring

/-- **Kirillov form representation via the third-order Bol operator**:
`smoothPairing w ⁅⟨ξ, 0⟩, ⟨η, 0⟩⁆ = (1 / 4π) ∫_0^{2π} ((∇^(3)_{u,b} η) ξ - (∇^(3)_{u,b} ξ) η) dθ`.
-/
theorem kirillov_eq_skew_bolOperator3 (w : SmoothVirasoroDual) (ξ η : SmoothCircleVect) :
    smoothPairing w ⁅SmoothVirasoro.mk ξ 0, SmoothVirasoro.mk η 0⁆ =
      (1 / (4 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (bolOperator3 w.potential w.central η θ * ξ θ -
          bolOperator3 w.potential w.central ξ θ * η θ) := by
  let vξ : SmoothVirasoro := ⟨ξ, 0⟩
  let vη : SmoothVirasoro := ⟨η, 0⟩
  have h1 := smoothPairing_infinitesimalCoadjoint w vξ vη
  have h2 := smoothPairing_infinitesimalCoadjoint w vη vξ
  have hskew : ⁅vη, vξ⁆ = -⁅vξ, vη⁆ := by rw [← lie_skew]
  have hpair_neg : smoothPairing w (-⁅vξ, vη⁆) = -smoothPairing w ⁅vξ, vη⁆ := by
    rw [smoothPairing_def, smoothPairing_def, SmoothVirasoro.neg_central, SmoothVirasoro.neg_vect]
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), w.potential θ * (-(⁅vξ, vη⁆.vect)) θ) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi), w.potential θ * (⁅vξ, vη⁆.vect) θ) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp; ring
    rw [hcongr]
    ring
  rw [hskew, hpair_neg] at h2
  rw [smoothPairing_def (infinitesimalCoadjoint ξ w) vη] at h1
  rw [smoothPairing_def (infinitesimalCoadjoint η w) vξ] at h2
  simp only [vξ, vη, infinitesimalCoadjoint_central, zero_mul, zero_add,
    infinitesimalCoadjoint_potential_apply] at h1 h2
  have hi1 : IntervalIntegrable (fun θ ↦ bolOperator3 w.potential w.central η θ * ξ θ)
      volume 0 (2 * Real.pi) :=
    ((infinitesimalCoadjoint η w).potential.continuous.mul ξ.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ bolOperator3 w.potential w.central ξ θ * η θ)
      volume 0 (2 * Real.pi) :=
    ((infinitesimalCoadjoint ξ w).potential.continuous.mul η.continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2]
  have h4pi : (1 / (4 * Real.pi) : ℝ) = (1 / 2 : ℝ) * (1 / (2 * Real.pi)) := by ring
  rw [h4pi]
  linarith

private lemma hasDerivAt_deriv_deriv (a : SmoothCircleVect) (y : ℝ) :
    HasDerivAt (deriv (deriv a)) (iteratedDeriv 3 a y) y := by
  have h := ((a.contDiff_iteratedDeriv 2).differentiable (by simp) y).hasDerivAt
  rw [← iteratedDeriv_succ] at h
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

/-- **Coadjoint derivation commutator law** for `infinitesimalCoadjoint` on `SmoothVirasoroDual`:
`infinitesimalCoadjoint ξ (infinitesimalCoadjoint η w) -
 infinitesimalCoadjoint η (infinitesimalCoadjoint ξ w) = infinitesimalCoadjoint ⁅ξ, η⁆ w`. -/
theorem bolOperator3_commutator (ξ η : SmoothCircleVect) (w : SmoothVirasoroDual) (x : ℝ) :
    (infinitesimalCoadjoint ξ (infinitesimalCoadjoint η w)).potential x -
      (infinitesimalCoadjoint η (infinitesimalCoadjoint ξ w)).potential x =
      (infinitesimalCoadjoint ⁅ξ, η⁆ w).potential x := by
  simp only [infinitesimalCoadjoint_potential_apply, infinitesimalCoadjoint_central,
    bolOperator3_def, zero_mul, add_zero]
  have hd_bol (a : SmoothCircleVect) :
      deriv (⇑(infinitesimalCoadjoint a w).potential) x =
      a x * deriv (deriv w.potential) x + 3 * deriv a x * deriv w.potential x +
        2 * deriv (deriv a) x * w.potential x + w.central * deriv (iteratedDeriv 3 a) x := by
    have hcoe : (⇑(infinitesimalCoadjoint a w).potential) = fun y ↦
        a y * deriv w.potential y + 2 * deriv a y * w.potential y +
          w.central * iteratedDeriv 3 a y := funext (infinitesimalCoadjoint_potential_apply a w)
    rw [hcoe]
    have ha1 := (a.differentiable x).hasDerivAt
    have ha2 := (differentiableAt_deriv_top a.contDiff x).hasDerivAt
    have ha4 := ((a.contDiff_iteratedDeriv 3).differentiable (by simp) x).hasDerivAt
    have hu1 := (w.potential.differentiable x).hasDerivAt
    have hu2 := (differentiableAt_deriv_top w.potential.contDiff x).hasDerivAt
    have hsum := ((ha1.mul hu2).add (((ha2.const_mul 2)).mul hu1)).add (ha4.const_mul w.central)
    exact (hsum.congr_deriv (by ring)).deriv
  have hlie3 : iteratedDeriv 3 (⇑⁅ξ, η⁆) x =
      ξ x * deriv (iteratedDeriv 3 η) x + 2 * deriv ξ x * iteratedDeriv 3 η x -
        2 * iteratedDeriv 3 ξ x * deriv η x - deriv (iteratedDeriv 3 ξ) x * η x := by
    have hlie1 : deriv (⇑⁅ξ, η⁆) =
        fun y ↦ ξ y * deriv (deriv η) y - deriv (deriv ξ) y * η y := by
      ext y
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using SmoothCircleVect.deriv_lie_apply ξ η y
    have hlie2 : deriv (deriv (⇑⁅ξ, η⁆)) =
        fun y ↦ ξ y * iteratedDeriv 3 η y + deriv ξ y * deriv (deriv η) y -
          deriv (deriv ξ) y * deriv η y - iteratedDeriv 3 ξ y * η y := by
      ext y
      rw [hlie1]
      exact ((((ξ.differentiable y).hasDerivAt.mul (hasDerivAt_deriv_deriv η y)).sub
        ((hasDerivAt_deriv_deriv ξ y).mul (η.differentiable y).hasDerivAt)).congr_deriv
          (by ring)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hlie2]
    have hξ1 := (ξ.differentiable x).hasDerivAt
    have hη1 := (η.differentiable x).hasDerivAt
    have hξ2 := (differentiableAt_deriv_top ξ.contDiff x).hasDerivAt
    have hη2 := (differentiableAt_deriv_top η.contDiff x).hasDerivAt
    have hξ3 := hasDerivAt_deriv_deriv ξ x
    have hη3 := hasDerivAt_deriv_deriv η x
    have hξ4 := ((ξ.contDiff_iteratedDeriv 3).differentiable (by simp) x).hasDerivAt
    have hη4 := ((η.contDiff_iteratedDeriv 3).differentiable (by simp) x).hasDerivAt
    have htot := (((hξ1.mul hη4).add (hξ2.mul hη3)).sub (hξ3.mul hη2)).sub (hξ4.mul hη1)
    exact (htot.congr_deriv (by ring)).deriv
  rw [hd_bol η, hd_bol ξ, SmoothCircleVect.deriv_lie_apply ξ η x, hlie3]
  simp only [SmoothCircleVect.lie_apply, iteratedDeriv_succ, iteratedDeriv_zero] at *
  ring

/-- Self-evaluation (Korteweg–de Vries nonlinear dispersion form) of `bolOperator3`:
`bolOperator3 u q u x = 3 * u x * deriv u x + q * iteratedDeriv 3 u x`. -/
theorem bolOperator3_self (u : ℝ → ℝ) (q x : ℝ) :
    bolOperator3 u q u x = 3 * u x * deriv u x + q * iteratedDeriv 3 u x := by
  rw [bolOperator3_def]; ring

end LieAlgebra.Virasoro
