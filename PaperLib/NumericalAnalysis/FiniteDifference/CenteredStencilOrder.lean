module

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Centered Finite-Difference Stencils, Parity Superconvergence, and Banach-Space Accuracy Order

This module provides the `(p, k)`-indexed `(2p + 1)`-point centered finite-difference interface
`centeredCenter`, `centeredNodes`, `centeredDiffWeight`, `centeredAccuracyOrder`, and
`centeredStencilDeriv`, factored onto `PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil`,
together with optimal `O(h ^ 2)` non-`isLittleO` sharpness witnesses for three-node stencils.

## References

* Jeremy Chouchoulis, Jochen Schütz, *Jacobian-free implicit MDRK methods for stiff systems of
  ODEs*, arXiv:2302.02882 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial Topology

namespace NumericalAnalysis

/-! ### Centered Stencil Geometry -/

section CenteredGeometry

/-- The central index `p` of a `(2 * p + 1)`-point centered stencil `Fin (2 * p + 1)`. -/
@[expose]
def centeredCenter (p : ℕ) : Fin (2 * p + 1) := symmIntCenter p

/-- Definitional characterization of `NumericalAnalysis.centeredCenter`. -/
theorem centeredCenter_def (p : ℕ) : centeredCenter p = ⟨p, by omega⟩ := rfl

@[simp, grind =]
theorem val_centeredCenter (p : ℕ) : (centeredCenter p : ℕ) = p := rfl

/-- At half-width `0`, the central index of `Fin 1` is `0`. -/
theorem centeredCenter_zero : centeredCenter 0 = 0 := rfl

/-- At half-width `1`, the central index of `Fin 3` is `1`. -/
theorem centeredCenter_one : centeredCenter 1 = 1 := rfl

/-- The central index `centeredCenter p` is fixed under order-reversal `Fin.rev`. -/
@[simp, grind =]
theorem rev_centeredCenter (p : ℕ) : (centeredCenter p).rev = centeredCenter p :=
  rev_symmIntCenter p

/-- The uniform integer-spaced centered stencil nodes `x_j = j - p ∈ {-p, ..., p}` indexed by
`j : Fin (2 * p + 1)`. -/
@[expose]
def centeredNodes (p : ℕ) (j : Fin (2 * p + 1)) : ℝ := symmIntStencil p j

/-- Definitional characterization of `NumericalAnalysis.centeredNodes`. -/
theorem centeredNodes_def (p : ℕ) :
    centeredNodes p = fun j : Fin (2 * p + 1) ↦ (j : ℝ) - (p : ℝ) := rfl

@[simp, grind =]
theorem centeredNodes_apply (p : ℕ) (j : Fin (2 * p + 1)) :
    centeredNodes p j = (j : ℝ) - (p : ℝ) := rfl

/-- The central node `centeredNodes p (centeredCenter p)` lies at the origin `0`. -/
@[grind =]
theorem centeredNodes_center (p : ℕ) : centeredNodes p (centeredCenter p) = 0 :=
  symmIntStencil_center p

/-- Reflection anti-symmetry of the centered stencil: reversing the index negates the node. -/
theorem centeredNodes_rev (p : ℕ) (j : Fin (2 * p + 1)) :
    centeredNodes p j.rev = -centeredNodes p j :=
  symmIntStencil_rev p j

/-- Precomposing `centeredNodes p` with `Fin.revPerm` scales the node vector by `-1`. -/
theorem centeredNodes_comp_revPerm (p : ℕ) :
    centeredNodes p ∘ ⇑Fin.revPerm = (-1 : ℝ) • centeredNodes p :=
  symmIntStencil_comp_revPerm p

/-- The uniform centered stencil `centeredNodes p` is injective for every half-width `p`. -/
theorem centeredNodes_injective (p : ℕ) : Function.Injective (centeredNodes p) :=
  symmIntStencil_injective p

end CenteredGeometry

/-! ### Centered Finite-Difference Weights, Reflection Parity, and Superconvergence -/

section CenteredWeights

/-- The `k`-th order centered finite-difference weight at node `j : Fin (2 * p + 1)`, defined as
the central row entry `(centeredCenter p, j)` of `fornbergDiffMatrix (centeredNodes p) k`. -/
@[expose]
noncomputable def centeredDiffWeight (p k : ℕ) (j : Fin (2 * p + 1)) : ℝ :=
  symmIntDiffWeights ℝ p k j

/-- Definitional characterization of `NumericalAnalysis.centeredDiffWeight`. -/
theorem centeredDiffWeight_def (p k : ℕ) :
    centeredDiffWeight p k =
      fun j : Fin (2 * p + 1) ↦ fornbergDiffMatrix (centeredNodes p) k (centeredCenter p) j :=
  rfl

theorem centeredDiffWeight_apply (p k : ℕ) (j : Fin (2 * p + 1)) :
    centeredDiffWeight p k j = fornbergDiffMatrix (centeredNodes p) k (centeredCenter p) j :=
  rfl

/-- Centered finite-difference weights of derivative order `k > 2 * p` vanish identically. -/
theorem centeredDiffWeight_eq_zero_of_lt {p k : ℕ} (hk : 2 * p < k) (j : Fin (2 * p + 1)) :
    centeredDiffWeight p k j = 0 :=
  symmIntDiffWeights_eq_zero_of_lt hk j

/-- Reflection parity of centered finite-difference weights: reversing the stencil index multiplies
the `k`-th derivative weight by `(-1) ^ k`. -/
theorem centeredDiffWeight_rev (p k : ℕ) (j : Fin (2 * p + 1)) :
    centeredDiffWeight p k j.rev = (-1 : ℝ) ^ k * centeredDiffWeight p k j :=
  symmIntDiffWeights_rev p k j

/-- Zeroth-order centered weights sum to `1`. -/
theorem sum_centeredDiffWeight_zero (p : ℕ) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p 0 j = 1 :=
  sum_symmIntDiffWeights_zero p

/-- Positive-order centered weights sum to `0`. -/
theorem sum_centeredDiffWeight_eq_zero_of_pos {p k : ℕ} (hk : 0 < k) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j = 0 :=
  sum_symmIntDiffWeights_eq_zero_of_pos hk

/-- **Monomial reproduction up to degree `2 * p`**: for every `m ≤ 2 * p`, contracting the `k`-th
centered weights with `(centeredNodes p j) ^ m` yields `k!` when `m = k` and `0` otherwise. -/
theorem sum_centeredDiffWeight_mul_pow {p k m : ℕ} (hm : m ≤ 2 * p) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ m =
      if m = k then (k.factorial : ℝ) else 0 :=
  sum_symmIntDiffWeights_mul_pow hm

/-- **Odd-moment annihilation for even-order derivatives**: when `k` is even and `m` is odd, the
`m`-th discrete moment of `centeredDiffWeight p k` vanishes for every half-width `p`. -/
theorem sum_centeredDiffWeight_mul_pow_eq_zero_of_even_of_odd {p k m : ℕ}
    (hk : Even k) (hm : Odd m) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ m = 0 :=
  sum_symmIntDiffWeights_mul_pow_of_odd_add (hk.add_odd hm)

/-- **Even-`k` parity superconvergence at `m = 2 * p + 1`**: when `k` is even, the `(2 * p + 1)`-th
monomial moment of `centeredDiffWeight p k` vanishes identically beyond degree `2 * p`. -/
theorem sum_centeredDiffWeight_mul_pow_two_mul_add_one {p k : ℕ} (hk : Even k) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ (2 * p + 1) = 0 :=
  sum_symmIntDiffWeights_mul_pow_two_mul_add_one hk

end CenteredWeights

/-! ### Centered Accuracy Order and Unified Monomial Exactness -/

section AccuracyOrder

/-- The formal accuracy order `ω(p, k) = 2 * p - 2 * ((k - 1) / 2)` of the `(2 * p + 1)`-point
centered finite-difference stencil for the `k`-th derivative (`1 ≤ k ≤ 2 * p`). -/
@[expose]
def centeredAccuracyOrder (p k : ℕ) : ℕ := symmIntAccuracyOrder p k

/-- Definitional characterization of `NumericalAnalysis.centeredAccuracyOrder`. -/
theorem centeredAccuracyOrder_def (p k : ℕ) :
    centeredAccuracyOrder p k = 2 * p - 2 * ((k - 1) / 2) := rfl

@[simp, grind =]
theorem centeredAccuracyOrder_apply (p k : ℕ) :
    centeredAccuracyOrder p k = 2 * p - 2 * ((k - 1) / 2) := rfl

/-- The centered accuracy order `centeredAccuracyOrder p k` is always an even natural number. -/
theorem even_centeredAccuracyOrder (p k : ℕ) : Even (centeredAccuracyOrder p k) :=
  even_symmIntAccuracyOrder p k

/-- **Parity formula for `k + centeredAccuracyOrder p k`**. -/
theorem add_centeredAccuracyOrder_eq {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    k + centeredAccuracyOrder p k = if Even k then 2 * p + 2 else 2 * p + 1 :=
  add_symmIntAccuracyOrder_eq hk1 hkp

/-- Half-width formulation of `add_centeredAccuracyOrder_eq` under `(k + 1) / 2 ≤ p`. -/
theorem add_centeredAccuracyOrder_eq_of_div_le {p k : ℕ} (hk1 : 1 ≤ k) (hkp : (k + 1) / 2 ≤ p) :
    k + centeredAccuracyOrder p k = if Even k then 2 * p + 2 else 2 * p + 1 :=
  add_symmIntAccuracyOrder_eq_of_div_le hk1 hkp

/-- Every centered stencil with `1 ≤ k ≤ 2 * p` achieves `2 ≤ centeredAccuracyOrder p k`. -/
theorem two_le_centeredAccuracyOrder {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 ≤ centeredAccuracyOrder p k :=
  two_le_symmIntAccuracyOrder hk1 hkp

/-- Positivity `1 ≤ centeredAccuracyOrder p k` for `1 ≤ k ≤ 2 * p`. -/
theorem one_le_centeredAccuracyOrder {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    1 ≤ centeredAccuracyOrder p k :=
  one_le_symmIntAccuracyOrder hk1 hkp

/-- Positivity `1 ≤ centeredAccuracyOrder p k` under `(k + 1) / 2 ≤ p`. -/
theorem one_le_centeredAccuracyOrder_of_div_le {p k : ℕ} (hk1 : 1 ≤ k) (hkp : (k + 1) / 2 ≤ p) :
    1 ≤ centeredAccuracyOrder p k :=
  one_le_symmIntAccuracyOrder_of_div_le hk1 hkp

/-- Lower bound `2 * p + 1 ≤ k + centeredAccuracyOrder p k` for `1 ≤ k ≤ 2 * p`. -/
theorem two_mul_add_one_le_add_centeredAccuracyOrder {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 * p + 1 ≤ k + centeredAccuracyOrder p k :=
  two_mul_add_one_le_add_symmIntAccuracyOrder hk1 hkp

/-- Subtracted lower bound `2 * p + 1 - k ≤ centeredAccuracyOrder p k` for `1 ≤ k ≤ 2 * p`. -/
theorem two_mul_add_one_sub_le_centeredAccuracyOrder {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 * p + 1 - k ≤ centeredAccuracyOrder p k :=
  two_mul_add_one_sub_le_symmIntAccuracyOrder hk1 hkp

/-- Shifted regularity bound `2 * p + 2 ≤ (k + 1) + centeredAccuracyOrder p k` for
`1 ≤ k ≤ 2 * p`. -/
theorem two_mul_add_two_le_add_one_add_centeredAccuracyOrder {p k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 * p + 2 ≤ (k + 1) + centeredAccuracyOrder p k :=
  two_mul_add_two_le_add_one_add_symmIntAccuracyOrder hk1 hkp

/-- Subtracted shifted regularity bound `2 * p + 2 - k ≤ 1 + centeredAccuracyOrder p k` for
`1 ≤ k ≤ 2 * p`. -/
theorem two_mul_add_two_sub_le_add_one_centeredAccuracyOrder {p k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) :
    2 * p + 2 - k ≤ 1 + centeredAccuracyOrder p k :=
  two_mul_add_two_sub_le_add_one_symmIntAccuracyOrder hk1 hkp

/-- **Unified monomial exactness below `k + centeredAccuracyOrder p k`**. -/
theorem sum_centeredDiffWeight_mul_pow_of_lt {p k m : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p)
    (hm : m < k + centeredAccuracyOrder p k) :
    ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * (centeredNodes p j) ^ m =
      if m = k then (k.factorial : ℝ) else 0 :=
  sum_symmIntDiffWeights_mul_pow_of_lt hk1 hkp hm

end AccuracyOrder

/-! ### Scaled Centered Finite-Difference Operator on Real Modules -/

section AlgebraicOperator

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The step-scaled `k`-th order `(2 * p + 1)`-point centered finite-difference operator acting on
a vector of stencil values `v : Fin (2 * p + 1) → E` at grid spacing `h : ℝ`. -/
@[expose]
noncomputable def centeredStencilDeriv (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) : E :=
  symmIntStencilOp p k h v

/-- Definitional characterization of `NumericalAnalysis.centeredStencilDeriv`. -/
theorem centeredStencilDeriv_def (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h v =
      (h ^ k)⁻¹ • ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j := by
  rw [centeredStencilDeriv, symmIntStencilOp_apply, zpow_neg, zpow_natCast]
  rfl

@[simp, grind =]
theorem centeredStencilDeriv_apply (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h v =
      (h ^ k)⁻¹ • ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • v j :=
  centeredStencilDeriv_def p k h v

/-- Applying `centeredStencilDeriv` to the zero stencil vector returns `0`. -/
theorem centeredStencilDeriv_zero_vec (p k : ℕ) (h : ℝ) :
    centeredStencilDeriv p k h (0 : Fin (2 * p + 1) → E) = 0 :=
  symmIntStencilOpOn_zero_vec p k h

/-- At zero step `h = 0`, every positive-order centered stencil operator evaluates to `0`. -/
theorem centeredStencilDeriv_zero_step (p : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (2 * p + 1) → E) : centeredStencilDeriv p k 0 v = 0 :=
  symmIntStencilOpOn_zero_step p hk v

/-- Additivity of `centeredStencilDeriv` in the stencil vector. -/
theorem centeredStencilDeriv_add (p k : ℕ) (h : ℝ) (u v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (u + v) =
      centeredStencilDeriv p k h u + centeredStencilDeriv p k h v :=
  symmIntStencilOpOn_add p k h u v

/-- Negation invariance of `centeredStencilDeriv` in the stencil vector. -/
theorem centeredStencilDeriv_neg (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (-v) = -centeredStencilDeriv p k h v :=
  symmIntStencilOpOn_neg p k h v

/-- Subtraction linearity of `centeredStencilDeriv` in the stencil vector. -/
theorem centeredStencilDeriv_sub (p k : ℕ) (h : ℝ) (u v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (u - v) =
      centeredStencilDeriv p k h u - centeredStencilDeriv p k h v :=
  symmIntStencilOpOn_sub p k h u v

/-- Real scalar homogeneity of `centeredStencilDeriv` in the stencil vector. -/
theorem centeredStencilDeriv_smul (p k : ℕ) (h c : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (c • v) = c • centeredStencilDeriv p k h v :=
  symmIntStencilOpOn_smul p k h c v

/-- Finite-sum linearity of `centeredStencilDeriv` over an arbitrary index finset. -/
theorem centeredStencilDeriv_sum {ι : Type*} (s : Finset ι) (p k : ℕ) (h : ℝ)
    (f : ι → Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k h (fun j ↦ ∑ i ∈ s, f i j) =
      ∑ i ∈ s, centeredStencilDeriv p k h (f i) :=
  symmIntStencilOpOn_sum s p k h f

/-- Evaluating `centeredStencilDeriv` on a scalar profile tensored with `e : E`. -/
theorem centeredStencilDeriv_smul_const (p k : ℕ) (h : ℝ) (u : Fin (2 * p + 1) → ℝ) (e : E) :
    centeredStencilDeriv p k h (fun j ↦ u j • e) =
      ((h ^ k)⁻¹ * ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j * u j) • e := by
  rw [centeredStencilDeriv, symmIntStencilOp, symmIntStencilOpOn_smul_const, zpow_neg, zpow_natCast]
  rfl

/-- Bundled `ℝ`-linear map version of `NumericalAnalysis.centeredStencilDeriv`. -/
@[expose]
noncomputable def centeredStencilDerivLinearMap (p k : ℕ) (h : ℝ) :
    (Fin (2 * p + 1) → E) →ₗ[ℝ] E where
  toFun := centeredStencilDeriv p k h
  map_add' := centeredStencilDeriv_add p k h
  map_smul' c v := by rw [RingHom.id_apply]; exact centeredStencilDeriv_smul p k h c v

/-- Definitional characterization of `NumericalAnalysis.centeredStencilDerivLinearMap`. -/
theorem centeredStencilDerivLinearMap_def (p k : ℕ) (h : ℝ) :
    (centeredStencilDerivLinearMap p k h : (Fin (2 * p + 1) → E) →ₗ[ℝ] E) =
      { toFun := centeredStencilDeriv p k h
        map_add' := centeredStencilDeriv_add p k h
        map_smul' := fun c v ↦ by
          rw [RingHom.id_apply]; exact centeredStencilDeriv_smul p k h c v } :=
  rfl

@[simp, grind =]
theorem centeredStencilDerivLinearMap_apply (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDerivLinearMap p k h v = centeredStencilDeriv p k h v :=
  rfl

/-- Every `ℝ`-linear map `L : E →ₗ[ℝ] F` commutes with `centeredStencilDeriv`. -/
theorem linearMap_centeredStencilDeriv (L : E →ₗ[ℝ] F) (p k : ℕ) (h : ℝ)
    (v : Fin (2 * p + 1) → E) :
    L (centeredStencilDeriv p k h v) = centeredStencilDeriv p k h (fun j ↦ L (v j)) :=
  linearMap_symmIntStencilOpOn L p k h v

/-- Every continuous `ℝ`-linear map `L : E →L[ℝ] F` commutes with `centeredStencilDeriv`. -/
theorem continuousLinearMap_centeredStencilDeriv [TopologicalSpace E] [TopologicalSpace F]
    (L : E →L[ℝ] F) (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    L (centeredStencilDeriv p k h v) = centeredStencilDeriv p k h (fun j ↦ L (v j)) :=
  continuousLinearMap_symmIntStencilOp L p k h v

/-- High-order vanishing: for `2 * p < k`, `centeredStencilDeriv p k h` vanishes identically. -/
theorem centeredStencilDeriv_eq_zero_of_lt {p k : ℕ} (hk : 2 * p < k) (h : ℝ)
    (v : Fin (2 * p + 1) → E) : centeredStencilDeriv p k h v = 0 :=
  symmIntStencilOpOn_eq_zero_of_lt hk h v

/-- **Step-reflection invariance**: negating `h ↦ -h` while reversing `j ↦ v j.rev` leaves
`centeredStencilDeriv p k` unchanged. -/
theorem centeredStencilDeriv_neg_step (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    centeredStencilDeriv p k (-h) (fun j ↦ v j.rev) = centeredStencilDeriv p k h v :=
  symmIntStencilOpOn_neg_step p k h v

/-- **Algebraic polynomial exactness on `E`-valued polynomials**. -/
theorem centeredStencilDeriv_sum_pow_smul {p k d : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p)
    (hd : d < k + centeredAccuracyOrder p k) {h : ℝ} (hh : h ≠ 0) (t₀ : ℝ) (c : ℕ → E) :
    centeredStencilDeriv p k h
        (fun j ↦ ∑ m ∈ Finset.range (d + 1),
          ((t₀ + centeredNodes p j * h) - t₀) ^ m • c m) =
      if k ≤ d then (k.factorial : ℝ) • c k else 0 :=
  symmIntStencilOpOn_sum_pow_smul hk1 hkp hd hh t₀ c

end AlgebraicOperator

/-! ### Banach-Space Norm Bound, Analytic Polynomial Exactness, and Taylor Accuracy -/

section BanachAccuracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Operator norm bound for `centeredStencilDeriv p k h`. -/
theorem norm_centeredStencilDeriv_le (p k : ℕ) (h : ℝ) (v : Fin (2 * p + 1) → E) :
    ‖centeredStencilDeriv p k h v‖ ≤
      |h|⁻¹ ^ k * ∑ j : Fin (2 * p + 1), |centeredDiffWeight p k j| * ‖v j‖ :=
  norm_symmIntStencilOp_le p k h v

/-- **Analytic polynomial exactness on `E`-valued polynomials**. -/
theorem centeredStencilDeriv_eq_iteratedDeriv_sum_pow_smul {p k d : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) (hd : d < k + centeredAccuracyOrder p k)
    {h : ℝ} (hh : h ≠ 0) (t₀ : ℝ) (c : ℕ → E) :
    centeredStencilDeriv p k h
        (fun j ↦ ∑ m ∈ Finset.range (d + 1),
          ((t₀ + centeredNodes p j * h) - t₀) ^ m • c m) =
      iteratedDeriv k (fun t : ℝ ↦ ∑ m ∈ Finset.range (d + 1), (t - t₀) ^ m • c m) t₀ :=
  symmIntStencilOp_eq_iteratedDeriv_sum_pow_smul hk1 hkp hd hh t₀ c

/-- **Peano asymptotic truncation-error expansion for centered stencils on Banach spaces**. -/
theorem centeredStencilDeriv_sub_iteratedDeriv_sub_leading_isLittleO
    {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + centeredAccuracyOrder p k : ℕ) y t₀) :
    (fun h : ℝ ↦
      centeredStencilDeriv p k h (fun j ↦ y (t₀ + centeredNodes p j * h)) -
        iteratedDeriv k y t₀ -
        h ^ centeredAccuracyOrder p k •
          ((((k + centeredAccuracyOrder p k).factorial : ℝ)⁻¹ *
              ∑ j : Fin (2 * p + 1),
                centeredDiffWeight p k j *
                  (centeredNodes p j) ^ (k + centeredAccuracyOrder p k)) •
            iteratedDeriv (k + centeredAccuracyOrder p k) y t₀))
      =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ centeredAccuracyOrder p k := by
  simpa only [centeredStencilDeriv, centeredNodes, centeredDiffWeight, centeredAccuracyOrder,
    symmIntErrorCoeff] using symmIntStencilOp_sub_iteratedDeriv_sub_leading_isLittleO hk1 hkp hy

/-- **Carrillo–Parés / Zorío–Baeza–Mulet Banach-space accuracy theorem**. -/
theorem centeredStencilDeriv_sub_iteratedDeriv_isBigO
    {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ 2 * p) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + centeredAccuracyOrder p k : ℕ) y t₀) :
    (fun h : ℝ ↦
      centeredStencilDeriv p k h (fun j ↦ y (t₀ + centeredNodes p j * h)) -
        iteratedDeriv k y t₀)
      =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ centeredAccuracyOrder p k :=
  symmIntStencilOp_sub_iteratedDeriv_isBigO hk1 hkp hy

/-- Half-width formulation of `centeredStencilDeriv_sub_iteratedDeriv_isBigO`. -/
theorem centeredStencilDeriv_sub_iteratedDeriv_isBigO_of_div_le
    {p k : ℕ} (hk1 : 1 ≤ k) (hkp : (k + 1) / 2 ≤ p) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + centeredAccuracyOrder p k : ℕ) y t₀) :
    (fun h : ℝ ↦
      centeredStencilDeriv p k h (fun j ↦ y (t₀ + centeredNodes p j * h)) -
        iteratedDeriv k y t₀)
      =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ centeredAccuracyOrder p k :=
  centeredStencilDeriv_sub_iteratedDeriv_isBigO hk1 (by omega) hy

end BanachAccuracy

/-! ### Three-Node Closed Forms and Sharpness Witnesses -/

section ThreeNodeClosedFormsAndSharpness

/-- Explicit weight `centeredDiffWeight 1 1 0 = -1 / 2` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_one_zero : centeredDiffWeight 1 1 0 = -1 / 2 := by
  change symmIntDiffWeights ℝ 1 1 0 = -1 / 2
  rw [symmIntDiffWeights_one_one (K := ℝ) 0]; norm_num

/-- Explicit weight `centeredDiffWeight 1 1 1 = 0` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_one_one : centeredDiffWeight 1 1 1 = 0 := by
  change symmIntDiffWeights ℝ 1 1 1 = 0
  rw [symmIntDiffWeights_one_one (K := ℝ) 1]; rfl

/-- Explicit weight `centeredDiffWeight 1 1 2 = 1 / 2` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_one_two : centeredDiffWeight 1 1 2 = 1 / 2 := by
  change symmIntDiffWeights ℝ 1 1 2 = 1 / 2
  rw [symmIntDiffWeights_one_one (K := ℝ) 2]; rfl

/-- Explicit weight `centeredDiffWeight 1 2 0 = 1` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_two_zero : centeredDiffWeight 1 2 0 = 1 := by
  change symmIntDiffWeights ℝ 1 2 0 = 1
  rw [symmIntDiffWeights_one_two (K := ℝ) 0]; rfl

/-- Explicit weight `centeredDiffWeight 1 2 1 = -2` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_two_one : centeredDiffWeight 1 2 1 = -2 := by
  change symmIntDiffWeights ℝ 1 2 1 = -2
  rw [symmIntDiffWeights_one_two (K := ℝ) 1]; rfl

/-- Explicit weight `centeredDiffWeight 1 2 2 = 1` on the three-node centered stencil. -/
theorem centeredDiffWeight_one_two_two : centeredDiffWeight 1 2 2 = 1 := by
  change symmIntDiffWeights ℝ 1 2 2 = 1
  rw [symmIntDiffWeights_one_two (K := ℝ) 2]; rfl

/-- **Three-node first-derivative closed form**: `(2 * h)⁻¹ • (v 2 - v 0)`. -/
theorem centeredStencilDeriv_one_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (v : Fin 3 → E) :
    centeredStencilDeriv 1 1 h v = (2 * h)⁻¹ • (v 2 - v 0) :=
  symmIntStencilOpOn_one_one h v

/-- **Three-node second-derivative closed form**: `(h ^ 2)⁻¹ • (v 2 - 2 • v 1 + v 0)`. -/
theorem centeredStencilDeriv_one_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (v : Fin 3 → E) :
    centeredStencilDeriv 1 2 h v = (h ^ 2)⁻¹ • (v 2 - (2 : ℝ) • v 1 + v 0) :=
  symmIntStencilOpOn_one_two h v

/-- **Cubic sharpness witness for `p = 1, k = 1`**. -/
theorem centeredStencilDeriv_one_one_cubic_sub_iteratedDeriv (h : ℝ) :
    centeredStencilDeriv 1 1 h (fun j ↦ (centeredNodes 1 j * h) ^ 3) -
      iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) 0 = h ^ 2 := by
  have hderiv : iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) 0 = 0 := by
    rw [iteratedDeriv_one, deriv_pow_field]; norm_num
  rw [hderiv, sub_zero, centeredStencilDeriv_one_one]
  simp only [centeredNodes_apply, Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, smul_eq_mul]
  rcases eq_or_ne h 0 with rfl | hh
  · norm_num
  · field_simp [hh]; ring

/-- **Order sharpness for `p = 1, k = 1`**: truncation error is not `o(h ^ 2)` on `𝓝[≠] 0`. -/
theorem not_centeredStencilDeriv_one_one_cubic_isLittleO :
    ¬ ((fun h : ℝ ↦
        centeredStencilDeriv 1 1 h (fun j ↦ (centeredNodes 1 j * h) ^ 3) -
          iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) 0)
        =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2) := by
  simpa only [centeredStencilDeriv_one_one_cubic_sub_iteratedDeriv] using not_pow_isLittleO_self 2

/-- **Quartic sharpness witness for `p = 1, k = 2`**. -/
theorem centeredStencilDeriv_one_two_quartic_sub_iteratedDeriv (h : ℝ) :
    centeredStencilDeriv 1 2 h (fun j ↦ (centeredNodes 1 j * h) ^ 4) -
      iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) 0 = 2 * h ^ 2 := by
  have hderiv : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) 0 = 0 := by
    rw [show (fun t : ℝ ↦ t ^ 4) = fun t ↦ (Polynomial.X ^ 4 : ℝ[X]).eval t by ext t; simp,
      iteratedDeriv_polynomial_eval]
    simp [Function.iterate_succ_apply]
  rw [hderiv, sub_zero, centeredStencilDeriv_one_two]
  simp only [centeredNodes_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
  rcases eq_or_ne h 0 with rfl | hh
  · norm_num
  · field_simp [hh]; ring

/-- **Order sharpness for `p = 1, k = 2`**: truncation error is not `o(h ^ 2)` on `𝓝[≠] 0`. -/
theorem not_centeredStencilDeriv_one_two_quartic_isLittleO :
    ¬ ((fun h : ℝ ↦
        centeredStencilDeriv 1 2 h (fun j ↦ (centeredNodes 1 j * h) ^ 4) -
          iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) 0)
        =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2) := by
  intro ho
  simp only [centeredStencilDeriv_one_two_quartic_sub_iteratedDeriv] at ho
  have ho' : (fun h : ℝ ↦ h ^ 2) =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2 := by
    refine (ho.const_smul_left (2⁻¹ : ℝ)).congr' ?_ Filter.EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun h ↦ by simp [Pi.smul_apply, smul_eq_mul]
  exact not_pow_isLittleO_self 2 ho'

end ThreeNodeClosedFormsAndSharpness

end NumericalAnalysis
