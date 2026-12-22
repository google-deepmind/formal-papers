module

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Order Centered Finite-Difference Operators and Conservation Form

This module provides the `(p, q)`-indexed centered finite-difference operator interface
`centeredDiffStencil`, `centeredFieldDiffWeights`, `centeredFunDiffOp`, and `centeredErrorCoeff`
factored onto `PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil`, together with the
conservative numerical flux-difference representation for `p = 1`:

1. **Centered uniform stencils and field-polymorphic Fornberg weights**: `centeredDiffStencil`,
   `centeredFieldDiffWeights`, injectivity, parity reflection symmetry, zero row sum, odd-parity
   moment cancellation, and exact monomial/polynomial moments up to degree `< p + 2q`.
2. **Function-valued centered difference operator and Taylor asymptotics**: `centeredFunDiffOp`,
   linearity and shift invariance, arbitrary-order polynomial exactness, and the sharp
   $\mathcal{O}(h^{2q+2})$ Taylor expansion (`centeredFunDiffOp_taylor_isBigO`) with explicit
   leading error coefficient `centeredErrorCoeff`.
3. **Conservative flux-difference form for $p = 1$**: `centeredNumFlux`, telescoping flux-difference
   factorization (`centeredDiffStencil_one_eq_flux_diff`, `centeredFunDiffOp_one_eq_flux_diff`),
   and constant-state flux consistency (`centeredNumFlux_const`).
4. **Closed-form low-order formulas and sharpness witnesses**: `centeredFunDiffOp_one_one`,
   `centeredFunDiffOp_two_one`, `centeredNumFlux_one`, `centeredErrorCoeff_one_one`,
   `centeredErrorCoeff_two_one`, `centeredFunDiffOp_one_one_cubic_error`, and
   `centeredFunDiffOp_two_one_quartic_error`.

## References

* Antonio Baeza, Pep Mulet, David Zorío, *High Order in Space and Time Schemes Through an
  Approximate Lax-Wendroff Procedure*, arXiv:2502.07798 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped Asymptotics Matrix Polynomial Topology

namespace NumericalAnalysis

/-! ### 1. Centered Uniform Stencils and Fornberg Weights -/

section StencilAndWeights

/-- The symmetric `(2 * centeredHalfWidth p q + 1)`-node centered stencil
`{-r, ..., 0, ..., r}` in a ring `K`, where `r = centeredHalfWidth p q`. -/
@[expose]
def centeredDiffStencil (K : Type*) [Ring K] (p q : ℕ) :
    Fin (2 * centeredHalfWidth p q + 1) → K :=
  symmIntStencilRing K (centeredHalfWidth p q)

/-- Definitional characterization of `NumericalAnalysis.centeredDiffStencil`. -/
theorem centeredDiffStencil_def (K : Type*) [Ring K] (p q : ℕ) :
    centeredDiffStencil K p q = fun j ↦ (j.val : K) - (centeredHalfWidth p q : K) :=
  rfl

@[simp, grind =]
theorem centeredDiffStencil_apply (K : Type*) [Ring K] (p q : ℕ)
    (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredDiffStencil K p q j = (j.val : K) - (centeredHalfWidth p q : K) :=
  rfl

/-- The center node of `centeredDiffStencil K p q` equals `0`. -/
@[grind =]
theorem centeredDiffStencil_center (K : Type*) [Ring K] (p q : ℕ) :
    centeredDiffStencil K p q ⟨centeredHalfWidth p q, by omega⟩ = 0 :=
  symmIntStencilRing_center K (centeredHalfWidth p q)

/-- Reflection symmetry of the centered stencil under index reversal `Fin.rev`. -/
theorem centeredDiffStencil_rev (K : Type*) [Ring K] (p q : ℕ)
    (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredDiffStencil K p q (Fin.rev j) = -centeredDiffStencil K p q j :=
  symmIntStencilRing_rev K (centeredHalfWidth p q) j

/-- Injectivity of `centeredDiffStencil K p q` over any characteristic-zero ring `K`. -/
theorem centeredDiffStencil_injective {K : Type*} [Ring K] [CharZero K] (p q : ℕ) :
    Function.Injective (centeredDiffStencil K p q) :=
  symmIntStencilRing_injective (centeredHalfWidth p q)

/-- The Fornberg finite-difference weights for the centered `(p, q)` stencil, given by the center
row `⟨centeredHalfWidth p q, _⟩` of `fornbergDiffMatrix (centeredDiffStencil K p q) p`. -/
@[expose]
noncomputable def centeredFieldDiffWeights (K : Type*) [Field K] (p q : ℕ) :
    Fin (2 * centeredHalfWidth p q + 1) → K :=
  symmIntDiffWeights K (centeredHalfWidth p q) p

/-- Definitional characterization of `NumericalAnalysis.centeredFieldDiffWeights`. -/
theorem centeredFieldDiffWeights_def (K : Type*) [Field K] (p q : ℕ) :
    centeredFieldDiffWeights K p q =
      fun j ↦ fornbergDiffMatrix (centeredDiffStencil K p q) p
        ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))⟩ j :=
  rfl

@[simp, grind =]
theorem centeredFieldDiffWeights_apply (K : Type*) [Field K] (p q : ℕ)
    (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredFieldDiffWeights K p q j =
      fornbergDiffMatrix (centeredDiffStencil K p q) p
        ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))⟩ j :=
  rfl

/-- Parity reflection symmetry of centered difference weights under index reversal:
`centeredFieldDiffWeights K p q (Fin.rev j) = (-1)^p * centeredFieldDiffWeights K p q j`. -/
theorem centeredFieldDiffWeights_rev {K : Type*} [Field K] [CharZero K] (p q : ℕ)
    (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredFieldDiffWeights K p q (Fin.rev j) =
      (-1 : K) ^ p * centeredFieldDiffWeights K p q j :=
  symmIntDiffWeights_rev (centeredHalfWidth p q) p j

/-- For every `p ≥ 1`, the centered difference weights sum to zero. -/
theorem centeredFieldDiffWeights_sum_zero {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1), centeredFieldDiffWeights K p q j = 0 :=
  sum_symmIntDiffWeights_eq_zero_of_pos (Nat.pos_of_ne_zero (by omega))

/-- Parity cancellation of centered monomial moments: whenever `p + m` is odd, the `m`-th moment
of `centeredFieldDiffWeights K p q` vanishes identically. -/
theorem centeredFieldDiffWeights_sum_pow_parity {K : Type*} [Field K] [CharZero K]
    (p q m : ℕ) (hpm : Odd (p + m)) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m = 0 :=
  sum_symmIntDiffWeights_mul_pow_of_odd_add hpm

/-- Exact monomial moment identity for `centeredFieldDiffWeights`: for `1 ≤ p`, `1 ≤ q`, and
`m < p + 2 * q`, the `m`-th moment equals `p!` if `m = p` and `0` otherwise. -/
theorem centeredFieldDiffWeights_sum_pow_eq {K : Type*} [Field K] [CharZero K]
    {p q : ℕ} (hp : 1 ≤ p) (_hq : 1 ≤ q) {m : ℕ} (hm : m < p + 2 * q) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredFieldDiffWeights K p q j * centeredDiffStencil K p q j ^ m =
      if m = p then (p.factorial : K) else 0 :=
  sum_symmIntDiffWeights_mul_pow_of_lt hp (le_two_mul_centeredHalfWidth hp ‹1 ≤ q›)
    (by rwa [symmIntAccuracyOrder_centeredHalfWidth])

/-- Exact polynomial differentiation on the centered stencil: for `1 ≤ p`, `1 ≤ q`, and any
`P : K[X]` with `P.degree < p + 2 * q`, `centeredFieldDiffWeights K p q` computes `(∂^p P)(0)`. -/
theorem centeredFieldDiffWeights_sum_eval {K : Type*} [Field K] [CharZero K]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (P : K[X]) (hP : P.degree < p + 2 * q) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredFieldDiffWeights K p q j * P.eval (centeredDiffStencil K p q j) =
      (Polynomial.derivative^[p] P).eval 0 :=
  sum_symmIntDiffWeights_eval hp (le_two_mul_centeredHalfWidth hp hq) P
    (by rwa [symmIntAccuracyOrder_centeredHalfWidth])

end StencilAndWeights

/-! ### 2. Arbitrary-Order Centered Finite-Difference Operator -/

section CenteredOperatorAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The arbitrary-order centered finite-difference operator $\Delta_h^{p, q}$ approximating the
`p`-th derivative of `u : ℝ → E` at `a : ℝ` to formal order `2 * q` on uniform step `h : ℝ`. -/
@[expose]
noncomputable def centeredFunDiffOp (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) : E :=
  symmIntStencilOp (centeredHalfWidth p q) p h
    (fun j ↦ u (a + symmIntStencil (centeredHalfWidth p q) j * h))

/-- Definitional characterization of `NumericalAnalysis.centeredFunDiffOp`. -/
theorem centeredFunDiffOp_def (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h u a =
      h ^ (-(p : ℤ)) • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredFieldDiffWeights ℝ p q j • u (a + centeredDiffStencil ℝ p q j * h) :=
  rfl

/-- Additivity of `centeredFunDiffOp` in the function argument. -/
@[simp]
theorem centeredFunDiffOp_add (p q : ℕ) (h : ℝ) (u v : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ u x + v x) a =
      centeredFunDiffOp p q h u a + centeredFunDiffOp p q h v a := by
  simp only [centeredFunDiffOp, symmIntStencilOp, symmIntStencilOpOn_apply, smul_add,
    Finset.sum_add_distrib]

/-- Negation covariance of `centeredFunDiffOp` in the function argument. -/
@[simp]
theorem centeredFunDiffOp_neg (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ -u x) a = -centeredFunDiffOp p q h u a := by
  simp only [centeredFunDiffOp, symmIntStencilOp, symmIntStencilOpOn_apply, smul_neg,
    Finset.sum_neg_distrib]

/-- Subtractivity of `centeredFunDiffOp` in the function argument. -/
@[simp]
theorem centeredFunDiffOp_sub (p q : ℕ) (h : ℝ) (u v : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ u x - v x) a =
      centeredFunDiffOp p q h u a - centeredFunDiffOp p q h v a := by
  simp only [centeredFunDiffOp, symmIntStencilOp, symmIntStencilOpOn_apply, smul_sub,
    Finset.sum_sub_distrib]

/-- Real scalar homogeneity of `centeredFunDiffOp` in the function argument. -/
@[simp]
theorem centeredFunDiffOp_smul (p q : ℕ) (h c : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ c • u x) a = c • centeredFunDiffOp p q h u a := by
  simp only [centeredFunDiffOp, symmIntStencilOp, symmIntStencilOpOn_apply, smul_comm _ c,
    ← Finset.smul_sum]

/-- Constant functions are annihilated by `centeredFunDiffOp p q h` for every `p ≥ 1`. -/
theorem centeredFunDiffOp_const {p : ℕ} (hp : 1 ≤ p) (q : ℕ) (h : ℝ) (c : E) (a : ℝ) :
    centeredFunDiffOp p q h (fun _ ↦ c) a = 0 := by
  rw [centeredFunDiffOp, ← centeredDiffOp_gridSample_eq_symmIntStencilOp p q h (fun _ ↦ c) a]
  exact centeredDiffOp_gridSample_const hp q h c a

/-- Translation commutation of `centeredFunDiffOp`: shifting `u` by `b` shifts the evaluation point
`a` by `b`. -/
theorem centeredFunDiffOp_shift (p q : ℕ) (h : ℝ) (u : ℝ → E) (b a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ u (x + b)) a = centeredFunDiffOp p q h u (a + b) := by
  simp only [centeredFunDiffOp, add_right_comm]

/-- Step-sign invariance of `centeredFunDiffOp`: negating the grid step `h` leaves
`centeredFunDiffOp p q h u a` unchanged. -/
theorem centeredFunDiffOp_neg_step (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp p q (-h) u a = centeredFunDiffOp p q h u a := by
  rw [centeredFunDiffOp, ← centeredDiffOp_gridSample_eq_symmIntStencilOp,
    centeredDiffOp_gridSample_neg_step, centeredDiffOp_gridSample_eq_symmIntStencilOp]
  rfl

end CenteredOperatorAlgebra

/-! ### 3. Polynomial Exactness and Arbitrary-Order Taylor Expansion -/

section PolynomialExactnessAndTaylor

/-- Leading error coefficient $\alpha^{p, q}$ in the $\mathcal{O}(h^{2q})$ Taylor expansion of
$\Delta_h^{p, q}$. -/
@[expose]
noncomputable def centeredErrorCoeff (p q : ℕ) : ℝ :=
  symmIntErrorCoeff (centeredHalfWidth p q) p

/-- Definitional characterization of `NumericalAnalysis.centeredErrorCoeff`. -/
theorem centeredErrorCoeff_def (p q : ℕ) :
    centeredErrorCoeff p q =
      (((p + 2 * q).factorial : ℝ))⁻¹ * ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredFieldDiffWeights ℝ p q j * centeredDiffStencil ℝ p q j ^ (p + 2 * q) := by
  rw [centeredErrorCoeff, symmIntErrorCoeff_def, symmIntAccuracyOrder_centeredHalfWidth]
  rfl

/-- **Polynomial exactness of `centeredFunDiffOp`**: for `1 ≤ p`, `1 ≤ q`, `h ≠ 0`, and any
polynomial `P : Polynomial ℝ` with `P.degree < p + 2 * q`,
`centeredFunDiffOp p q h (fun x ↦ P.eval x) a` equals `(Polynomial.derivative^[p] P).eval a`. -/
theorem centeredFunDiffOp_poly_exact {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.degree < p + 2 * q) (a : ℝ) :
    centeredFunDiffOp p q h (fun x ↦ P.eval x) a = (Polynomial.derivative^[p] P).eval a := by
  rw [centeredFunDiffOp,
    ← centeredDiffOp_gridSample_eq_symmIntStencilOp p q h (fun t ↦ P.eval t) a]
  exact centeredDiffOp_gridSample_polynomial hp hq hP a hh

/-- **Arbitrary-order Taylor expansion of `centeredFunDiffOp`**: for `1 ≤ p`, `1 ≤ q`, and
`u : ℝ → E` of class `ContDiff ℝ (p + 2 * q + 2) u` into a normed real vector space `E`,
`centeredFunDiffOp p q h u a = iteratedDeriv p u a +`
`(centeredErrorCoeff p q * h^(2*q)) • iteratedDeriv (p + 2*q) u a + O(h^(2*q + 2))`
as `h → 0` with `h ≠ 0`. -/
theorem centeredFunDiffOp_taylor_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {u : ℝ → E}
    (hu : ContDiff ℝ (p + 2 * q + 2) u) (a : ℝ) :
    (fun h : ℝ ↦ centeredFunDiffOp p q h u a -
      (iteratedDeriv p u a +
        (centeredErrorCoeff p q * h ^ (2 * q)) • iteratedDeriv (p + 2 * q) u a))
      =O[𝓝[≠] 0] (fun h ↦ h ^ (2 * q + 2)) := by
  have hu' : ContDiffAt ℝ (p + symmIntAccuracyOrder (centeredHalfWidth p q) p + 2 : ℕ) u a := by
    rw [symmIntAccuracyOrder_centeredHalfWidth]
    exact hu.contDiffAt
  have hO := symmIntStencilOp_taylor_isBigO hp (le_two_mul_centeredHalfWidth hp hq) hu'
  simpa only [symmIntAccuracyOrder_centeredHalfWidth, centeredErrorCoeff,
    centeredFunDiffOp] using hO

end PolynomialExactnessAndTaylor

/-! ### 4. Conservative Flux-Difference Form for `p = 1` -/

section ConservationForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order centered weights reindexed on `Fin (2 * q + 1)`. -/
@[expose]
noncomputable def centeredDiffWeightOne (q : ℕ) (r : Fin (2 * q + 1)) : ℝ :=
  centeredFieldDiffWeights ℝ 1 q (r.cast (by rw [centeredHalfWidth_one]))

/-- Definitional characterization of `NumericalAnalysis.centeredDiffWeightOne`. -/
theorem centeredDiffWeightOne_def (q : ℕ) (r : Fin (2 * q + 1)) :
    centeredDiffWeightOne q r =
      centeredFieldDiffWeights ℝ 1 q (r.cast (by rw [centeredHalfWidth_one])) :=
  rfl

/-- Numerical flux weight for the conservative flux-difference representation of the first-order
centered operator `p = 1` of order `2 * q`. -/
@[expose]
noncomputable def centeredNumFluxWeight (q : ℕ) (k : Fin (2 * q)) : ℝ :=
  -∑ r : Fin (2 * q + 1), if r.val ≤ k.val then centeredDiffWeightOne q r else 0

/-- Definitional characterization of `NumericalAnalysis.centeredNumFluxWeight`. -/
theorem centeredNumFluxWeight_def (q : ℕ) (k : Fin (2 * q)) :
    centeredNumFluxWeight q k =
      -∑ r : Fin (2 * q + 1), if r.val ≤ k.val then centeredDiffWeightOne q r else 0 :=
  rfl

/-- Conservative numerical flux $\hat{F}_{i + 1/2}$ associated with the `(1, q)` centered
first-derivative stencil on a discrete sequence `U : ℤ → E`. -/
@[expose]
noncomputable def centeredNumFlux (q : ℕ) (U : ℤ → E) (i : ℤ) : E :=
  ∑ k : Fin (2 * q), centeredNumFluxWeight q k • U (i + (k : ℤ) - (q : ℤ) + 1)

/-- Definitional characterization of `NumericalAnalysis.centeredNumFlux`. -/
theorem centeredNumFlux_def (q : ℕ) (U : ℤ → E) (i : ℤ) :
    centeredNumFlux q U i =
      ∑ k : Fin (2 * q), centeredNumFluxWeight q k • U (i + (k : ℤ) - (q : ℤ) + 1) :=
  rfl

private theorem centeredDiffWeightOne_sum_zero (q : ℕ) :
    ∑ r : Fin (2 * q + 1), centeredDiffWeightOne q r = 0 := by
  have h := centeredFieldDiffWeights_sum_zero (K := ℝ) (p := 1) le_rfl q
  rw [← h]
  exact Fintype.sum_equiv (finCongr (by rw [centeredHalfWidth_one]))
    (fun r ↦ centeredDiffWeightOne q r) (fun j ↦ centeredFieldDiffWeights ℝ 1 q j) fun _ ↦ rfl

/-- **Conservative flux-difference identity for `p = 1`**: on any integer-indexed sequence
`U : ℤ → E`, the `(1, q)` centered stencil sum equals the telescoping flux difference
`centeredNumFlux q U i - centeredNumFlux q U (i - 1)`. -/
theorem centeredDiffStencil_one_eq_flux_diff (q : ℕ) (U : ℤ → E) (i : ℤ) :
    ∑ j : Fin (2 * centeredHalfWidth 1 q + 1),
      centeredFieldDiffWeights ℝ 1 q j • U (i + ((j : ℤ) - (q : ℤ))) =
      centeredNumFlux q U i - centeredNumFlux q U (i - 1) := by
  have hsum_zero := centeredDiffWeightOne_sum_zero q
  have h1 : centeredNumFlux q U i = ∑ j : Fin (2 * q + 1),
      (-∑ r : Fin (2 * q + 1), if r.val < j.val then centeredDiffWeightOne q r else 0) •
        U (i + ((j : ℤ) - (q : ℤ))) := by
    rw [centeredNumFlux]
    have hsplit : (∑ j : Fin (2 * q + 1),
          (-∑ r : Fin (2 * q + 1), if r.val < j.val then centeredDiffWeightOne q r else 0) •
            U (i + ((j : ℤ) - (q : ℤ)))) =
        ∑ j : Fin (2 * q),
          (-∑ r : Fin (2 * q + 1), if r.val < j.succ.val then centeredDiffWeightOne q r else 0) •
            U (i + ((j.succ : ℤ) - (q : ℤ))) := by
      rw [Fin.sum_univ_succ]; simp
    rw [hsplit]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    · simp only [centeredNumFluxWeight, Fin.val_succ, Nat.lt_succ_iff]
    · simp only [Fin.val_succ]; push_cast; ring
  have h2 : centeredNumFlux q U (i - 1) = ∑ j : Fin (2 * q + 1),
      (-∑ r : Fin (2 * q + 1), if r.val ≤ j.val then centeredDiffWeightOne q r else 0) •
        U (i + ((j : ℤ) - (q : ℤ))) := by
    rw [centeredNumFlux]
    have hsplit : (∑ j : Fin (2 * q + 1),
          (-∑ r : Fin (2 * q + 1), if r.val ≤ j.val then centeredDiffWeightOne q r else 0) •
            U (i + ((j : ℤ) - (q : ℤ)))) =
        ∑ j : Fin (2 * q),
          (-∑ r : Fin (2 * q + 1), if r.val ≤
              j.castSucc.val then centeredDiffWeightOne q r else 0) •
            U (i + ((j.castSucc : ℤ) - (q : ℤ))) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (-∑ r : Fin (2 * q + 1),
            if r.val ≤ (Fin.last (2 * q)).val then centeredDiffWeightOne q r else 0) •
            U (i + (((Fin.last (2 * q) : Fin (2 * q + 1)) : ℤ) - (q : ℤ))) = 0 := by
        have hle : ∀ r : Fin (2 * q + 1), r.val ≤ (Fin.last (2 * q)).val := fun r ↦
          Nat.le_of_lt_succ r.isLt
        simp only [hle, ↓reduceIte, hsum_zero, neg_zero, zero_smul]
      rw [hlast, add_zero]
    rw [hsplit]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [centeredNumFluxWeight, Fin.val_castSucc]; congr 2; ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hdiff_sum : (∑ j : Fin (2 * q + 1),
        ((-∑ r : Fin (2 * q + 1), if r.val < j.val then centeredDiffWeightOne q r else 0) •
          U (i + ((j : ℤ) - (q : ℤ))) -
        (-∑ r : Fin (2 * q + 1), if r.val ≤ j.val then centeredDiffWeightOne q r else 0) •
          U (i + ((j : ℤ) - (q : ℤ))))) =
      ∑ j : Fin (2 * q + 1), centeredDiffWeightOne q j • U (i + ((j : ℤ) - (q : ℤ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw : (-∑ r : Fin (2 * q + 1), if r.val < j.val then centeredDiffWeightOne q r else 0) -
          (-∑ r : Fin (2 * q + 1), if r.val ≤ j.val then centeredDiffWeightOne q r else 0) =
        centeredDiffWeightOne q j := by
      rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      have hdiff : ∀ r : Fin (2 * q + 1),
            (if r.val ≤ j.val then centeredDiffWeightOne q r else 0) -
              (if r.val < j.val then centeredDiffWeightOne q r else 0) =
            if r = j then centeredDiffWeightOne q r else 0 := fun r ↦ by
        by_cases hrj : r = j
        · subst hrj; simp
        · have hne : r.val ≠ j.val := Fin.val_ne_of_ne hrj
          by_cases hlt : r.val < j.val
          · simp [hrj, hlt, le_of_lt hlt]
          · simp [hrj, hlt, show ¬ r.val ≤ j.val from fun h ↦ hlt (lt_of_le_of_ne h hne)]
      simp_rw [hdiff]; simp
    rw [← sub_smul, hw]
  rw [hdiff_sum]
  exact (Fintype.sum_equiv (finCongr (by rw [centeredHalfWidth_one]))
    (fun r ↦ centeredDiffWeightOne q r • U (i + ((r : ℤ) - (q : ℤ))))
    (fun j ↦ centeredFieldDiffWeights ℝ 1 q j • U (i + ((j : ℤ) - (q : ℤ))))
    fun _ ↦ rfl).symm

/-- Grid flux-difference form of `centeredFunDiffOp 1 q h u` at the grid node `a + i * h`. -/
theorem centeredFunDiffOp_one_eq_flux_diff (q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) (i : ℤ) :
    centeredFunDiffOp 1 q h u (a + (i : ℝ) * h) =
      h⁻¹ • (centeredNumFlux q (fun k ↦ u (a + (k : ℝ) * h)) i -
        centeredNumFlux q (fun k ↦ u (a + (k : ℝ) * h)) (i - 1)) := by
  rw [centeredFunDiffOp, symmIntStencilOp_apply,
    ← centeredDiffStencil_one_eq_flux_diff q (fun k ↦ u (a + (k : ℝ) * h)) i]
  simp only [zpow_neg, Nat.cast_one, zpow_one]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; simp only [symmIntStencil_apply, centeredHalfWidth_one]; push_cast; ring

/-- **Consistency of `centeredNumFlux` on constant sequences**: for every `1 ≤ q` and `c : E`,
`centeredNumFlux q (fun _ ↦ c) i = c`. -/
theorem centeredNumFlux_const {q : ℕ} (hq : 1 ≤ q) (c : E) (i : ℤ) :
    centeredNumFlux q (fun _ ↦ c) i = c := by
  rw [centeredNumFlux, ← Finset.sum_smul]
  have hsum_w : ∑ k : Fin (2 * q), centeredNumFluxWeight q k = 1 := by
    simp_rw [centeredNumFluxWeight, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    have hinner : ∀ r : Fin (2 * q + 1),
          (∑ k : Fin (2 * q), if r.val ≤ k.val then centeredDiffWeightOne q r else 0) =
          ((2 * q - r.val : ℕ) : ℝ) * centeredDiffWeightOne q r := fun r ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
      have hcard : (Finset.univ.filter fun k : Fin (2 * q) ↦ r.val ≤ k.val).card =
          2 * q - r.val := by
        have hbij : Finset.univ.filter (fun k : Fin (2 * q) ↦ r.val ≤ k.val) =
              Finset.image (fun m : Fin (2 * q - r.val) ↦ ⟨r.val + m.val, by omega⟩)
                Finset.univ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hk; refine ⟨⟨k.val - r.val, by omega⟩, ?_⟩; ext; simp; omega
          · rintro ⟨m, rfl⟩; simp
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; ext; simpa using congrArg Fin.val hab
      rw [hcard]
    simp_rw [hinner]
    have hm1 : ∑ r : Fin (2 * q + 1), centeredDiffWeightOne q r * ((r.val : ℝ) - (q : ℝ)) = 1 := by
      have h := centeredFieldDiffWeights_sum_pow_eq (K := ℝ) (p := 1) (q := q) le_rfl hq (m := 1)
        (by omega)
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, ↓reduceIte] at h
      rw [← h]
      exact Fintype.sum_equiv (finCongr (by rw [centeredHalfWidth_one]))
        (fun r ↦ centeredDiffWeightOne q r * ((r.val : ℝ) - (q : ℝ)))
        (fun j ↦ centeredFieldDiffWeights ℝ 1 q j * centeredDiffStencil ℝ 1 q j)
        fun r ↦ by
          simp only [centeredDiffWeightOne, centeredDiffStencil_apply, centeredHalfWidth_one,
            finCongr_apply, Fin.val_cast]
    have hm0 := centeredDiffWeightOne_sum_zero q
    have hrel : -(∑ r : Fin (2 * q + 1), ((2 * q - r.val : ℕ) : ℝ) * centeredDiffWeightOne q r) =
          (∑ r : Fin (2 * q + 1), centeredDiffWeightOne q r * ((r.val : ℝ) - (q : ℝ))) -
            (q : ℝ) * ∑ r : Fin (2 * q + 1), centeredDiffWeightOne q r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_sub (Nat.le_of_lt_succ r.isLt)]; push_cast; ring
    rw [hrel, hm1, hm0, mul_zero, sub_zero]
  rw [hsum_w, one_smul]

end ConservationForm

/-! ### 5. Closed-Form Low-Order Formulas and Sharpness Witnesses -/

section ClosedFormAndWitnesses

/-- Exact weights `(-1/2, 0, 1/2)` for the three-point centered first derivative `(p, q) = (1, 1)`.
-/
theorem centeredFieldDiffWeights_one_one {K : Type*} [Field K] [CharZero K]
    (j : Fin (2 * centeredHalfWidth 1 1 + 1)) :
    centeredFieldDiffWeights K 1 1 j =
      match j with
      | 0 => -(1 : K) / 2
      | 1 => 0
      | 2 => (1 : K) / 2 := by
  change symmIntDiffWeights K 1 1 j = _
  rw [symmIntDiffWeights_one_one (K := K) j]
  fin_cases j <;> simp [neg_div]

/-- Exact weights `(1, -2, 1)` for the three-point centered second derivative `(p, q) = (2, 1)`.
-/
theorem centeredFieldDiffWeights_two_one {K : Type*} [Field K] [CharZero K]
    (j : Fin (2 * centeredHalfWidth 2 1 + 1)) :
    centeredFieldDiffWeights K 2 1 j =
      match j with
      | 0 => 1
      | 1 => -2
      | 2 => 1 := by
  change symmIntDiffWeights K 1 2 j = _
  rw [symmIntDiffWeights_one_two (K := K) j]
  fin_cases j <;> simp

/-- **Closed-form three-point centered first derivative**:
`centeredFunDiffOp 1 1 h u a = (2 * h)⁻¹ • (u (a + h) - u (a - h))`. -/
theorem centeredFunDiffOp_one_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp 1 1 h u a = (2 * h)⁻¹ • (u (a + h) - u (a - h)) := by
  change symmIntStencilOpOn ℝ 1 1 h (fun j : Fin 3 ↦ u (a + symmIntStencil 1 j * h)) = _
  rw [symmIntStencilOpOn_one_one]
  have h0 : symmIntStencil 1 0 = -1 := by simp [symmIntStencil_apply]
  have h2 : symmIntStencil 1 2 = 1 := by simp [symmIntStencil_apply]; norm_num
  rw [h0, h2, one_mul, neg_one_mul, ← sub_eq_add_neg]

/-- **Closed-form three-point centered second derivative**:
`centeredFunDiffOp 2 1 h u a = h ^ (-2 : ℤ) • (u (a + h) - (2 : ℝ) • u a + u (a - h))`. -/
theorem centeredFunDiffOp_two_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredFunDiffOp 2 1 h u a =
      h ^ (-2 : ℤ) • (u (a + h) - (2 : ℝ) • u a + u (a - h)) := by
  change symmIntStencilOpOn ℝ 1 2 h (fun j : Fin 3 ↦ u (a + symmIntStencil 1 j * h)) = _
  rw [symmIntStencilOpOn_one_two, ← zpow_natCast, ← zpow_neg]
  have h0 : symmIntStencil 1 0 = -1 := by simp [symmIntStencil_apply]
  have h1 : symmIntStencil 1 1 = 0 := by simp [symmIntStencil_apply]
  have h2 : symmIntStencil 1 2 = 1 := by simp [symmIntStencil_apply]; norm_num
  rw [h0, h1, h2, one_mul, zero_mul, add_zero, neg_one_mul, ← sub_eq_add_neg]
  rfl

/-- Exact leading error coefficient `centeredErrorCoeff 1 1 = 1 / 6`. -/
theorem centeredErrorCoeff_one_one : centeredErrorCoeff 1 1 = 1 / 6 := by
  rw [centeredErrorCoeff_def]
  change ((1 + 2 * 1).factorial : ℝ)⁻¹ * ∑ j : Fin 3,
    symmIntDiffWeights ℝ 1 1 j * symmIntStencil 1 j ^ (1 + 2 * 1) = 1 / 6
  rw [Fin.sum_univ_three, symmIntDiffWeights_one_one 0, symmIntDiffWeights_one_one 1,
    symmIntDiffWeights_one_one 2]
  simp [symmIntStencil_apply, Nat.factorial]
  norm_num

/-- Exact leading error coefficient `centeredErrorCoeff 2 1 = 1 / 12`. -/
theorem centeredErrorCoeff_two_one : centeredErrorCoeff 2 1 = 1 / 12 := by
  rw [centeredErrorCoeff_def]
  change ((2 + 2 * 1).factorial : ℝ)⁻¹ * ∑ j : Fin 3,
    symmIntDiffWeights ℝ 1 2 j * symmIntStencil 1 j ^ (2 + 2 * 1) = 1 / 12
  rw [Fin.sum_univ_three, symmIntDiffWeights_one_two 0, symmIntDiffWeights_one_two 1,
    symmIntDiffWeights_one_two 2]
  simp [symmIntStencil_apply, Nat.factorial]
  norm_num

/-- Explicit second-order centered numerical flux:
`centeredNumFlux 1 U i = (1 / 2) • (U i + U (i + 1))`. -/
theorem centeredNumFlux_one {E : Type*} [AddCommGroup E] [Module ℝ E] (U : ℤ → E) (i : ℤ) :
    centeredNumFlux 1 U i = (1 / 2 : ℝ) • (U i + U (i + 1)) := by
  rw [centeredNumFlux, Fin.sum_univ_two]
  have hw0 : centeredNumFluxWeight 1 0 = 1 / 2 := by
    rw [centeredNumFluxWeight, Fin.sum_univ_three]
    have h0 : centeredDiffWeightOne 1 0 = -(1 : ℝ) / 2 :=
      centeredFieldDiffWeights_one_one (K := ℝ) 0
    simp [h0]; norm_num
  have hw1 : centeredNumFluxWeight 1 1 = 1 / 2 := by
    rw [centeredNumFluxWeight, Fin.sum_univ_three]
    have h0 : centeredDiffWeightOne 1 0 = -(1 : ℝ) / 2 :=
      centeredFieldDiffWeights_one_one (K := ℝ) 0
    have h1 : centeredDiffWeightOne 1 1 = 0 := centeredFieldDiffWeights_one_one (K := ℝ) 1
    simp [h0, h1]; norm_num
  rw [hw0, hw1, ← smul_add]; congr 1; simp

/-- Sharpness and non-vacuity witness for `(p, q) = (1, 1)` on `u(x) = x ^ 3`. -/
theorem centeredFunDiffOp_one_one_cubic_error {h : ℝ} (hh : h ≠ 0) (a : ℝ) :
    centeredFunDiffOp 1 1 h (fun x : ℝ ↦ x ^ 3) a -
      iteratedDeriv 1 (fun x : ℝ ↦ x ^ 3) a = h ^ 2 := by
  rw [centeredFunDiffOp,
    ← centeredDiffOp_gridSample_eq_symmIntStencilOp 1 1 h (fun x : ℝ ↦ x ^ 3) a]
  exact centeredDiffOp_one_one_cubic_error a hh

/-- Sharpness and non-vacuity witness for `(p, q) = (2, 1)` on `u(x) = x ^ 4`. -/
theorem centeredFunDiffOp_two_one_quartic_error {h : ℝ} (hh : h ≠ 0) (a : ℝ) :
    centeredFunDiffOp 2 1 h (fun x : ℝ ↦ x ^ 4) a -
      iteratedDeriv 2 (fun x : ℝ ↦ x ^ 4) a = 2 * h ^ 2 := by
  rw [centeredFunDiffOp,
    ← centeredDiffOp_gridSample_eq_symmIntStencilOp 2 1 h (fun x : ℝ ↦ x ^ 4) a]
  exact centeredDiffOp_two_one_quartic_error a hh

end ClosedFormAndWitnesses

end NumericalAnalysis
