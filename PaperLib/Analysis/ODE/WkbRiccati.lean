module

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Formal WKB Riccati Recursion, Odd/Even Decomposition, and Wronskian Theory

This module develops the algebraic and analytic WKB theory for one-dimensional Schrödinger-type
Riccati equations `S ^ 2 + D S = ℏ⁻² Q` over an arbitrary commutative `𝕜`-algebra `F` equipped
with a `𝕜`-linear derivation `D : Derivation 𝕜 F F`:

1. **Formal WKB Riccati recursion**: Given potential coefficients `Q : ℕ → F` (representing
   `Q(ℏ) = ∑ m, Q m * ℏ ^ m`, so `ℏ⁻² Q(ℏ) = Q 0 * ℏ⁻² + Q 1 * ℏ⁻¹ + ∑ j, Q (j + 2) * ℏ ^ j`)
   and a chosen invertible square root `s₀` of `Q 0` with inverse `s₀Inv` (`s₀ * s₀Inv = 1`),
   `ODE.wkbRiccatiCoeff` recursively generates the expansion coefficients of
   `S(ℏ) = ∑ n, S n * ℏ ^ (n - 1)`, satisfies the full coefficientwise Riccati recurrence
   `ODE.wkbRiccatiCoeff_recurrence`, and is uniquely determined by it
   (`ODE.eq_wkbRiccatiCoeff_of_recurrence`).
2. **Odd/even decomposition and Quantum Hamilton–Jacobi identities**: From the dual-branch WKB
   expansions `S⁺` (starting at `s₀`) and `S⁻` (starting at `-s₀`), `ODE.wkbOdd` and
   `ODE.wkbEven` isolate the antisymmetric and symmetric branch parts. They satisfy the exact
   differential identity `2 S_odd S_even + D(S_odd) = 0` (`ODE.wkbOdd_even_diff_identity`), the
   Quantum Hamilton–Jacobi identity `S_odd² + S_even² + D(S_even) = ℏ⁻² Q`
   (`ODE.quantumHamiltonJacobi_zero`, `ODE.quantumHamiltonJacobi_succ`), and the parity vanishing
   laws whenever `Q` has only even powers of `ℏ` (`ODE.wkbOdd_even_parity_of_odd_eq_zero`).
3. **Analytic WKB Wronskian theorem**: For differentiable complex-valued functions `s_odd, φ, A`
   on `𝕜` (`ℝ` or `ℂ`), the WKB ansatz waves `ψ_± = exp (φ ± A)` (`ODE.wkbWavePlus`,
   `ODE.wkbWaveMinus`) have `TauCeti.scalarWronskian` equal to `-2 * s_odd x * exp (2 * φ x)`
   (`ODE.scalarWronskian_wkbWave`), and under `φ' = -s_odd' / (2 * s_odd)` and `A' = s_odd`,
   `exp (2 * φ) * s_odd` has zero derivative (`ODE.hasDerivAt_exp_two_mul_mul_s_odd`) and yields
   constant Wronskian `-2` (`ODE.scalarWronskian_wkbWave_eq_neg_two_on`).
4. **Concrete Laurent-series witness**: Explicit harmonic-oscillator-type non-vacuity witness on
   `LaurentSeries ℚ` with `Q₀ = X²`, `Q₁ = C p`, `Q_{n+2} = 0`, and `s₀ = X`.

## Main declarations

* `ODE.wkbRiccatiCoeff`, `ODE.wkbRiccatiCoeff_zero`, `ODE.wkbRiccatiCoeff_one`,
  `ODE.wkbRiccatiCoeff_succ_succ`, `ODE.wkbRiccatiCoeff_sq_zero`,
  `ODE.wkbRiccatiCoeff_recurrence_one`, `ODE.wkbRiccatiCoeff_recurrence_succ_succ`,
  `ODE.wkbRiccatiCoeff_recurrence`, `ODE.eq_wkbRiccatiCoeff_of_recurrence`.
* `ODE.wkbOdd`, `ODE.wkbOdd_def`, `ODE.wkbOdd_apply`, `ODE.wkbEven`, `ODE.wkbEven_def`,
  `ODE.wkbEven_apply`, `ODE.wkbOdd_zero`, `ODE.wkbEven_zero`, `ODE.wkbOdd_one`, `ODE.wkbEven_one`,
  `ODE.wkbOdd_even_diff_identity`, `ODE.quantumHamiltonJacobi_zero`,
  `ODE.quantumHamiltonJacobi_succ`, `ODE.wkbOdd_even_parity_of_odd_eq_zero`.
* `ODE.wkbWavePlus`, `ODE.wkbWaveMinus`, `ODE.hasDerivAt_wkbWavePlus`,
  `ODE.hasDerivAt_wkbWaveMinus`, `ODE.scalarWronskian_wkbWave`,
  `ODE.hasDerivAt_exp_two_mul_mul_s_odd`, `ODE.scalarWronskian_wkbWave_eq_neg_two_on`.
* `ODE.harmonicWkbPotential`, `ODE.harmonicWkb_laurent_witness`.

## References

* Syo Kamata, Tatsuhiro Misumi, Naohisa Sueishi, Mithat Ünsal, *Exact-WKB analysis for SUSY and
  quantum deformed potentials: Quantum mechanics with Grassmann fields and Wess-Zumino terms*,
  arXiv:2111.05922 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset.HasAntidiagonal

namespace ODE

/-! ### 1. Formal WKB Riccati Recursion -/

section FormalRiccatiDefs

variable {𝕜 : Type*} [Field 𝕜] {F : Type*} [CommRing F] [Algebra 𝕜 F]

/-- The formal WKB Riccati coefficient sequence `S : ℕ → F` solving `S ^ 2 + D S = ℏ⁻² Q`
for `S(ℏ) = ∑ n, S n * ℏ ^ (n - 1)`, where `Q : ℕ → F` encodes `Q(ℏ) = ∑ m, Q m * ℏ ^ m` and
`s₀` is a unit square root of `Q 0` with inverse `s₀Inv`. -/
def wkbRiccatiCoeff (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) : ℕ → F
  | 0 => s₀
  | 1 => (2 : 𝕜)⁻¹ • (s₀Inv * (Q 1 - D s₀))
  | j + 2 => (2 : 𝕜)⁻¹ • (s₀Inv * (Q (j + 2) -
      D (wkbRiccatiCoeff D Q s₀ s₀Inv (j + 1)) -
      ∑ p ∈ (antidiagonal j).attach,
        wkbRiccatiCoeff D Q s₀ s₀Inv (p.val.1 + 1) *
          wkbRiccatiCoeff D Q s₀ s₀Inv (p.val.2 + 1)))
termination_by n => n
decreasing_by
  · omega
  · have hp := mem_antidiagonal.mp p.property
    omega
  · have hp := mem_antidiagonal.mp p.property
    omega

/-- Leading `ℏ⁻¹` coefficient of `ODE.wkbRiccatiCoeff`. -/
@[simp, grind =]
theorem wkbRiccatiCoeff_zero (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbRiccatiCoeff D Q s₀ s₀Inv 0 = s₀ := by
  simp [wkbRiccatiCoeff]

/-- Next-to-leading `ℏ⁰` coefficient of `ODE.wkbRiccatiCoeff`. -/
@[simp, grind =]
theorem wkbRiccatiCoeff_one (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbRiccatiCoeff D Q s₀ s₀Inv 1 = (2 : 𝕜)⁻¹ • (s₀Inv * (Q 1 - D s₀)) := by
  simp [wkbRiccatiCoeff]

/-- Higher-order `ℏ ^ (j + 1)` recursive step for `ODE.wkbRiccatiCoeff`. -/
theorem wkbRiccatiCoeff_succ_succ (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) (j : ℕ) :
    wkbRiccatiCoeff D Q s₀ s₀Inv (j + 2) = (2 : 𝕜)⁻¹ • (s₀Inv * (Q (j + 2) -
      D (wkbRiccatiCoeff D Q s₀ s₀Inv (j + 1)) -
      ∑ p ∈ antidiagonal j,
        wkbRiccatiCoeff D Q s₀ s₀Inv (p.1 + 1) *
          wkbRiccatiCoeff D Q s₀ s₀Inv (p.2 + 1))) := by
  rw [wkbRiccatiCoeff]
  have hsum :
      (∑ p ∈ (antidiagonal j).attach,
        wkbRiccatiCoeff D Q s₀ s₀Inv (p.val.1 + 1) *
          wkbRiccatiCoeff D Q s₀ s₀Inv (p.val.2 + 1)) =
      ∑ p ∈ antidiagonal j,
        wkbRiccatiCoeff D Q s₀ s₀Inv (p.1 + 1) *
          wkbRiccatiCoeff D Q s₀ s₀Inv (p.2 + 1) :=
    Finset.sum_attach (antidiagonal j) fun p ↦
      wkbRiccatiCoeff D Q s₀ s₀Inv (p.1 + 1) * wkbRiccatiCoeff D Q s₀ s₀Inv (p.2 + 1)
  rw [hsum]

/-- Leading `ℏ⁻²` Riccati identity `S₀² = Q₀`. -/
theorem wkbRiccatiCoeff_sq_zero {D : Derivation 𝕜 F F} {Q : ℕ → F} {s₀ s₀Inv : F}
    (hs₀ : s₀ ^ 2 = Q 0) :
    wkbRiccatiCoeff D Q s₀ s₀Inv 0 ^ 2 = Q 0 := by
  simpa using hs₀

end FormalRiccatiDefs

section FormalRiccatiRecurrence

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {F : Type*} [CommRing F] [Algebra 𝕜 F]

private theorem two_mul_half_smul_inv_mul (s₀ s₀Inv x : F) (hs₀Inv : s₀ * s₀Inv = 1) :
    2 * s₀ * ((2 : 𝕜)⁻¹ • (s₀Inv * x)) = x := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  calc
    2 * s₀ * ((2 : 𝕜)⁻¹ • (s₀Inv * x))
        = (2 : 𝕜) • (s₀ * ((2 : 𝕜)⁻¹ • (s₀Inv * x))) := by
          rw [two_smul, two_mul, add_mul]
    _ = ((2 : 𝕜) * (2 : 𝕜)⁻¹) • (s₀ * (s₀Inv * x)) := by
          rw [mul_smul_comm, smul_smul]
    _ = s₀ * s₀Inv * x := by
          rw [mul_inv_cancel₀ h2, one_smul, mul_assoc]
    _ = x := by rw [hs₀Inv, one_mul]

private theorem half_smul_inv_mul_two_mul {s₀ s₀Inv : F} (hs₀Inv : s₀ * s₀Inv = 1) (x : F) :
    (2 : 𝕜)⁻¹ • (s₀Inv * (2 * s₀ * x)) = x := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  calc
    (2 : 𝕜)⁻¹ • (s₀Inv * (2 * s₀ * x))
        = (2 : 𝕜)⁻¹ • ((2 : 𝕜) • ((s₀ * s₀Inv) * x)) := by
          congr 1
          rw [two_smul, two_mul]
          ring
    _ = ((2 : 𝕜)⁻¹ * (2 : 𝕜)) • (1 * x) := by rw [smul_smul, hs₀Inv]
    _ = x := by rw [inv_mul_cancel₀ h2, one_smul, one_mul]

/-- Order-`ℏ⁻¹` Riccati recurrence `2 s₀ S₁ + D(S₀) = Q₁`. -/
theorem wkbRiccatiCoeff_recurrence_one (D : Derivation 𝕜 F F) (Q : ℕ → F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) :
    2 * s₀ * wkbRiccatiCoeff D Q s₀ s₀Inv 1 + D (wkbRiccatiCoeff D Q s₀ s₀Inv 0) = Q 1 := by
  rw [wkbRiccatiCoeff_one, wkbRiccatiCoeff_zero,
    two_mul_half_smul_inv_mul s₀ s₀Inv (Q 1 - D s₀) hs₀Inv, sub_add_cancel]

/-- Higher-order `ℏ ^ j` Riccati recurrence for `ODE.wkbRiccatiCoeff`. -/
theorem wkbRiccatiCoeff_recurrence_succ_succ (D : Derivation 𝕜 F F) (Q : ℕ → F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) (j : ℕ) :
    2 * s₀ * wkbRiccatiCoeff D Q s₀ s₀Inv (j + 2) +
      (∑ p ∈ antidiagonal j,
        wkbRiccatiCoeff D Q s₀ s₀Inv (p.1 + 1) *
          wkbRiccatiCoeff D Q s₀ s₀Inv (p.2 + 1)) +
      D (wkbRiccatiCoeff D Q s₀ s₀Inv (j + 1)) = Q (j + 2) := by
  rw [wkbRiccatiCoeff_succ_succ, two_mul_half_smul_inv_mul s₀ s₀Inv _ hs₀Inv]
  ring

private theorem sum_antidiagonal_succ_succ (T : ℕ → F) (j : ℕ) :
    ∑ p ∈ antidiagonal (j + 2), T p.1 * T p.2 =
      2 * T 0 * T (j + 2) +
        ∑ p ∈ antidiagonal j, T (p.1 + 1) * T (p.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  dsimp only
  have hshift :
      (∑ p ∈ antidiagonal j, T (p.1 + 1) * T (p.2 + 1)) =
        ∑ p ∈ antidiagonal j, T (p.1 + 1) * T (p.2 + 1) := rfl
  rw [hshift]
  ring

/-- Unified formal WKB Riccati recurrence for all orders `ℏ ^ (n - 1)` (`n : ℕ`):
`(∑ p ∈ antidiagonal (n + 1), S p.1 * S p.2) + D (S n) = Q (n + 1)`. -/
theorem wkbRiccatiCoeff_recurrence (D : Derivation 𝕜 F F) (Q : ℕ → F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) (n : ℕ) :
    (∑ p ∈ antidiagonal (n + 1),
      wkbRiccatiCoeff D Q s₀ s₀Inv p.1 * wkbRiccatiCoeff D Q s₀ s₀Inv p.2) +
        D (wkbRiccatiCoeff D Q s₀ s₀Inv n) = Q (n + 1) := by
  cases n with
  | zero =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, wkbRiccatiCoeff_zero]
    have hmul : s₀ * wkbRiccatiCoeff D Q s₀ s₀Inv 1 + wkbRiccatiCoeff D Q s₀ s₀Inv 1 * s₀ =
        2 * s₀ * wkbRiccatiCoeff D Q s₀ s₀Inv 1 := by ring
    rw [hmul]
    simpa [wkbRiccatiCoeff_zero] using wkbRiccatiCoeff_recurrence_one D Q hs₀Inv
  | succ j =>
    rw [sum_antidiagonal_succ_succ, wkbRiccatiCoeff_zero]
    exact wkbRiccatiCoeff_recurrence_succ_succ D Q hs₀Inv j

/-- Uniqueness of the formal WKB Riccati sequence: any sequence `T : ℕ → F` with `T 0 = s₀`
satisfying the unified Riccati recurrence agrees everywhere with `ODE.wkbRiccatiCoeff`. -/
theorem eq_wkbRiccatiCoeff_of_recurrence (D : Derivation 𝕜 F F) (Q : ℕ → F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) {T : ℕ → F} (hT0 : T 0 = s₀)
    (hTrec : ∀ n : ℕ, (∑ p ∈ antidiagonal (n + 1), T p.1 * T p.2) + D (T n) = Q (n + 1)) :
    ∀ n : ℕ, T n = wkbRiccatiCoeff D Q s₀ s₀Inv n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | j
    · simp [hT0]
    · have h1 := hTrec 0
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        at h1
      simp only [Nat.zero_add, hT0] at h1
      have h2 : 2 * s₀ * T 1 = Q 1 - D s₀ := by linear_combination h1
      rw [wkbRiccatiCoeff_one, ← half_smul_inv_mul_two_mul (𝕜 := 𝕜) hs₀Inv (T 1), h2]
    · have hj := hTrec (j + 1)
      rw [sum_antidiagonal_succ_succ, hT0] at hj
      have h2 : 2 * s₀ * T (j + 2) =
          Q (j + 2) - D (T (j + 1)) - ∑ p ∈ antidiagonal j, T (p.1 + 1) * T (p.2 + 1) := by
        linear_combination hj
      rw [wkbRiccatiCoeff_succ_succ, ← half_smul_inv_mul_two_mul (𝕜 := 𝕜) hs₀Inv (T (j + 2)), h2]
      have ih1 : T (j + 1) = wkbRiccatiCoeff D Q s₀ s₀Inv (j + 1) := ih (j + 1) (by omega)
      have ihsum :
          (∑ p ∈ antidiagonal j, T (p.1 + 1) * T (p.2 + 1)) =
            ∑ p ∈ antidiagonal j,
              wkbRiccatiCoeff D Q s₀ s₀Inv (p.1 + 1) *
                wkbRiccatiCoeff D Q s₀ s₀Inv (p.2 + 1) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' := mem_antidiagonal.mp hp
        rw [ih (p.1 + 1) (by omega), ih (p.2 + 1) (by omega)]
      rw [ih1, ihsum]

end FormalRiccatiRecurrence

/-! ### 2. Odd/Even Decomposition, Exact Differential Identity, and Quantum Hamilton–Jacobi -/

section OddEvenDefs

variable {𝕜 : Type*} [Field 𝕜] {F : Type*} [CommRing F] [Algebra 𝕜 F]

/-- Odd-in-`ℏ` (branch-antisymmetric) WKB coefficient sequence
`S_odd n = (2 : 𝕜)⁻¹ • (S⁺ n - S⁻ n)`. -/
def wkbOdd (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) (n : ℕ) : F :=
  (2 : 𝕜)⁻¹ • (wkbRiccatiCoeff D Q s₀ s₀Inv n - wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n)

/-- Even-in-`ℏ` (branch-symmetric) WKB coefficient sequence
`S_even n = (2 : 𝕜)⁻¹ • (S⁺ n + S⁻ n)`. -/
def wkbEven (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) (n : ℕ) : F :=
  (2 : 𝕜)⁻¹ • (wkbRiccatiCoeff D Q s₀ s₀Inv n + wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n)

/-- Explicit defining formula for `ODE.wkbOdd`. -/
theorem wkbOdd_def (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbOdd D Q s₀ s₀Inv = fun n ↦
      (2 : 𝕜)⁻¹ • (wkbRiccatiCoeff D Q s₀ s₀Inv n - wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) := by
  rfl

/-- Evaluation formula for `ODE.wkbOdd`. -/
@[simp, grind =]
theorem wkbOdd_apply (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) (n : ℕ) :
    wkbOdd D Q s₀ s₀Inv n =
      (2 : 𝕜)⁻¹ • (wkbRiccatiCoeff D Q s₀ s₀Inv n - wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) := by
  rfl

/-- Explicit defining formula for `ODE.wkbEven`. -/
theorem wkbEven_def (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbEven D Q s₀ s₀Inv = fun n ↦
      (2 : 𝕜)⁻¹ • (wkbRiccatiCoeff D Q s₀ s₀Inv n + wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) := by
  rfl

/-- Evaluation formula for `ODE.wkbEven`. -/
@[simp, grind =]
theorem wkbEven_apply (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) (n : ℕ) :
    wkbEven D Q s₀ s₀Inv n =
      (2 : 𝕜)⁻¹ • (wkbRiccatiCoeff D Q s₀ s₀Inv n + wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) := by
  rfl

/-- Leading term `wkbEven D Q s₀ s₀Inv 0 = 0`. -/
theorem wkbEven_zero (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbEven D Q s₀ s₀Inv 0 = 0 := by
  rw [wkbEven_apply, wkbRiccatiCoeff_zero, wkbRiccatiCoeff_zero, add_neg_cancel, smul_zero]

/-- Order-`ℏ⁻²` vanishing of `S_odd * S_even` (`wkbEven ... 0 = 0`). -/
theorem wkbOdd_mul_wkbEven_zero (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbOdd D Q s₀ s₀Inv 0 * wkbEven D Q s₀ s₀Inv 0 = 0 := by
  rw [wkbEven_zero, mul_zero]

end OddEvenDefs

section OddEvenProps

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {F : Type*} [CommRing F] [Algebra 𝕜 F]

/-- Reconstruction of the `+` WKB branch as `S_odd + S_even`. -/
theorem wkbOdd_add_wkbEven (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) (n : ℕ) :
    wkbOdd D Q s₀ s₀Inv n + wkbEven D Q s₀ s₀Inv n = wkbRiccatiCoeff D Q s₀ s₀Inv n := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [wkbOdd_apply, wkbEven_apply, ← smul_add]
  have hsub : (wkbRiccatiCoeff D Q s₀ s₀Inv n - wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) +
      (wkbRiccatiCoeff D Q s₀ s₀Inv n + wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) =
      (2 : 𝕜) • wkbRiccatiCoeff D Q s₀ s₀Inv n := by
    rw [two_smul]
    abel
  rw [hsub, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Reconstruction of the `-` WKB branch as `S_even - S_odd`. -/
theorem wkbEven_sub_wkbOdd (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) (n : ℕ) :
    wkbEven D Q s₀ s₀Inv n - wkbOdd D Q s₀ s₀Inv n = wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [wkbOdd_apply, wkbEven_apply, ← smul_sub]
  have hsub : (wkbRiccatiCoeff D Q s₀ s₀Inv n + wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) -
      (wkbRiccatiCoeff D Q s₀ s₀Inv n - wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) =
      (2 : 𝕜) • wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n := by
    rw [two_smul]
    abel
  rw [hsub, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Leading term `wkbOdd D Q s₀ s₀Inv 0 = s₀`. -/
theorem wkbOdd_zero (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbOdd D Q s₀ s₀Inv 0 = s₀ := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [wkbOdd_apply, wkbRiccatiCoeff_zero, wkbRiccatiCoeff_zero, sub_neg_eq_add,
    ← two_smul 𝕜 s₀, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Next-to-leading odd term `wkbOdd D Q s₀ s₀Inv 1 = (2 : 𝕜)⁻¹ • (s₀Inv * Q 1)`. -/
theorem wkbOdd_one (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbOdd D Q s₀ s₀Inv 1 = (2 : 𝕜)⁻¹ • (s₀Inv * Q 1) := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [wkbOdd_apply, wkbRiccatiCoeff_one, wkbRiccatiCoeff_one, D.map_neg, sub_neg_eq_add,
    neg_mul, ← smul_sub]
  have hdiff : s₀Inv * (Q 1 - D s₀) - -(s₀Inv * (Q 1 + D s₀)) =
      (2 : 𝕜) • (s₀Inv * Q 1) := by
    rw [two_smul]
    ring
  rw [hdiff]
  congr 1
  rw [smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Next-to-leading even term `wkbEven D Q s₀ s₀Inv 1 = -(2 : 𝕜)⁻¹ • (s₀Inv * D s₀)`. -/
theorem wkbEven_one (D : Derivation 𝕜 F F) (Q : ℕ → F) (s₀ s₀Inv : F) :
    wkbEven D Q s₀ s₀Inv 1 = -(2 : 𝕜)⁻¹ • (s₀Inv * D s₀) := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [wkbEven_apply, wkbRiccatiCoeff_one, wkbRiccatiCoeff_one, D.map_neg, sub_neg_eq_add,
    neg_mul, ← smul_add]
  have hsum : s₀Inv * (Q 1 - D s₀) + -(s₀Inv * (Q 1 + D s₀)) =
      -((2 : 𝕜) • (s₀Inv * D s₀)) := by
    rw [two_smul]
    ring
  rw [hsum, smul_neg, smul_neg, neg_smul]
  congr 2
  rw [smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- **Exact Odd/Even Differential Identity**: for all `n : ℕ`,
`2 * (∑ p ∈ antidiagonal (n + 1), S_odd p.1 * S_even p.2) + D (S_odd n) = 0`,
which is the coefficientwise expression of `2 S_odd S_even + D(S_odd) = 0`. -/
theorem wkbOdd_even_diff_identity (D : Derivation 𝕜 F F) (Q : ℕ → F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) (n : ℕ) :
    2 * (∑ p ∈ antidiagonal (n + 1),
      wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2) +
        D (wkbOdd D Q s₀ s₀Inv n) = 0 := by
  have hsNeg : (-s₀) * (-s₀Inv) = 1 := by simpa [neg_mul_neg] using hs₀Inv
  have hP := wkbRiccatiCoeff_recurrence D Q hs₀Inv n
  have hM := wkbRiccatiCoeff_recurrence D Q hsNeg n
  have hdiff :
      (∑ p ∈ antidiagonal (n + 1),
        (wkbRiccatiCoeff D Q s₀ s₀Inv p.1 * wkbRiccatiCoeff D Q s₀ s₀Inv p.2 -
          wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) p.1 *
            wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) p.2)) +
        D (wkbRiccatiCoeff D Q s₀ s₀Inv n - wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) = 0 := by
    rw [Finset.sum_sub_distrib, map_sub]
    linear_combination hP - hM
  have hterm : ∀ k l : ℕ,
      wkbRiccatiCoeff D Q s₀ s₀Inv k * wkbRiccatiCoeff D Q s₀ s₀Inv l -
        wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) k * wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) l =
      2 * (wkbOdd D Q s₀ s₀Inv k * wkbEven D Q s₀ s₀Inv l +
        wkbEven D Q s₀ s₀Inv k * wkbOdd D Q s₀ s₀Inv l) := by
    intro k l
    rw [← wkbOdd_add_wkbEven D Q s₀ s₀Inv k, ← wkbOdd_add_wkbEven D Q s₀ s₀Inv l,
      ← wkbEven_sub_wkbOdd D Q s₀ s₀Inv k, ← wkbEven_sub_wkbOdd D Q s₀ s₀Inv l]
    ring
  have hsum :
      ∑ p ∈ antidiagonal (n + 1),
        (wkbRiccatiCoeff D Q s₀ s₀Inv p.1 * wkbRiccatiCoeff D Q s₀ s₀Inv p.2 -
          wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) p.1 *
            wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) p.2) =
      4 * ∑ p ∈ antidiagonal (n + 1),
        wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2 := by
    have heq :
        (∑ p ∈ antidiagonal (n + 1),
          (wkbRiccatiCoeff D Q s₀ s₀Inv p.1 * wkbRiccatiCoeff D Q s₀ s₀Inv p.2 -
            wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) p.1 *
              wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) p.2)) =
        2 * ((∑ p ∈ antidiagonal (n + 1),
          wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2) +
          ∑ p ∈ antidiagonal (n + 1),
            wkbEven D Q s₀ s₀Inv p.1 * wkbOdd D Q s₀ s₀Inv p.2) := by
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hswap :
        ∑ p ∈ antidiagonal (n + 1),
          wkbEven D Q s₀ s₀Inv p.1 * wkbOdd D Q s₀ s₀Inv p.2 =
        ∑ p ∈ antidiagonal (n + 1),
          wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2 := by
      rw [← Finset.Nat.sum_antidiagonal_swap (n := n + 1)
        (f := fun p ↦ wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [mul_comm]
    rw [heq, hswap]
    ring
  have hD :
      D (wkbRiccatiCoeff D Q s₀ s₀Inv n - wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) =
        2 * D (wkbOdd D Q s₀ s₀Inv n) := by
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    calc
      D (wkbRiccatiCoeff D Q s₀ s₀Inv n - wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n)
          = D ((2 : 𝕜) • wkbOdd D Q s₀ s₀Inv n) := by
            rw [wkbOdd_apply, smul_smul, mul_inv_cancel₀ h2, one_smul]
      _ = 2 * D (wkbOdd D Q s₀ s₀Inv n) := by
            rw [D.map_smul, two_smul, two_mul]
  rw [hsum, hD] at hdiff
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hfinal := congrArg ((2 : 𝕜)⁻¹ • ·) hdiff
  simp only [smul_zero] at hfinal
  have hrew :
      (2 : 𝕜)⁻¹ • (4 * (∑ p ∈ antidiagonal (n + 1),
        wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2) +
        2 * D (wkbOdd D Q s₀ s₀Inv n)) =
      2 * (∑ p ∈ antidiagonal (n + 1),
        wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2) +
        D (wkbOdd D Q s₀ s₀Inv n) := by
    have hlhs :
        4 * (∑ p ∈ antidiagonal (n + 1),
          wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2) +
          2 * D (wkbOdd D Q s₀ s₀Inv n) =
        (2 : 𝕜) • (2 * (∑ p ∈ antidiagonal (n + 1),
          wkbOdd D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2) +
          D (wkbOdd D Q s₀ s₀Inv n)) := by
      rw [two_smul]
      ring
    rw [hlhs, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rwa [hrew] at hfinal

/-- Order-`ℏ⁻²` **Quantum Hamilton–Jacobi Identity**: `(wkbOdd ... 0) ^ 2 = Q 0`. -/
theorem quantumHamiltonJacobi_zero (D : Derivation 𝕜 F F) (Q : ℕ → F) {s₀ s₀Inv : F}
    (hs₀ : s₀ ^ 2 = Q 0) :
    wkbOdd D Q s₀ s₀Inv 0 ^ 2 = Q 0 := by
  rw [wkbOdd_zero, hs₀]

/-- **Quantum Hamilton–Jacobi Identity** at order `ℏ ^ (j - 1)` (`j : ℕ`):
`(∑ p ∈ antidiagonal (j + 1), (S_odd p.1 * S_odd p.2 + S_even p.1 * S_even p.2)) +`
`D (S_even j) = Q (j + 1)`. -/
theorem quantumHamiltonJacobi_succ (D : Derivation 𝕜 F F) (Q : ℕ → F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) (j : ℕ) :
    (∑ p ∈ antidiagonal (j + 1),
      (wkbOdd D Q s₀ s₀Inv p.1 * wkbOdd D Q s₀ s₀Inv p.2 +
        wkbEven D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2)) +
      D (wkbEven D Q s₀ s₀Inv j) = Q (j + 1) := by
  have hsNeg : (-s₀) * (-s₀Inv) = 1 := by simpa [neg_mul_neg] using hs₀Inv
  have hP := wkbRiccatiCoeff_recurrence D Q hs₀Inv j
  have hM := wkbRiccatiCoeff_recurrence D Q hsNeg j
  have hsum :
      (∑ p ∈ antidiagonal (j + 1),
        (wkbRiccatiCoeff D Q s₀ s₀Inv p.1 * wkbRiccatiCoeff D Q s₀ s₀Inv p.2 +
          wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) p.1 *
            wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) p.2)) +
        D (wkbRiccatiCoeff D Q s₀ s₀Inv j + wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) j) =
      2 * Q (j + 1) := by
    rw [Finset.sum_add_distrib, map_add]
    linear_combination hP + hM
  have hterm : ∀ k l : ℕ,
      wkbRiccatiCoeff D Q s₀ s₀Inv k * wkbRiccatiCoeff D Q s₀ s₀Inv l +
        wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) k * wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) l =
      2 * (wkbOdd D Q s₀ s₀Inv k * wkbOdd D Q s₀ s₀Inv l +
        wkbEven D Q s₀ s₀Inv k * wkbEven D Q s₀ s₀Inv l) := by
    intro k l
    rw [← wkbOdd_add_wkbEven D Q s₀ s₀Inv k, ← wkbOdd_add_wkbEven D Q s₀ s₀Inv l,
      ← wkbEven_sub_wkbOdd D Q s₀ s₀Inv k, ← wkbEven_sub_wkbOdd D Q s₀ s₀Inv l]
    ring
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hD :
      D (wkbRiccatiCoeff D Q s₀ s₀Inv j + wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) j) =
        2 * D (wkbEven D Q s₀ s₀Inv j) := by
    calc
      D (wkbRiccatiCoeff D Q s₀ s₀Inv j + wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) j)
          = D ((2 : 𝕜) • wkbEven D Q s₀ s₀Inv j) := by
            rw [wkbEven_apply, smul_smul, mul_inv_cancel₀ h2, one_smul]
      _ = 2 * D (wkbEven D Q s₀ s₀Inv j) := by
            rw [D.map_smul, two_smul, two_mul]
  simp_rw [hterm, ← Finset.mul_sum] at hsum
  rw [hD] at hsum
  have hfinal := congrArg ((2 : 𝕜)⁻¹ • ·) hsum
  have hlhs :
      (2 : 𝕜)⁻¹ • (2 * (∑ p ∈ antidiagonal (j + 1),
        (wkbOdd D Q s₀ s₀Inv p.1 * wkbOdd D Q s₀ s₀Inv p.2 +
          wkbEven D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2)) +
        2 * D (wkbEven D Q s₀ s₀Inv j)) =
      (∑ p ∈ antidiagonal (j + 1),
        (wkbOdd D Q s₀ s₀Inv p.1 * wkbOdd D Q s₀ s₀Inv p.2 +
          wkbEven D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2)) +
        D (wkbEven D Q s₀ s₀Inv j) := by
    have hmul :
        2 * (∑ p ∈ antidiagonal (j + 1),
          (wkbOdd D Q s₀ s₀Inv p.1 * wkbOdd D Q s₀ s₀Inv p.2 +
            wkbEven D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2)) +
          2 * D (wkbEven D Q s₀ s₀Inv j) =
        (2 : 𝕜) • ((∑ p ∈ antidiagonal (j + 1),
          (wkbOdd D Q s₀ s₀Inv p.1 * wkbOdd D Q s₀ s₀Inv p.2 +
            wkbEven D Q s₀ s₀Inv p.1 * wkbEven D Q s₀ s₀Inv p.2)) +
          D (wkbEven D Q s₀ s₀Inv j)) := by
      rw [two_smul]
      ring
    rw [hmul, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hrhs : (2 : 𝕜)⁻¹ • (2 * Q (j + 1)) = Q (j + 1) := by
    rw [two_mul, ← two_smul 𝕜 (Q (j + 1)), smul_smul, inv_mul_cancel₀ h2, one_smul]
  rwa [hlhs, hrhs] at hfinal

omit [CharZero 𝕜] in
private theorem wkbRiccatiCoeff_neg_of_odd_eq_zero (D : Derivation 𝕜 F F) {Q : ℕ → F}
    (hQ : ∀ k : ℕ, Q (2 * k + 1) = 0) (s₀ s₀Inv : F) :
    ∀ n : ℕ, wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n =
      ((-1 : 𝕜) ^ (n + 1)) • wkbRiccatiCoeff D Q s₀ s₀Inv n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | j
    · simp [pow_one]
    · have h1 := hQ 0
      simp only [mul_zero, zero_add] at h1
      rw [wkbRiccatiCoeff_one, wkbRiccatiCoeff_one, h1, D.map_neg]
      simp [pow_two]
    · rw [wkbRiccatiCoeff_succ_succ, wkbRiccatiCoeff_succ_succ]
      have ih1 : wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) (j + 1) =
          ((-1 : 𝕜) ^ (j + 2)) • wkbRiccatiCoeff D Q s₀ s₀Inv (j + 1) :=
        ih (j + 1) (by omega)
      have ihsum :
          (∑ p ∈ antidiagonal j,
            wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) (p.1 + 1) *
              wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) (p.2 + 1)) =
          ((-1 : 𝕜) ^ (j + 2)) •
            ∑ p ∈ antidiagonal j,
              wkbRiccatiCoeff D Q s₀ s₀Inv (p.1 + 1) *
                wkbRiccatiCoeff D Q s₀ s₀Inv (p.2 + 1) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' := mem_antidiagonal.mp hp
        rw [ih (p.1 + 1) (by omega), ih (p.2 + 1) (by omega), smul_mul_smul_comm, ← pow_add,
          show (p.1 + 1 + 1) + (p.2 + 1 + 1) = (j + 2) + 2 by omega, pow_add,
          show (-1 : 𝕜) ^ 2 = 1 by norm_num, mul_one]
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hpow2 : (-1 : 𝕜) ^ (k + k + 2) = 1 := by
          rw [show k + k + 2 = 2 * (k + 1) by omega, pow_mul]
          norm_num
        have hpow3 : (-1 : 𝕜) ^ (k + k + 2 + 1) = -1 := by
          rw [pow_succ, hpow2]
          ring
        rw [ih1, ihsum, hpow2, hpow3, one_smul, one_smul, neg_smul, one_smul, neg_mul, smul_neg]
      · have hq : Q (2 * k + 1 + 2) = 0 := by
          simpa [Nat.mul_add, Nat.add_assoc] using hQ (k + 1)
        have hpow2 : (-1 : 𝕜) ^ (2 * k + 1 + 2) = -1 := by
          rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]
          norm_num
        have hpow3 : (-1 : 𝕜) ^ (2 * k + 1 + 2 + 1) = 1 := by
          rw [pow_succ, hpow2]
          ring
        rw [hq, ih1, ihsum, hpow2, hpow3, one_smul]
        simp only [neg_smul, one_smul, D.map_neg]
        congr 1
        ring

omit [CharZero 𝕜] in
/-- When `Q` has only even powers of `ℏ` (`∀ k, Q (2 * k + 1) = 0`), `wkbOdd` vanishes at odd
indices (`ℏ^{2k}`) and `wkbEven` vanishes at even indices (`ℏ^{2k-1}`). -/
theorem wkbOdd_even_parity_of_odd_eq_zero (D : Derivation 𝕜 F F) {Q : ℕ → F}
    (hQ : ∀ k : ℕ, Q (2 * k + 1) = 0) (s₀ s₀Inv : F) (k : ℕ) :
    wkbOdd D Q s₀ s₀Inv (2 * k + 1) = 0 ∧ wkbEven D Q s₀ s₀Inv (2 * k) = 0 := by
  have hneg := wkbRiccatiCoeff_neg_of_odd_eq_zero D hQ s₀ s₀Inv
  constructor
  · rw [wkbOdd_apply, hneg (2 * k + 1)]
    have hpow : (-1 : 𝕜) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [hpow, one_smul, sub_self, smul_zero]
  · rw [wkbEven_apply, hneg (2 * k)]
    have hpow : (-1 : 𝕜) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow, neg_smul, one_smul, add_neg_cancel, smul_zero]

end OddEvenProps

/-! ### 3. Analytic WKB Wronskian Theorem -/

section AnalyticWronskian

/-- Positive WKB ansatz wavefunction `ψ₊(x) = exp (φ x + A x)`. -/
noncomputable def wkbWavePlus {α : Type*} (φ A : α → ℂ) (x : α) : ℂ :=
  Complex.exp (φ x + A x)

/-- Negative WKB ansatz wavefunction `ψ₋(x) = exp (φ x - A x)`. -/
noncomputable def wkbWaveMinus {α : Type*} (φ A : α → ℂ) (x : α) : ℂ :=
  Complex.exp (φ x - A x)

/-- Explicit defining formula for `ODE.wkbWavePlus`. -/
theorem wkbWavePlus_def {α : Type*} (φ A : α → ℂ) :
    wkbWavePlus φ A = fun x ↦ Complex.exp (φ x + A x) := by rfl

/-- Evaluation formula for `ODE.wkbWavePlus`. -/
@[simp, grind =]
theorem wkbWavePlus_apply {α : Type*} (φ A : α → ℂ) (x : α) :
    wkbWavePlus φ A x = Complex.exp (φ x + A x) := by rfl

/-- Explicit defining formula for `ODE.wkbWaveMinus`. -/
theorem wkbWaveMinus_def {α : Type*} (φ A : α → ℂ) :
    wkbWaveMinus φ A = fun x ↦ Complex.exp (φ x - A x) := by rfl

/-- Evaluation formula for `ODE.wkbWaveMinus`. -/
@[simp, grind =]
theorem wkbWaveMinus_apply {α : Type*} (φ A : α → ℂ) (x : α) :
    wkbWaveMinus φ A x = Complex.exp (φ x - A x) := by rfl

/-- Derivative of `ODE.wkbWavePlus`. -/
theorem hasDerivAt_wkbWavePlus {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {φ A : 𝕜 → ℂ} {φ' A' : ℂ} {x : 𝕜}
    (hφ : HasDerivAt φ φ' x) (hA : HasDerivAt A A' x) :
    HasDerivAt (wkbWavePlus φ A) (wkbWavePlus φ A x * (φ' + A')) x := by
  simpa [wkbWavePlus_def] using (hφ.add hA).cexp

/-- Derivative of `ODE.wkbWaveMinus`. -/
theorem hasDerivAt_wkbWaveMinus {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {φ A : 𝕜 → ℂ} {φ' A' : ℂ} {x : 𝕜}
    (hφ : HasDerivAt φ φ' x) (hA : HasDerivAt A A' x) :
    HasDerivAt (wkbWaveMinus φ A) (wkbWaveMinus φ A x * (φ' - A')) x := by
  simpa [wkbWaveMinus_def] using (hφ.sub hA).cexp

/-- Pointwise **Analytic WKB Wronskian Formula**: for `ψ_±(x) = exp (φ x ± A x)` with
`HasDerivAt φ φ' x` and `HasDerivAt A s x`, their Wronskian satisfies
`ψ₊(x) ψ₋'(x) - ψ₊'(x) ψ₋(x) = -2 * s * exp (2 * φ x)`. -/
theorem scalarWronskian_wkbWave {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {φ A : 𝕜 → ℂ} {φ' s : ℂ} {x : 𝕜}
    (hφ : HasDerivAt φ φ' x) (hA : HasDerivAt A s x) :
    TauCeti.scalarWronskian (wkbWavePlus φ A) (deriv (wkbWavePlus φ A))
      (wkbWaveMinus φ A) (deriv (wkbWaveMinus φ A)) x =
      -(2 * s * Complex.exp (2 * φ x)) := by
  have hdP := (hasDerivAt_wkbWavePlus hφ hA).deriv
  have hdM := (hasDerivAt_wkbWaveMinus hφ hA).deriv
  rw [TauCeti.scalarWronskian_apply, hdP, hdM, wkbWavePlus_apply, wkbWaveMinus_apply]
  have hexp :
      Complex.exp (φ x + A x) * Complex.exp (φ x - A x) = Complex.exp (2 * φ x) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (φ x + A x) * (Complex.exp (φ x - A x) * (φ' - s)) -
        Complex.exp (φ x + A x) * (φ' + s) * Complex.exp (φ x - A x)
        = (Complex.exp (φ x + A x) * Complex.exp (φ x - A x)) * ((φ' - s) - (φ' + s)) := by
          ring
    _ = Complex.exp (2 * φ x) * (-(2 * s)) := by
          rw [hexp]
          ring
    _ = -(2 * s * Complex.exp (2 * φ x)) := by ring

/-- Under the WKB amplitude relation `φ'(x) = -s_odd'(x) / (2 * s_odd x)`, the amplitude
invariant `exp (2 * φ x) * s_odd x` has derivative `0` at `x`. -/
theorem hasDerivAt_exp_two_mul_mul_s_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {s_odd φ : 𝕜 → ℂ} {s_odd' : ℂ} {x : 𝕜} (hs : s_odd x ≠ 0)
    (hsd : HasDerivAt s_odd s_odd' x) (hφ : HasDerivAt φ (-s_odd' / (2 * s_odd x)) x) :
    HasDerivAt (fun t ↦ Complex.exp (2 * φ t) * s_odd t) 0 x := by
  have h2φ : HasDerivAt (fun t ↦ 2 * φ t) (2 * (-s_odd' / (2 * s_odd x))) x :=
    hφ.const_mul 2
  have hexp : HasDerivAt (fun t ↦ Complex.exp (2 * φ t))
      (Complex.exp (2 * φ x) * (2 * (-s_odd' / (2 * s_odd x)))) x :=
    h2φ.cexp
  have hprod := hexp.mul hsd
  convert hprod using 1
  field_simp [hs]
  ring

/-- Pointwise normalized WKB Wronskian theorem: if `exp (2 * φ x) * s_odd x = 1` (i.e.
`exp (φ x) = s_odd x ^ (-1/2)`), then the Wronskian at `x` is `-2`. -/
theorem scalarWronskian_wkbWave_eq_neg_two {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {s_odd φ A : 𝕜 → ℂ} {φ' : ℂ} {x : 𝕜}
    (hφ : HasDerivAt φ φ' x) (hA : HasDerivAt A (s_odd x) x)
    (hnorm : Complex.exp (2 * φ x) * s_odd x = 1) :
    TauCeti.scalarWronskian (wkbWavePlus φ A) (deriv (wkbWavePlus φ A))
      (wkbWaveMinus φ A) (deriv (wkbWaveMinus φ A)) x = -2 := by
  rw [scalarWronskian_wkbWave hφ hA]
  calc
    -(2 * s_odd x * Complex.exp (2 * φ x))
        = -(2 * (Complex.exp (2 * φ x) * s_odd x)) := by ring
    _ = -2 := by rw [hnorm, mul_one]

/-- Global real-line **Analytic WKB Wronskian Theorem**: if `s_odd, φ, A : ℝ → ℂ` satisfy
`s_odd x ≠ 0`, `HasDerivAt s_odd (s_odd' x) x`, `HasDerivAt φ (-s_odd' x / (2 * s_odd x)) x`,
and `HasDerivAt A (s_odd x) x` for all `x : ℝ`, and `exp (2 * φ x₀) * s_odd x₀ = 1` at one
basepoint `x₀ : ℝ`, then `exp (2 * φ x) * s_odd x = 1` and the WKB Wronskian equals `-2`
everywhere on `ℝ`. -/
theorem scalarWronskian_wkbWave_eq_neg_two_on {s_odd s_odd' φ A : ℝ → ℂ} {x₀ : ℝ}
    (hs : ∀ x : ℝ, s_odd x ≠ 0)
    (hsd : ∀ x : ℝ, HasDerivAt s_odd (s_odd' x) x)
    (hφ : ∀ x : ℝ, HasDerivAt φ (-s_odd' x / (2 * s_odd x)) x)
    (hA : ∀ x : ℝ, HasDerivAt A (s_odd x) x)
    (hnorm₀ : Complex.exp (2 * φ x₀) * s_odd x₀ = 1) (x : ℝ) :
    Complex.exp (2 * φ x) * s_odd x = 1 ∧
      TauCeti.scalarWronskian (wkbWavePlus φ A) (deriv (wkbWavePlus φ A))
        (wkbWaveMinus φ A) (deriv (wkbWaveMinus φ A)) x = -2 := by
  have hderiv0 : ∀ t : ℝ, deriv (fun u ↦ Complex.exp (2 * φ u) * s_odd u) t = 0 :=
    fun t ↦ (hasDerivAt_exp_two_mul_mul_s_odd (hs t) (hsd t) (hφ t)).deriv
  have hconst : Complex.exp (2 * φ x) * s_odd x = Complex.exp (2 * φ x₀) * s_odd x₀ :=
    is_const_of_deriv_eq_zero
      (fun t ↦ (hasDerivAt_exp_two_mul_mul_s_odd (hs t) (hsd t) (hφ t)).differentiableAt)
      hderiv0 x x₀
  have hnorm : Complex.exp (2 * φ x) * s_odd x = 1 := hconst.trans hnorm₀
  exact ⟨hnorm, scalarWronskian_wkbWave_eq_neg_two (hφ x) (hA x) hnorm⟩

end AnalyticWronskian

/-! ### 4. Concrete Laurent-Series Non-Vacuity Witness -/

section LaurentWitness

/-- Harmonic-oscillator-type WKB potential `Q(ℏ) = X² + p ℏ` in `LaurentSeries ℚ`
(`Q₀ = X²`, `Q₁ = C p`, `Q_{n + 2} = 0`). -/
noncomputable def harmonicWkbPotential (p : ℚ) : ℕ → LaurentSeries ℚ
  | 0 => HahnSeries.single (2 : ℤ) (1 : ℚ)
  | 1 => HahnSeries.C p
  | _ + 2 => 0

/-- Evaluation of `ODE.harmonicWkbPotential` at order `0`. -/
@[simp]
theorem harmonicWkbPotential_zero (p : ℚ) :
    harmonicWkbPotential p 0 = HahnSeries.single (2 : ℤ) (1 : ℚ) := by rfl

/-- Evaluation of `ODE.harmonicWkbPotential` at order `1`. -/
@[simp]
theorem harmonicWkbPotential_one (p : ℚ) :
    harmonicWkbPotential p 1 = HahnSeries.C p := by rfl

/-- Evaluation of `ODE.harmonicWkbPotential` at order `n + 2`. -/
@[simp]
theorem harmonicWkbPotential_succ_succ (p : ℚ) (n : ℕ) :
    harmonicWkbPotential p (n + 2) = 0 := by rfl

private noncomputable def laurentDerivRat :
    @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule :=
  @Derivation.mk ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule
    (@LinearMap.mk ℚ ℚ _ _ (RingHom.id ℚ) (LaurentSeries ℚ) (LaurentSeries ℚ) _ _
      Algebra.toModule Algebra.toModule
      ⟨fun f ↦ LaurentSeries.derivative ℚ f,
       fun f g ↦ (LaurentSeries.derivative ℚ).map_add f g⟩
      (fun c f ↦ by
        simp only [RingHom.id_apply]
        rw [@Algebra.smul_def ℚ (LaurentSeries ℚ) _ _ _,
          @Algebra.smul_def ℚ (LaurentSeries ℚ) _ _ _,
          TauCeti.laurentSeries_algebraMap_mul_eq_smul,
          TauCeti.laurentSeries_algebraMap_mul_eq_smul]
        exact map_smul (LaurentSeries.derivative ℚ) c f))
    (by
      change LaurentSeries.derivative ℚ 1 = 0
      rw [← TauCeti.laurentSeriesDerivation_apply]
      exact (TauCeti.laurentSeriesDerivation ℚ).map_one_eq_zero)
    (fun f g ↦ by
      change LaurentSeries.derivative ℚ (f * g) =
        f • LaurentSeries.derivative ℚ g + g • LaurentSeries.derivative ℚ f
      rw [smul_eq_mul, smul_eq_mul, LaurentSeries.derivative_mul]
      ring)

private theorem laurentDerivRat_apply (f : LaurentSeries ℚ) :
    laurentDerivRat f = LaurentSeries.derivative ℚ f := rfl

/-- Non-vacuity witness for the formal WKB Riccati calculus on `LaurentSeries ℚ` with
`D = LaurentSeries.derivative ℚ`, `Q₀ = X²`, `Q₁ = C p`, `Q_{n+2} = 0`, and
`s₀ = X`: verifies `s₀ ^ 2 = Q₀`, `s₀ * s₀⁻¹ = 1`, explicit `n = 0, 1` odd/even coefficients,
and the `n = 0` exact odd/even differential and Quantum Hamilton–Jacobi identities. -/
theorem harmonicWkb_laurent_witness (p : ℚ) :
    ∃ D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule,
      (∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f) ∧
      let s₀ : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
      let s₀Inv : LaurentSeries ℚ := HahnSeries.single (-1 : ℤ) (1 : ℚ)
      let Q := harmonicWkbPotential p
      s₀ ^ 2 = Q 0 ∧ s₀ * s₀Inv = 1 ∧
        wkbOdd D Q s₀ s₀Inv 0 = s₀ ∧
        wkbEven D Q s₀ s₀Inv 0 = 0 ∧
        wkbOdd D Q s₀ s₀Inv 1 = HahnSeries.single (-1 : ℤ) (p / 2) ∧
        wkbEven D Q s₀ s₀Inv 1 = HahnSeries.single (-1 : ℤ) (-(1 / 2 : ℚ)) ∧
        2 * (∑ q ∈ antidiagonal 1,
          wkbOdd D Q s₀ s₀Inv q.1 * wkbEven D Q s₀ s₀Inv q.2) +
            D (wkbOdd D Q s₀ s₀Inv 0) = 0 ∧
        (∑ q ∈ antidiagonal 1,
          (wkbOdd D Q s₀ s₀Inv q.1 * wkbOdd D Q s₀ s₀Inv q.2 +
            wkbEven D Q s₀ s₀Inv q.1 * wkbEven D Q s₀ s₀Inv q.2)) +
            D (wkbEven D Q s₀ s₀Inv 0) = Q 1 := by
  refine ⟨laurentDerivRat, laurentDerivRat_apply, ?_⟩
  intro s₀ s₀Inv Q
  have hs₀ : s₀ ^ 2 = Q 0 := by
    rw [sq]
    ext n
    simp [s₀, Q, HahnSeries.single_mul_single]
  have hs₀Inv : s₀ * s₀Inv = 1 := by
    ext n
    simp [s₀, s₀Inv, HahnSeries.single_mul_single]
  have hDs₀ : laurentDerivRat s₀ = 1 := by
    rw [laurentDerivRat_apply]
    ext n
    rw [LaurentSeries.coeff_derivative]
    simp [s₀, HahnSeries.coeff_single, HahnSeries.coeff_one]
    split_ifs with h <;> simp_all
  have hodd1 : wkbOdd laurentDerivRat Q s₀ s₀Inv 1 = HahnSeries.single (-1 : ℤ) (p / 2) := by
    rw [wkbOdd_one]
    ext n
    simp only [Q, s₀Inv, harmonicWkbPotential_one, HahnSeries.C_apply,
      HahnSeries.single_mul_single, add_zero, one_mul,
      @Algebra.smul_def ℚ (LaurentSeries ℚ) _ _ _,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single, smul_eq_mul]
    split_ifs <;> ring
  have heven1 :
      wkbEven laurentDerivRat Q s₀ s₀Inv 1 = HahnSeries.single (-1 : ℤ) (-(1 / 2 : ℚ)) := by
    rw [wkbEven_one, hDs₀, mul_one]
    ext n
    simp only [s₀Inv, @Algebra.smul_def ℚ (LaurentSeries ℚ) _ _ _,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single, smul_eq_mul]
    split_ifs <;> ring
  refine ⟨hs₀, hs₀Inv, wkbOdd_zero laurentDerivRat Q s₀ s₀Inv,
    wkbEven_zero laurentDerivRat Q s₀ s₀Inv, hodd1, heven1, ?_, ?_⟩
  · exact wkbOdd_even_diff_identity laurentDerivRat Q hs₀Inv 0
  · exact quantumHamiltonJacobi_succ laurentDerivRat Q hs₀Inv 0

end LaurentWitness

end ODE
