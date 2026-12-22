module

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Order Centered Stencil Finite Differences and Uniform Taylor Remainders

This module develops arbitrary-order centered finite-difference operators on symmetric integer
stencils $\{-M, \dots, 0, \dots, M\}$ over characteristic-zero rings and fields, together with
their specializations to uniform grids $G_{a, h}(u)_i = u(a + i h)$ and arbitrary real normed and
Banach spaces $E$.

## Main declarations

* `NumericalAnalysis.gridSample`: uniform grid sampling operator $i \mapsto u(a + i h)$.
* `NumericalAnalysis.centeredHalfWidth`: centered stencil half-width
  $M(p, q) = \lfloor (p - 1) / 2 \rfloor + q$, with `centeredHalfWidth_zero`,
  `centeredHalfWidth_one`, and `centeredHalfWidth_two`.
* `NumericalAnalysis.symmIntCenter`, `NumericalAnalysis.symmIntStencilRing`, and
  `NumericalAnalysis.symmIntStencil`: central index and ring-polymorphic symmetric integer stencil
  $\{-M, \dots, 0, \dots, M\}$.
* `NumericalAnalysis.symmIntDiffWeights` and `NumericalAnalysis.centeredDiffWeights`:
  field-polymorphic centered finite-difference weights extracted from the center row of
  `fornbergDiffMatrix`.
* `NumericalAnalysis.symmIntAccuracyOrder`: formal accuracy order
  $\omega(M, k) = 2M - 2\lfloor(k - 1)/2\rfloor$, parity superconvergence, unified monomial
  exactness, and polynomial reproduction.
* `NumericalAnalysis.symmIntStencilOpOn`, `NumericalAnalysis.symmIntStencilOp`,
  `NumericalAnalysis.symmIntStencilOpLinearMap`, and `NumericalAnalysis.centeredDiffOp`:
  field-polymorphic and grid-sequence centered finite-difference operators, linearity,
  step-reflection invariance, operator norm bounds, and vector polynomial exactness.
* `NumericalAnalysis.centeredDiffErrorConst` and `NumericalAnalysis.symmIntErrorCoeff`: explicit
  Taylor remainder constant and leading Taylor error coefficient.
* Uniform quantitative $O(|h|^{2q})$ Taylor remainder bounds, Peano $o(h^{\omega})$ leading-term
  expansion, and sharp $O(h^{\omega + 2})$ expansion in normed spaces, plus three-node closed-form
  formulas and sharpness witnesses.

## References

* B. Fornberg, *Generation of Finite Difference Formulas on Arbitrarily Spaced Grids*,
  Math. Comp. 51 (1988), 699–706.
* B. Fornberg, *A Practical Guide to Pseudospectral Methods*, Cambridge Univ. Press, 1996.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007.
* Antonio Baeza, Sebastiano Boscarino, Pep Mulet, Giovanni Russo, David Zorío, *Approximate
  Taylor methods for ODEs*, arXiv:2501.17478 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Asymptotics Matrix Polynomial Topology

namespace NumericalAnalysis

/-! ### 1. Grid Sampling, Half-Width, Symmetric Stencil, Weights, and Accuracy Order -/

section Definitions

/-- Uniform grid sampling operator sending `u : ℝ → E` to `i ↦ u (a + (i : ℝ) * h)`. -/
@[expose]
def gridSample {E : Type*} (a h : ℝ) (u : ℝ → E) (i : ℤ) : E :=
  u (a + (i : ℝ) * h)

/-- Definitional characterization of `NumericalAnalysis.gridSample`. -/
theorem gridSample_def {E : Type*} (a h : ℝ) (u : ℝ → E) :
    gridSample a h u = fun (i : ℤ) ↦ u (a + (i : ℝ) * h) := rfl

@[simp, grind =]
theorem gridSample_apply {E : Type*} (a h : ℝ) (u : ℝ → E) (i : ℤ) :
    gridSample a h u i = u (a + (i : ℝ) * h) := rfl

/-- Centered stencil half-width `(p - 1) / 2 + q` for derivative order `p` and accuracy `2 * q`. -/
@[expose]
def centeredHalfWidth (p q : ℕ) : ℕ := (p - 1) / 2 + q

/-- Definitional characterization of `NumericalAnalysis.centeredHalfWidth`. -/
theorem centeredHalfWidth_def (p q : ℕ) : centeredHalfWidth p q = (p - 1) / 2 + q := rfl

@[simp, grind =]
theorem centeredHalfWidth_apply (p q : ℕ) : centeredHalfWidth p q = (p - 1) / 2 + q := rfl

@[grind =]
theorem centeredHalfWidth_zero (q : ℕ) : centeredHalfWidth 0 q = q := by simp [centeredHalfWidth]

@[grind =]
theorem centeredHalfWidth_one (q : ℕ) : centeredHalfWidth 1 q = q := by simp [centeredHalfWidth]

@[grind =]
theorem centeredHalfWidth_two (q : ℕ) : centeredHalfWidth 2 q = q := by simp [centeredHalfWidth]

/-- The central index `M` of a `(2 * M + 1)`-point symmetric stencil `Fin (2 * M + 1)`. -/
@[expose]
def symmIntCenter (M : ℕ) : Fin (2 * M + 1) :=
  ⟨M, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left M two_pos)⟩

@[simp, grind =]
theorem val_symmIntCenter (M : ℕ) : (symmIntCenter M : ℕ) = M := rfl

/-- At half-width `0`, the central index of `Fin 1` is `0`. -/
theorem symmIntCenter_zero : symmIntCenter 0 = 0 := rfl

/-- At half-width `1`, the central index of `Fin 3` is `1`. -/
theorem symmIntCenter_one : symmIntCenter 1 = 1 := rfl

/-- The central index `symmIntCenter M` is fixed under order-reversal `Fin.rev`. -/
@[simp, grind =]
theorem rev_symmIntCenter (M : ℕ) : (symmIntCenter M).rev = symmIntCenter M := by
  ext; simp only [Fin.val_rev, val_symmIntCenter]; omega

/-- Ring-polymorphic symmetric integer stencil `{-M, ..., 0, ..., M}` in `K` indexed by
`Fin (2 * M + 1)`. -/
@[expose]
def symmIntStencilRing (K : Type*) [Ring K] (M : ℕ) : Fin (2 * M + 1) → K :=
  fun i ↦ (i : K) - (M : K)

@[simp, grind =]
theorem symmIntStencilRing_apply (K : Type*) [Ring K] (M : ℕ) (i : Fin (2 * M + 1)) :
    symmIntStencilRing K M i = (i : K) - (M : K) := rfl

/-- Symmetric integer stencil `{-M, ..., 0, ..., M}` in `ℝ` indexed by `Fin (2 * M + 1)`. -/
@[expose]
def symmIntStencil (M : ℕ) : Fin (2 * M + 1) → ℝ := symmIntStencilRing ℝ M

/-- Definitional characterization of `NumericalAnalysis.symmIntStencil`. -/
theorem symmIntStencil_def (M : ℕ) :
    symmIntStencil M = fun (i : Fin (2 * M + 1)) ↦ (i : ℝ) - (M : ℝ) := rfl

@[simp, grind =]
theorem symmIntStencil_apply (M : ℕ) (i : Fin (2 * M + 1)) :
    symmIntStencil M i = (i : ℝ) - (M : ℝ) := rfl

/-- Field-polymorphic `k`-th order centered finite-difference weights on `Fin (2 * M + 1)`,
extracted from the center row `symmIntCenter M` of `fornbergDiffMatrix (symmIntStencilRing K M) k`.
-/
@[expose]
noncomputable def symmIntDiffWeights (K : Type*) [Field K] (M k : ℕ) : Fin (2 * M + 1) → K :=
  fun j ↦ fornbergDiffMatrix (symmIntStencilRing K M) k (symmIntCenter M) j

@[simp, grind =]
theorem symmIntDiffWeights_apply (K : Type*) [Field K] (M k : ℕ) (j : Fin (2 * M + 1)) :
    symmIntDiffWeights K M k j =
      fornbergDiffMatrix (symmIntStencilRing K M) k (symmIntCenter M) j := rfl

/-- Centered finite-difference weights for derivative order `p` and accuracy order `2 * q`,
extracted from the center row of `fornbergDiffMatrix` on `symmIntStencil (centeredHalfWidth p q)`.
-/
@[expose]
noncomputable def centeredDiffWeights (p q : ℕ) : Fin (2 * centeredHalfWidth p q + 1) → ℝ :=
  symmIntDiffWeights ℝ (centeredHalfWidth p q) p

/-- Definitional characterization of `NumericalAnalysis.centeredDiffWeights`. -/
theorem centeredDiffWeights_def (p q : ℕ) :
    centeredDiffWeights p q =
      fun j ↦ fornbergDiffMatrix (symmIntStencil (centeredHalfWidth p q)) p
        ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ two_pos)⟩ j := rfl

@[simp, grind =]
theorem centeredDiffWeights_apply (p q : ℕ) (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredDiffWeights p q j =
      fornbergDiffMatrix (symmIntStencil (centeredHalfWidth p q)) p
        ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ two_pos)⟩ j := rfl

/-- Formal accuracy order `2 * M - 2 * ((k - 1) / 2)` of the `(2 * M + 1)`-point centered
finite-difference stencil for the `k`-th derivative (`1 ≤ k ≤ 2 * M`). -/
@[expose]
def symmIntAccuracyOrder (M k : ℕ) : ℕ := 2 * M - 2 * ((k - 1) / 2)

@[simp, grind =]
theorem symmIntAccuracyOrder_apply (M k : ℕ) :
    symmIntAccuracyOrder M k = 2 * M - 2 * ((k - 1) / 2) := rfl

/-- Field-polymorphic step-scaled `k`-th order `(2 * M + 1)`-point centered finite-difference
operator acting on a vector of stencil values `v : Fin (2 * M + 1) → E`. -/
@[expose]
noncomputable def symmIntStencilOpOn (K : Type*) {E : Type*} [Field K]
    [AddCommGroup E] [Module K E] (M k : ℕ) (h : K) (v : Fin (2 * M + 1) → E) : E :=
  h ^ (-(k : ℤ)) • ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j • v j

@[simp, grind =]
theorem symmIntStencilOpOn_apply (K : Type*) {E : Type*} [Field K]
    [AddCommGroup E] [Module K E] (M k : ℕ) (h : K) (v : Fin (2 * M + 1) → E) :
    symmIntStencilOpOn K M k h v =
      h ^ (-(k : ℤ)) • ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j • v j := rfl

/-- Step-scaled `k`-th order `(2 * M + 1)`-point centered finite-difference operator over `ℝ`. -/
@[expose]
noncomputable def symmIntStencilOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M k : ℕ) (h : ℝ) (v : Fin (2 * M + 1) → E) : E := symmIntStencilOpOn ℝ M k h v

@[simp, grind =]
theorem symmIntStencilOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M k : ℕ) (h : ℝ) (v : Fin (2 * M + 1) → E) :
    symmIntStencilOp M k h v =
      h ^ (-(k : ℤ)) • ∑ j : Fin (2 * M + 1), symmIntDiffWeights ℝ M k j • v j := rfl

/-- Arbitrary-order centered finite-difference operator `\Delta_h^{p, q}` of derivative order `p`
and accuracy order `2 * q` acting on a grid sequence `g : ℤ → E`. -/
@[expose]
noncomputable def centeredDiffOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : ℕ) (h : ℝ) (g : ℤ → E) : E :=
  symmIntStencilOp (centeredHalfWidth p q) p h
    (fun j ↦ g ((j : ℤ) - (centeredHalfWidth p q : ℤ)))

/-- Definitional characterization of `NumericalAnalysis.centeredDiffOp`. -/
theorem centeredDiffOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : ℕ) (h : ℝ) (g : ℤ → E) :
    centeredDiffOp p q h g =
      h ^ (-(p : ℤ)) • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredDiffWeights p q j • g ((j : ℤ) - (centeredHalfWidth p q : ℤ)) := rfl

@[simp, grind =]
theorem centeredDiffOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : ℕ) (h : ℝ) (g : ℤ → E) :
    centeredDiffOp p q h g =
      h ^ (-(p : ℤ)) • ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        centeredDiffWeights p q j • g ((j : ℤ) - (centeredHalfWidth p q : ℤ)) := rfl

/-- Explicit Taylor remainder constant for `centeredDiffOp p q` on `C^{p + 2 * q}` functions. -/
@[expose]
noncomputable def centeredDiffErrorConst (p q : ℕ) : ℝ :=
  ∑ j : Fin (2 * centeredHalfWidth p q + 1),
    |centeredDiffWeights p q j| *
      |((j : ℝ) - (centeredHalfWidth p q : ℝ))| ^ (p + 2 * q) /
        ((p + 2 * q - 1).factorial : ℝ)

/-- Definitional characterization of `NumericalAnalysis.centeredDiffErrorConst`. -/
theorem centeredDiffErrorConst_def (p q : ℕ) :
    centeredDiffErrorConst p q =
      ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        |centeredDiffWeights p q j| *
          |((j : ℝ) - (centeredHalfWidth p q : ℝ))| ^ (p + 2 * q) /
            ((p + 2 * q - 1).factorial : ℝ) := rfl

@[simp, grind =]
theorem centeredDiffErrorConst_apply (p q : ℕ) :
    centeredDiffErrorConst p q =
      ∑ j : Fin (2 * centeredHalfWidth p q + 1),
        |centeredDiffWeights p q j| *
          |((j : ℝ) - (centeredHalfWidth p q : ℝ))| ^ (p + 2 * q) /
            ((p + 2 * q - 1).factorial : ℝ) := rfl

/-- Non-negativity of the centered finite-difference Taylor error constant. -/
theorem centeredDiffErrorConst_nonneg (p q : ℕ) : 0 ≤ centeredDiffErrorConst p q := by
  rw [centeredDiffErrorConst_def]
  exact Finset.sum_nonneg fun j _ ↦ by positivity

/-- Leading Taylor error coefficient in the `O(h ^ symmIntAccuracyOrder M k)` expansion of
`symmIntStencilOp M k`. -/
@[expose]
noncomputable def symmIntErrorCoeff (M k : ℕ) : ℝ :=
  (((k + symmIntAccuracyOrder M k).factorial : ℝ))⁻¹ * ∑ j : Fin (2 * M + 1),
    symmIntDiffWeights ℝ M k j * symmIntStencil M j ^ (k + symmIntAccuracyOrder M k)

theorem symmIntErrorCoeff_def (M k : ℕ) :
    symmIntErrorCoeff M k =
      (((k + symmIntAccuracyOrder M k).factorial : ℝ))⁻¹ * ∑ j : Fin (2 * M + 1),
        symmIntDiffWeights ℝ M k j * symmIntStencil M j ^ (k + symmIntAccuracyOrder M k) := rfl

end Definitions

/-! ### 2. Accuracy Order Arithmetic, Stencil Symmetry, and Operator Algebra -/

section AccuracyOrderArithmetic

private lemma le_two_mul_iff_add_one_div_two_le {k M : ℕ} : (k + 1) / 2 ≤ M ↔ k ≤ 2 * M := by
  omega

/-- The centered accuracy order `symmIntAccuracyOrder M k` is always an even natural number. -/
theorem even_symmIntAccuracyOrder (M k : ℕ) : Even (symmIntAccuracyOrder M k) :=
  ⟨M - (k - 1) / 2, by simp only [symmIntAccuracyOrder_apply]; omega⟩

/-- **Parity formula for `k + symmIntAccuracyOrder M k`**: for `1 ≤ k ≤ 2 * M`, the first
non-reproduced Taylor degree is `2 * M + 2` when `k` is even and `2 * M + 1` when `k` is odd. -/
theorem add_symmIntAccuracyOrder_eq {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) :
    k + symmIntAccuracyOrder M k = if Even k then 2 * M + 2 else 2 * M + 1 := by
  by_cases hk : Even k
  · rcases hk with ⟨m, rfl⟩
    simp only [Even.add_self, ↓reduceIte, symmIntAccuracyOrder_apply]; omega
  · simp only [hk, ↓reduceIte, symmIntAccuracyOrder_apply]
    rw [Nat.even_iff] at hk; omega

theorem add_symmIntAccuracyOrder_eq_of_div_le {M k : ℕ} (hk1 : 1 ≤ k) (hkM : (k + 1) / 2 ≤ M) :
    k + symmIntAccuracyOrder M k = if Even k then 2 * M + 2 else 2 * M + 1 :=
  add_symmIntAccuracyOrder_eq hk1 (le_two_mul_iff_add_one_div_two_le.mp hkM)

theorem two_le_symmIntAccuracyOrder {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) :
    2 ≤ symmIntAccuracyOrder M k := by simp only [symmIntAccuracyOrder_apply]; omega

theorem one_le_symmIntAccuracyOrder {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) :
    1 ≤ symmIntAccuracyOrder M k :=
  Nat.one_le_of_lt (two_le_symmIntAccuracyOrder hk1 hkM)

theorem one_le_symmIntAccuracyOrder_of_div_le {M k : ℕ} (hk1 : 1 ≤ k) (hkM : (k + 1) / 2 ≤ M) :
    1 ≤ symmIntAccuracyOrder M k :=
  one_le_symmIntAccuracyOrder hk1 (le_two_mul_iff_add_one_div_two_le.mp hkM)

theorem two_mul_add_one_le_add_symmIntAccuracyOrder {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) :
    2 * M + 1 ≤ k + symmIntAccuracyOrder M k := by
  rw [add_symmIntAccuracyOrder_eq hk1 hkM]; split_ifs <;> omega

theorem two_mul_add_one_sub_le_symmIntAccuracyOrder {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) :
    2 * M + 1 - k ≤ symmIntAccuracyOrder M k := by
  have h := two_mul_add_one_le_add_symmIntAccuracyOrder hk1 hkM; omega

theorem two_mul_add_two_le_add_one_add_symmIntAccuracyOrder {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) :
    2 * M + 2 ≤ (k + 1) + symmIntAccuracyOrder M k := by
  have h := two_mul_add_one_le_add_symmIntAccuracyOrder hk1 hkM; omega

theorem two_mul_add_two_sub_le_add_one_symmIntAccuracyOrder {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) :
    2 * M + 2 - k ≤ 1 + symmIntAccuracyOrder M k := by
  have h := two_mul_add_two_le_add_one_add_symmIntAccuracyOrder hk1 hkM; omega

/-- At half-width `M = centeredHalfWidth p q`, `symmIntAccuracyOrder M p = 2 * q`. -/
theorem symmIntAccuracyOrder_centeredHalfWidth (p q : ℕ) :
    symmIntAccuracyOrder (centeredHalfWidth p q) p = 2 * q := by
  simp only [symmIntAccuracyOrder_apply, centeredHalfWidth_apply]; omega

/-- For `1 ≤ p` and `1 ≤ q`, `p ≤ 2 * centeredHalfWidth p q`. -/
theorem le_two_mul_centeredHalfWidth {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p ≤ 2 * centeredHalfWidth p q := by rw [centeredHalfWidth_def]; omega

end AccuracyOrderArithmetic

section StencilAndSymmetry

/-- The center node of `symmIntStencilRing K M` equals `0`. -/
@[grind =]
theorem symmIntStencilRing_center (K : Type*) [Ring K] (M : ℕ) :
    symmIntStencilRing K M (symmIntCenter M) = 0 := by
  simp only [symmIntStencilRing_apply, val_symmIntCenter, sub_self]

/-- The center node of `symmIntStencil M` equals `0`. -/
@[grind =]
theorem symmIntStencil_center (M : ℕ) : symmIntStencil M (symmIntCenter M) = 0 :=
  symmIntStencilRing_center ℝ M

/-- Injectivity of `symmIntStencilRing K M` over any characteristic-zero ring `K`. -/
theorem symmIntStencilRing_injective {K : Type*} [Ring K] [CharZero K] (M : ℕ) :
    Function.Injective (symmIntStencilRing K M) := by
  intro i j hij
  simp only [symmIntStencilRing_apply, sub_left_inj, Nat.cast_inj] at hij
  exact Fin.ext hij

/-- The symmetric integer stencil `symmIntStencil M` is injective for every `M : ℕ`. -/
theorem symmIntStencil_injective (M : ℕ) : Function.Injective (symmIntStencil M) :=
  symmIntStencilRing_injective M

/-- Reversing the index `i ↦ Fin.rev i` negates the symmetric integer stencil node in `K`. -/
theorem symmIntStencilRing_rev (K : Type*) [Ring K] (M : ℕ) (i : Fin (2 * M + 1)) :
    symmIntStencilRing K M (Fin.rev i) = -symmIntStencilRing K M i := by
  simp only [symmIntStencilRing_apply, Fin.val_rev]
  have hi : (i : ℕ) ≤ 2 * M := Nat.lt_succ_iff.mp i.isLt
  rw [show 2 * M + 1 - ((i : ℕ) + 1) = 2 * M - (i : ℕ) by omega, Nat.cast_sub hi,
    Nat.cast_mul, Nat.cast_ofNat, two_mul]
  abel

/-- Precomposing `symmIntStencilRing K M` with `Fin.revPerm` scales the node vector by `-1`. -/
theorem symmIntStencilRing_comp_revPerm (K : Type*) [Ring K] (M : ℕ) :
    symmIntStencilRing K M ∘ ⇑Fin.revPerm = (-1 : K) • symmIntStencilRing K M := by
  ext i
  rw [Function.comp_apply, Fin.revPerm_apply, symmIntStencilRing_rev, Pi.smul_apply, smul_eq_mul,
    neg_one_mul]

/-- Reversing the index `i ↦ Fin.rev i` negates the symmetric integer stencil node. -/
theorem symmIntStencil_rev (M : ℕ) (i : Fin (2 * M + 1)) :
    symmIntStencil M (Fin.rev i) = -symmIntStencil M i :=
  symmIntStencilRing_rev ℝ M i

/-- Precomposing `symmIntStencil M` with `Fin.revPerm` scales the node vector by `-1`. -/
theorem symmIntStencil_comp_revPerm (M : ℕ) :
    symmIntStencil M ∘ ⇑Fin.revPerm = (-1 : ℝ) • symmIntStencil M :=
  symmIntStencilRing_comp_revPerm ℝ M

/-- Centered finite-difference weights of derivative order `k > 2 * M` vanish identically. -/
theorem symmIntDiffWeights_eq_zero_of_lt {K : Type*} [Field K] [CharZero K]
    {M k : ℕ} (hk : 2 * M < k) (j : Fin (2 * M + 1)) :
    symmIntDiffWeights K M k j = 0 := by
  have hcard : Fintype.card (Fin (2 * M + 1)) ≤ k := by rw [Fintype.card_fin]; omega
  rw [symmIntDiffWeights_apply,
    fornbergDiffMatrix_eq_zero_of_card_le (symmIntStencilRing_injective (K := K) M) hcard,
    Matrix.zero_apply]

/-- Reflection parity of field-polymorphic centered finite-difference weights: reversing indices
multiplies `symmIntDiffWeights K M k` by `(-1 : K) ^ k`. -/
theorem symmIntDiffWeights_rev {K : Type*} [Field K] [CharZero K]
    (M k : ℕ) (j : Fin (2 * M + 1)) :
    symmIntDiffWeights K M k (Fin.rev j) = (-1 : K) ^ k * symmIntDiffWeights K M k j := by
  have hrev := fornbergDiffMatrix_comp_equiv
    (symmIntStencilRing K M) Fin.revPerm k (symmIntCenter M) j
  simp only [Fin.revPerm_apply, rev_symmIntCenter] at hrev
  rw [symmIntStencilRing_comp_revPerm,
    fornbergDiffMatrix_smul (symmIntStencilRing_injective (K := K) M)
      (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) k,
    Matrix.smul_apply, smul_eq_mul, inv_neg, inv_one] at hrev
  simpa only [symmIntDiffWeights_apply] using hrev.symm

/-- Reflection parity of centered finite-difference weights: reversing indices multiplies
`centeredDiffWeights p q` by `(-1 : ℝ) ^ p`. -/
theorem centeredDiffWeights_symm (p q : ℕ) (j : Fin (2 * centeredHalfWidth p q + 1)) :
    centeredDiffWeights p q (Fin.rev j) = (-1 : ℝ) ^ p * centeredDiffWeights p q j :=
  symmIntDiffWeights_rev (centeredHalfWidth p q) p j

/-- Zeroth-order centered weights sum to `1`. -/
theorem sum_symmIntDiffWeights_zero {K : Type*} [Field K] [CharZero K] (M : ℕ) :
    ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M 0 j = 1 := by
  simpa only [symmIntDiffWeights_apply] using
    fornbergDiffMatrix_row_sum_zero (symmIntStencilRing_injective (K := K) M) (symmIntCenter M)

/-- Positive-order centered weights sum to `0`. -/
theorem sum_symmIntDiffWeights_eq_zero_of_pos {K : Type*} [Field K] [CharZero K]
    {M k : ℕ} (hk : 0 < k) :
    ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j = 0 := by
  simpa only [symmIntDiffWeights_apply] using
    fornbergDiffMatrix_row_sum_pos (symmIntStencilRing_injective (K := K) M) hk (symmIntCenter M)

/-- For every odd derivative order `k`, the center weight of `symmIntDiffWeights K M k` vanishes. -/
theorem symmIntDiffWeights_center_of_odd {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : Odd k) (M : ℕ) :
    symmIntDiffWeights K M k (symmIntCenter M) = 0 := by
  have hsym := symmIntDiffWeights_rev (K := K) M k (symmIntCenter M)
  rw [rev_symmIntCenter M, hk.neg_one_pow, neg_one_mul] at hsym
  have htwo : (2 : K) * symmIntDiffWeights K M k (symmIntCenter M) = 0 := by
    calc (2 : K) * _ = _ + _ := two_mul _
      _ = _ + (-_) := by nth_rw 2 [hsym]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- For every odd derivative order `p`, the center weight of `centeredDiffWeights p q` vanishes. -/
theorem centeredDiffWeights_center_of_odd {p : ℕ} (hp : Odd p) (q : ℕ) :
    centeredDiffWeights p q
      ⟨centeredHalfWidth p q, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ two_pos)⟩ = 0 :=
  symmIntDiffWeights_center_of_odd hp (centeredHalfWidth p q)

end StencilAndSymmetry

section Linearity

section FieldModule

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

theorem symmIntStencilOpOn_zero_vec (M k : ℕ) (h : K) :
    symmIntStencilOpOn K M k h (0 : Fin (2 * M + 1) → E) = 0 := by simp

theorem symmIntStencilOpOn_zero_step (M : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (2 * M + 1) → E) : symmIntStencilOpOn K M k (0 : K) v = 0 := by
  rw [symmIntStencilOpOn_apply, zpow_neg, zpow_natCast, zero_pow (Nat.ne_of_gt hk),
    inv_zero, zero_smul]

theorem symmIntStencilOpOn_add (M k : ℕ) (h : K) (u v : Fin (2 * M + 1) → E) :
    symmIntStencilOpOn K M k h (u + v) =
      symmIntStencilOpOn K M k h u + symmIntStencilOpOn K M k h v := by
  simp only [symmIntStencilOpOn_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem symmIntStencilOpOn_neg (M k : ℕ) (h : K) (v : Fin (2 * M + 1) → E) :
    symmIntStencilOpOn K M k h (-v) = -symmIntStencilOpOn K M k h v := by
  simp only [symmIntStencilOpOn_apply, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

theorem symmIntStencilOpOn_sub (M k : ℕ) (h : K) (u v : Fin (2 * M + 1) → E) :
    symmIntStencilOpOn K M k h (u - v) =
      symmIntStencilOpOn K M k h u - symmIntStencilOpOn K M k h v := by
  simp only [symmIntStencilOpOn_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem symmIntStencilOpOn_smul (M k : ℕ) (h c : K) (v : Fin (2 * M + 1) → E) :
    symmIntStencilOpOn K M k h (c • v) = c • symmIntStencilOpOn K M k h v := by
  simp only [symmIntStencilOpOn_apply, Pi.smul_apply]
  have hsum :
      (∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j • (c • v j)) =
        c • ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j • v j := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  rw [hsum, smul_comm]

theorem symmIntStencilOpOn_sum {ι : Type*} (s : Finset ι) (M k : ℕ) (h : K)
    (f : ι → Fin (2 * M + 1) → E) :
    symmIntStencilOpOn K M k h (fun j ↦ ∑ i ∈ s, f i j) =
      ∑ i ∈ s, symmIntStencilOpOn K M k h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfn : (fun j ↦ ∑ i ∈ insert a s, f i j) = f a + fun j ↦ ∑ i ∈ s, f i j :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hfn, symmIntStencilOpOn_add, ih, Finset.sum_insert ha]

theorem symmIntStencilOpOn_smul_const (M k : ℕ) (h : K) (u : Fin (2 * M + 1) → K) (e : E) :
    symmIntStencilOpOn K M k h (fun j ↦ u j • e) =
      (h ^ (-(k : ℤ)) * ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j * u j) • e := by
  rw [symmIntStencilOpOn_apply, mul_smul, Finset.sum_smul]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm

theorem linearMap_symmIntStencilOpOn (L : E →ₗ[K] F) (M k : ℕ) (h : K)
    (v : Fin (2 * M + 1) → E) :
    L (symmIntStencilOpOn K M k h v) = symmIntStencilOpOn K M k h (fun j ↦ L (v j)) := by
  simp [symmIntStencilOpOn_apply, map_sum]

theorem symmIntStencilOpOn_eq_zero_of_lt [CharZero K] {M k : ℕ} (hk : 2 * M < k)
    (h : K) (v : Fin (2 * M + 1) → E) :
    symmIntStencilOpOn K M k h v = 0 := by
  rw [symmIntStencilOpOn_apply]
  simp only [symmIntDiffWeights_eq_zero_of_lt (K := K) hk, zero_smul, Finset.sum_const_zero,
    smul_zero]

/-- **Step-reflection invariance**: negating `h ↦ -h` while reversing `j ↦ v j.rev` leaves
`symmIntStencilOpOn K M k` unchanged over any characteristic-zero field `K`. -/
theorem symmIntStencilOpOn_neg_step [CharZero K] (M k : ℕ) (h : K) (v : Fin (2 * M + 1) → E) :
    symmIntStencilOpOn K M k (-h) (fun j ↦ v j.rev) = symmIntStencilOpOn K M k h v := by
  rw [symmIntStencilOpOn_apply, symmIntStencilOpOn_apply]
  have hrev :
      (∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j • v j.rev) =
        (-1 : K) ^ k • ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j • v j := calc
    _ = ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j.rev • v j := by
          simpa using Equiv.sum_comp Fin.revPerm
            (fun j : Fin (2 * M + 1) ↦ symmIntDiffWeights K M k j.rev • v j)
    _ = ∑ j : Fin (2 * M + 1), ((-1 : K) ^ k * symmIntDiffWeights K M k j) • v j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [symmIntDiffWeights_rev]
    _ = (-1 : K) ^ k • ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j • v j := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
  have hpow : (-h) ^ (-(k : ℤ)) = (-1 : K) ^ k * h ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_eq_neg_one_mul, mul_pow, mul_inv,
      ← inv_pow, inv_neg, inv_one]
  have hsign : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hrev, hpow, smul_smul]; congr 1
  calc (-1 : K) ^ k * h ^ (-(k : ℤ)) * (-1 : K) ^ k
      = ((-1 : K) ^ k * (-1 : K) ^ k) * h ^ (-(k : ℤ)) := by ring
    _ = h ^ (-(k : ℤ)) := by rw [hsign, one_mul]

end FieldModule

section RealModule

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Bundled `ℝ`-linear map version of `NumericalAnalysis.symmIntStencilOp`. -/
@[expose]
noncomputable def symmIntStencilOpLinearMap (M k : ℕ) (h : ℝ) :
    (Fin (2 * M + 1) → E) →ₗ[ℝ] E where
  toFun := symmIntStencilOp M k h
  map_add' := symmIntStencilOpOn_add M k h
  map_smul' c v := by rw [RingHom.id_apply]; exact symmIntStencilOpOn_smul M k h c v

@[simp, grind =]
theorem symmIntStencilOpLinearMap_apply (M k : ℕ) (h : ℝ) (v : Fin (2 * M + 1) → E) :
    symmIntStencilOpLinearMap M k h v = symmIntStencilOp M k h v := rfl

theorem continuousLinearMap_symmIntStencilOp [TopologicalSpace E] [TopologicalSpace F]
    (L : E →L[ℝ] F) (M k : ℕ) (h : ℝ) (v : Fin (2 * M + 1) → E) :
    L (symmIntStencilOp M k h v) = symmIntStencilOp M k h (fun j ↦ L (v j)) :=
  linearMap_symmIntStencilOpOn L.toLinearMap M k h v

/-- Vanishing of `centeredDiffOp p q h` on the zero grid sequence. -/
theorem centeredDiffOp_zero (p q : ℕ) (h : ℝ) :
    centeredDiffOp p q h (0 : ℤ → E) = 0 := by simp

/-- Additivity of `centeredDiffOp p q h` on grid sequences `ℤ → E`. -/
theorem centeredDiffOp_add (p q : ℕ) (h : ℝ) (g₁ g₂ : ℤ → E) :
    centeredDiffOp p q h (g₁ + g₂) = centeredDiffOp p q h g₁ + centeredDiffOp p q h g₂ := by
  simp only [centeredDiffOp_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Subtractivity of `centeredDiffOp p q h` on grid sequences `ℤ → E`. -/
theorem centeredDiffOp_sub (p q : ℕ) (h : ℝ) (g₁ g₂ : ℤ → E) :
    centeredDiffOp p q h (g₁ - g₂) = centeredDiffOp p q h g₁ - centeredDiffOp p q h g₂ := by
  simp only [centeredDiffOp_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `centeredDiffOp p q h` on grid sequences `ℤ → E`. -/
theorem centeredDiffOp_smul (p q : ℕ) (h c : ℝ) (g : ℤ → E) :
    centeredDiffOp p q h (c • g) = c • centeredDiffOp p q h g := by
  simp only [centeredDiffOp_def, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]

/-- Grid sampling turns `centeredDiffOp p q h` into `symmIntStencilOp` on shifted stencil nodes. -/
theorem centeredDiffOp_gridSample_eq_symmIntStencilOp (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredDiffOp p q h (gridSample a h u) =
      symmIntStencilOp (centeredHalfWidth p q) p h
        (fun j ↦ u (a + symmIntStencil (centeredHalfWidth p q) j * h)) := by
  rw [centeredDiffOp_def, symmIntStencilOp_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjM : (((j : ℤ) - (centeredHalfWidth p q : ℤ) : ℤ) : ℝ) =
      symmIntStencil (centeredHalfWidth p q) j := by
    rw [symmIntStencil_apply]; push_cast; rfl
  simp only [gridSample_apply, hjM, centeredDiffWeights]

/-- Constant functions are annihilated by `centeredDiffOp p q h (gridSample a h _)` for `p ≥ 1`. -/
theorem centeredDiffOp_gridSample_const {p : ℕ} (hp : 1 ≤ p) (q : ℕ) (h : ℝ) (c : E) (a : ℝ) :
    centeredDiffOp p q h (gridSample a h (fun _ ↦ c)) = 0 := by
  rw [centeredDiffOp_gridSample_eq_symmIntStencilOp, symmIntStencilOp_apply, ← Finset.sum_smul,
    sum_symmIntDiffWeights_eq_zero_of_pos (K := ℝ) (Nat.pos_of_ne_zero (by omega)),
    zero_smul, smul_zero]

/-- Step-sign invariance of `centeredDiffOp p q h (gridSample a h u)`. -/
theorem centeredDiffOp_gridSample_neg_step (p q : ℕ) (h : ℝ) (u : ℝ → E) (a : ℝ) :
    centeredDiffOp p q (-h) (gridSample a (-h) u) = centeredDiffOp p q h (gridSample a h u) := by
  rw [centeredDiffOp_gridSample_eq_symmIntStencilOp, centeredDiffOp_gridSample_eq_symmIntStencilOp]
  have hrev :
      (fun j ↦ u (a + symmIntStencil (centeredHalfWidth p q) j * (-h))) =
        fun j ↦ u (a + symmIntStencil (centeredHalfWidth p q) j.rev * h) := by
    ext j; rw [symmIntStencil_rev, neg_mul_comm]
  rw [hrev]
  exact symmIntStencilOpOn_neg_step (K := ℝ) (centeredHalfWidth p q) p h
    (fun j ↦ u (a + symmIntStencil (centeredHalfWidth p q) j * h))

end RealModule

end Linearity

/-! ### 3. Algebraic Moment Exactness, Superconvergence, and Polynomial Reproduction -/

section MomentAndPolynomialExactness

private theorem iterate_smul_poly {K : Type*} [CommSemiring K] (k : ℕ) (c : K) (q : K[X]) :
    Polynomial.derivative^[k] (c • q) = c • Polynomial.derivative^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul,
        Function.iterate_succ_apply']

private theorem derivative_iterate_X_pow_eval_zero {K : Type*} [CommSemiring K] (k m : ℕ) :
    (Polynomial.derivative^[k] (Polynomial.X ^ m : K[X])).eval 0 =
      if m = k then (k.factorial : K) else 0 := by
  induction k generalizing m with
  | zero => cases m <;> simp
  | succ k ih =>
      cases m with
      | zero => simp [Function.iterate_succ_apply]
      | succ m =>
          rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
            Polynomial.C_mul', iterate_smul_poly, Polynomial.eval_smul, ih m, smul_eq_mul]
          by_cases hmk : m = k
          · subst hmk; simp [Nat.factorial_succ]
          · simp [hmk]

/-- **Monomial reproduction up to degree `2 * M`**: for every `[Field K] [CharZero K]` and
`m ≤ 2 * M`, contracting `symmIntDiffWeights K M k` with `(symmIntStencilRing K M j) ^ m` yields
`k!` when `m = k` and `0` otherwise. -/
theorem sum_symmIntDiffWeights_mul_pow {K : Type*} [Field K] [CharZero K]
    {M k m : ℕ} (hm : m ≤ 2 * M) :
    ∑ j : Fin (2 * M + 1),
      symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ m =
        if m = k then (k.factorial : K) else 0 := by
  have hdeg : (Polynomial.X ^ m : K[X]).degree < Fintype.card (Fin (2 * M + 1)) := by
    rw [Polynomial.degree_X_pow, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hm)
  have heval := fornbergDiffMatrix_mulVec_eval (symmIntStencilRing_injective (K := K) M) k
    (Polynomial.X ^ m) hdeg (symmIntCenter M)
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_pow, Polynomial.eval_X,
    symmIntStencilRing_center, derivative_iterate_X_pow_eval_zero] at heval
  simpa only [symmIntDiffWeights_apply] using heval

/-- **Odd-parity moment cancellation**: whenever `k + m` is odd, the `m`-th discrete moment of
`symmIntDiffWeights K M k` vanishes identically over any `[Field K] [CharZero K]`. -/
theorem sum_symmIntDiffWeights_mul_pow_of_odd_add {K : Type*} [Field K] [CharZero K]
    {M k m : ℕ} (hodd : Odd (k + m)) :
    ∑ j : Fin (2 * M + 1),
      symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ m = 0 := by
  let S : K :=
    ∑ j : Fin (2 * M + 1), symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ m
  have hneg : S = -S := calc
    S = ∑ j : Fin (2 * M + 1),
          symmIntDiffWeights K M k (Fin.rev j) * (symmIntStencilRing K M (Fin.rev j)) ^ m := by
        dsimp only [S]; simp_rw [← Fin.revPerm_apply]
        exact (Equiv.sum_comp Fin.revPerm (fun j ↦
          symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ m)).symm
    _ = ∑ j : Fin (2 * M + 1),
          (-1 : K) ^ (k + m) *
            (symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ m) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [symmIntDiffWeights_rev, symmIntStencilRing_rev, neg_eq_neg_one_mul, mul_pow, pow_add]
        ring
    _ = (-1 : K) ^ (k + m) * S := by rw [← Finset.mul_sum]
    _ = -S := by rw [hodd.neg_one_pow, neg_one_mul]
  have htwo : (2 : K) * S = 0 := by
    calc (2 : K) * S = S + S := two_mul S
      _ = S + -S := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel S
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Even-`k` parity superconvergence at `m = 2 * M + 1`**: when `k` is even, the `(2 * M + 1)`-th
monomial moment of `symmIntDiffWeights K M k` vanishes identically beyond degree `2 * M`. -/
theorem sum_symmIntDiffWeights_mul_pow_two_mul_add_one {K : Type*} [Field K] [CharZero K]
    {M k : ℕ} (hk : Even k) :
    ∑ j : Fin (2 * M + 1),
      symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ (2 * M + 1) = 0 := by
  obtain ⟨r, rfl⟩ := hk
  exact sum_symmIntDiffWeights_mul_pow_of_odd_add ⟨r + M, by omega⟩

/-- **Unified monomial exactness below `k + symmIntAccuracyOrder M k`**: for `1 ≤ k ≤ 2 * M` and
`m < k + symmIntAccuracyOrder M k`, the `m`-th monomial moment equals `k!` if `m = k` and `0`
otherwise over any `[Field K] [CharZero K]`. -/
theorem sum_symmIntDiffWeights_mul_pow_of_lt {K : Type*} [Field K] [CharZero K]
    {M k m : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M)
    (hm : m < k + symmIntAccuracyOrder M k) :
    ∑ j : Fin (2 * M + 1),
      symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ m =
        if m = k then (k.factorial : K) else 0 := by
  rcases le_or_gt m (2 * M) with hm_le | hm_gt
  · exact sum_symmIntDiffWeights_mul_pow hm_le
  · rw [add_symmIntAccuracyOrder_eq hk1 hkM] at hm
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte] at hm
      have hm_eq : m = 2 * M + 1 := by omega
      subst hm_eq
      simp only [show 2 * M + 1 ≠ k by omega, ↓reduceIte]
      exact sum_symmIntDiffWeights_mul_pow_two_mul_add_one hk
    · simp only [hk, ↓reduceIte] at hm; omega

/-- **Exact polynomial differentiation on the symmetric stencil**: for `1 ≤ k ≤ 2 * M` and any
`P : K[X]` with `P.degree < k + symmIntAccuracyOrder M k`, `symmIntDiffWeights K M k` computes
`(∂^k P)(0)` over any `[Field K] [CharZero K]`. -/
theorem sum_symmIntDiffWeights_eval {K : Type*} [Field K] [CharZero K]
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) (P : K[X])
    (hP : P.degree < k + symmIntAccuracyOrder M k) :
    ∑ j : Fin (2 * M + 1),
      symmIntDiffWeights K M k j * P.eval (symmIntStencilRing K M j) =
        (Polynomial.derivative^[k] P).eval 0 := by
  set N : ℕ := k + symmIntAccuracyOrder M k
  have hpoly : ∀ t : K, P.eval t = ∑ m ∈ Finset.range N, P.coeff m * t ^ m := by
    intro t
    by_cases hP0 : P = 0
    · subst hP0; simp
    · have hnat : P.natDegree < N := by
        rw [Polynomial.degree_eq_natDegree hP0] at hP; exact WithBot.coe_lt_coe.mp hP
      exact Polynomial.eval_eq_sum_range' hnat t
  simp_rw [hpoly, Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap :
      (∑ m ∈ Finset.range N, ∑ j : Fin (2 * M + 1),
        symmIntDiffWeights K M k j * (P.coeff m * (symmIntStencilRing K M j) ^ m)) =
      ∑ m ∈ Finset.range N, P.coeff m * (if m = k then (k.factorial : K) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    calc ∑ j : Fin (2 * M + 1),
          symmIntDiffWeights K M k j * (P.coeff m * (symmIntStencilRing K M j) ^ m)
        = P.coeff m * ∑ j : Fin (2 * M + 1),
            symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = P.coeff m * (if m = k then (k.factorial : K) else 0) := by
          rw [sum_symmIntDiffWeights_mul_pow_of_lt hk1 hkM (Finset.mem_range.mp hm)]
  rw [hswap]
  have hk_mem : k ∈ Finset.range N := by
    have hω := one_le_symmIntAccuracyOrder hk1 hkM; exact Finset.mem_range.mpr (by dsimp [N]; omega)
  rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk]) (fun hnot ↦ absurd hk_mem hnot)]
  simp only [↓reduceIte]
  by_cases hP0 : P = 0
  · subst hP0; simp [Function.iterate_fixed Polynomial.derivative_zero k]
  · have hnat : P.natDegree < N := by
      rw [Polynomial.degree_eq_natDegree hP0] at hP; exact WithBot.coe_lt_coe.mp hP
    have hlin : ∀ r : ℕ,
        Polynomial.derivative^[r] (∑ m ∈ Finset.range N,
          Polynomial.C (P.coeff m) * Polynomial.X ^ m) =
        ∑ m ∈ Finset.range N,
          P.coeff m • Polynomial.derivative^[r] (Polynomial.X ^ m : K[X]) := fun r ↦ by
      induction r with
      | zero => simp [Polynomial.C_mul']
      | succ r ihr =>
          rw [Function.iterate_succ_apply', ihr, map_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [Polynomial.derivative_smul, Function.iterate_succ_apply']
    have hpoly_eq : P = ∑ m ∈ Finset.range N, Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using P.as_sum_range' N hnat
    symm; conv_lhs => rw [hpoly_eq, hlin k, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single k
      (fun m _ hmk ↦ by simp [derivative_iterate_X_pow_eval_zero, hmk])
      (fun hnot ↦ absurd hk_mem hnot),
      Polynomial.eval_smul, derivative_iterate_X_pow_eval_zero, ite_eq_left_iff.mpr (by tauto),
      smul_eq_mul]

/-- **Moment exactness up to degree `< p + 2 * q`**: for `1 ≤ p`, `1 ≤ q`, and `r < p + 2 * q`,
the centered weights differentiate `(· - M)^r` at `0` to `p!` if `r = p` and `0` otherwise. -/
theorem sum_centeredDiffWeights_mul_pow {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : r < p + 2 * q) :
    ∑ j : Fin (2 * centeredHalfWidth p q + 1),
      centeredDiffWeights p q j * ((j : ℝ) - (centeredHalfWidth p q : ℝ)) ^ r =
        if r = p then (p.factorial : ℝ) else 0 := by
  have hr' : r < p + symmIntAccuracyOrder (centeredHalfWidth p q) p := by
    rwa [symmIntAccuracyOrder_centeredHalfWidth p q]
  exact sum_symmIntDiffWeights_mul_pow_of_lt (K := ℝ) hp (le_two_mul_centeredHalfWidth hp hq) hr'

/-- **Algebraic polynomial exactness on `E`-valued polynomials** over `[Field K] [CharZero K]`. -/
theorem symmIntStencilOpOn_sum_pow_smul {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] {M k d : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M)
    (hd : d < k + symmIntAccuracyOrder M k) {h : K} (hh : h ≠ 0) (t₀ : K) (c : ℕ → E) :
    symmIntStencilOpOn K M k h
        (fun j ↦ ∑ m ∈ Finset.range (d + 1),
          ((t₀ + symmIntStencilRing K M j * h) - t₀) ^ m • c m) =
      if k ≤ d then (k.factorial : K) • c k else 0 := by
  rw [symmIntStencilOpOn_sum]
  have hterm : ∀ m ∈ Finset.range (d + 1),
      symmIntStencilOpOn K M k h
          (fun j ↦ ((t₀ + symmIntStencilRing K M j * h) - t₀) ^ m • c m) =
        if m = k then (k.factorial : K) • c k else 0 := by
    intro m hm
    have hm_lt : m < k + symmIntAccuracyOrder M k :=
      lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hd
    have hsub :
        (fun j : Fin (2 * M + 1) ↦ ((t₀ + symmIntStencilRing K M j * h) - t₀) ^ m • c m) =
          fun j : Fin (2 * M + 1) ↦ (h ^ m * (symmIntStencilRing K M j) ^ m) • c m := by
      ext j; rw [add_sub_cancel_left, mul_pow, mul_comm]
    rw [hsub, symmIntStencilOpOn_smul_const]
    have hpull :
        (∑ j : Fin (2 * M + 1),
          symmIntDiffWeights K M k j * (h ^ m * (symmIntStencilRing K M j) ^ m)) =
          h ^ m * ∑ j : Fin (2 * M + 1),
            symmIntDiffWeights K M k j * (symmIntStencilRing K M j) ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, sum_symmIntDiffWeights_mul_pow_of_lt hk1 hkM hm_lt]
    by_cases hmk : m = k
    · subst hmk
      have hpow : h ^ (-(m : ℤ)) * h ^ m = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hh)]
      simp only [↓reduceIte, ← mul_assoc, hpow, one_mul]
    · simp [hmk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) h)]
    simp
  · simp only [hkd, ↓reduceIte]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have := Finset.mem_range.mp hm; simp [show m ≠ k by omega]

private lemma iteratedDeriv_sub_const_pow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k m : ℕ) (t₀ : ℝ) (e : E) :
    iteratedDeriv k (fun t : ℝ ↦ (t - t₀) ^ m • e) t₀ =
      if m = k then (k.factorial : ℝ) • e else 0 := by
  have hcont : ContDiffAt ℝ k (fun t : ℝ ↦ (t - t₀) ^ m) t₀ := by fun_prop
  have hsmul : iteratedDeriv k (fun t : ℝ ↦ (t - t₀) ^ m • e) t₀ =
      iteratedDeriv k (fun t : ℝ ↦ (t - t₀) ^ m) t₀ • e := by
    simpa only [iteratedDerivWithin_univ] using
      iteratedDerivWithin_smul_const (Set.mem_univ t₀) uniqueDiffOn_univ hcont.contDiffWithinAt e
  have hpoly : (fun t : ℝ ↦ (t - t₀) ^ m) =
      fun t : ℝ ↦ ((Polynomial.X - Polynomial.C t₀) ^ m : ℝ[X]).eval t := by ext t; simp
  rw [hsmul, hpoly, iteratedDeriv_polynomial_eval]
  have hcomp : ∀ (r : ℕ) (q : ℝ[X]),
      Polynomial.derivative^[r] (q.comp (Polynomial.X - Polynomial.C t₀)) =
        (Polynomial.derivative^[r] q).comp (Polynomial.X - Polynomial.C t₀) := fun r q ↦ by
    induction r generalizing q with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply, Polynomial.derivative_comp, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
          ← Function.iterate_succ_apply]
  have hX : ((Polynomial.X - Polynomial.C t₀) ^ m : ℝ[X]) =
      (Polynomial.X ^ m : ℝ[X]).comp (Polynomial.X - Polynomial.C t₀) := by simp
  rw [hX, hcomp, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, derivative_iterate_X_pow_eval_zero]
  split_ifs <;> simp

/-- **Analytic polynomial exactness on `E`-valued polynomials**: for `1 ≤ k ≤ 2 * M`, `h ≠ 0`,
and every polynomial `y(t) = ∑ m ∈ Finset.range (d + 1), (t - t₀) ^ m • c m` of degree
`d < k + symmIntAccuracyOrder M k`, `symmIntStencilOp M k h` equals `iteratedDeriv k y t₀`. -/
theorem symmIntStencilOp_eq_iteratedDeriv_sum_pow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M k d : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M)
    (hd : d < k + symmIntAccuracyOrder M k) {h : ℝ} (hh : h ≠ 0) (t₀ : ℝ) (c : ℕ → E) :
    symmIntStencilOp M k h
        (fun j ↦ ∑ m ∈ Finset.range (d + 1),
          ((t₀ + symmIntStencil M j * h) - t₀) ^ m • c m) =
      iteratedDeriv k (fun t : ℝ ↦ ∑ m ∈ Finset.range (d + 1), (t - t₀) ^ m • c m) t₀ := by
  simp only [symmIntStencilOp, symmIntStencil]
  rw [symmIntStencilOpOn_sum_pow_smul hk1 hkM hd hh t₀ c]
  have hsum :
      iteratedDeriv k (fun t : ℝ ↦ ∑ m ∈ Finset.range (d + 1), (t - t₀) ^ m • c m) t₀ =
        ∑ m ∈ Finset.range (d + 1), iteratedDeriv k (fun t ↦ (t - t₀) ^ m • c m) t₀ := by
    simpa only [iteratedDerivWithin_univ] using
      iteratedDerivWithin_fun_sum (Set.mem_univ t₀) uniqueDiffOn_univ
        (fun m _ ↦ (by fun_prop :
          ContDiffAt ℝ k (fun t : ℝ ↦ (t - t₀) ^ m • c m) t₀).contDiffWithinAt)
  rw [hsum]; simp_rw [iteratedDeriv_sub_const_pow_smul]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte]; symm
    rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) h)]
    simp
  · simp only [hkd, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun m hm ↦ by
      have := Finset.mem_range.mp hm; simp [show m ≠ k by omega]

/-- **Taylor polynomial reproduction on arbitrary sets**: for `1 ≤ p`, `1 ≤ q`, and `h ≠ 0`,
`centeredDiffOp p q h` reproduces `iteratedDerivWithin p u s a` when applied to the grid sample of
`taylorWithinEval u (p + 2 * q - 1) s a`. -/
theorem centeredDiffOp_gridSample_taylorWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (s : Set ℝ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp p q h (gridSample a h (taylorWithinEval u (p + 2 * q - 1) s a)) =
      iteratedDerivWithin p u s a := by
  have hsucc : p + 2 * q - 1 + 1 = p + 2 * q := by omega
  have hp_le : p ≤ p + 2 * q - 1 := by omega
  have hd : p + 2 * q - 1 < p + symmIntAccuracyOrder (centeredHalfWidth p q) p := by
    rw [symmIntAccuracyOrder_centeredHalfWidth]; omega
  rw [centeredDiffOp_gridSample_eq_symmIntStencilOp]
  simp_rw [taylor_within_apply, hsucc, mul_comm ((_ : ℕ) : ℝ)⁻¹, mul_smul]
  have hres := symmIntStencilOpOn_sum_pow_smul (K := ℝ) hp (le_two_mul_centeredHalfWidth hp hq)
    hd hh a (fun r ↦ (r.factorial : ℝ)⁻¹ • iteratedDerivWithin r u s a)
  simp only [symmIntStencilOp, symmIntStencil, hsucc] at hres ⊢
  rw [hres, ite_eq_left_iff.mpr (fun h ↦ absurd hp_le h), smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), one_smul]

/-- **Taylor polynomial exactness**: for `1 ≤ p`, `1 ≤ q`, and `h ≠ 0`, `centeredDiffOp p q h`
applied to the degree `< p + 2 * q` Taylor polynomial `taylorWithinEval u (p + 2 * q - 1) univ a`
recovers `iteratedDeriv p u a` identically. -/
theorem centeredDiffOp_gridSample_taylor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℝ → E) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp p q h (gridSample a h (taylorWithinEval u (p + 2 * q - 1) Set.univ a)) =
      iteratedDeriv p u a := by
  simpa only [iteratedDerivWithin_univ] using
    centeredDiffOp_gridSample_taylorWithin u hp hq Set.univ a hh

end MomentAndPolynomialExactness

/-! ### 4. Low-Order Three-Node Closed-Form Formulas -/

section LowOrder

private lemma three_node_moment_system {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    symmIntDiffWeights K 1 k 0 + symmIntDiffWeights K 1 k 1 + symmIntDiffWeights K 1 k 2 =
        (if 0 = k then (k.factorial : K) else 0) ∧
      -symmIntDiffWeights K 1 k 0 + symmIntDiffWeights K 1 k 2 =
        (if 1 = k then (k.factorial : K) else 0) ∧
      symmIntDiffWeights K 1 k 0 + symmIntDiffWeights K 1 k 2 =
        (if 2 = k then (k.factorial : K) else 0) := by
  have hm0 := sum_symmIntDiffWeights_mul_pow (K := K) (M := 1) (k := k) (m := 0) (by omega)
  have hm1 := sum_symmIntDiffWeights_mul_pow (K := K) (M := 1) (k := k) (m := 1) (by omega)
  have hm2 := sum_symmIntDiffWeights_mul_pow (K := K) (M := 1) (k := k) (m := 2) (by omega)
  rw [Fin.sum_univ_three] at hm0 hm1 hm2
  have h0n : symmIntStencilRing K 1 0 = -1 := by
    simp only [symmIntStencilRing_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_sub]
  have h1n : symmIntStencilRing K 1 1 = 0 := by
    simp only [symmIntStencilRing_apply, Fin.val_one, Nat.cast_one, sub_self]
  have h2n : symmIntStencilRing K 1 2 = 1 := by
    simp only [symmIntStencilRing_apply, Fin.val_two, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [h0n, h1n, h2n] at hm0 hm1 hm2
  exact ⟨by rw [← hm0]; ring, by rw [← hm1]; ring, by rw [← hm2]; ring⟩

/-- Explicit three-node first-derivative weights `(-1/2, 0, 1/2)` over `[Field K] [CharZero K]`.
-/
theorem symmIntDiffWeights_one_one {K : Type*} [Field K] [CharZero K] (j : Fin 3) :
    symmIntDiffWeights K 1 1 j = ![-(1 / 2 : K), 0, 1 / 2] j := by
  obtain ⟨h0, h1, h2⟩ := three_node_moment_system (K := K) 1
  simp only [Nat.factorial_one, Nat.cast_one, show ¬(0 = 1) by decide,
    show ¬(2 = 1) by decide, ↓reduceIte] at h0 h1 h2
  have hw2 : symmIntDiffWeights K 1 1 2 = 1 / 2 := by
    rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0)]; linear_combination h1 + h2
  have hw0 : symmIntDiffWeights K 1 1 0 = -(1 / 2 : K) := by linear_combination h2 - hw2
  have hw1 : symmIntDiffWeights K 1 1 1 = 0 := by linear_combination h0 - h2
  fin_cases j <;> first | exact hw0 | exact hw1 | exact hw2

/-- Explicit three-node second-derivative weights `(1, -2, 1)` over `[Field K] [CharZero K]`. -/
theorem symmIntDiffWeights_one_two {K : Type*} [Field K] [CharZero K] (j : Fin 3) :
    symmIntDiffWeights K 1 2 j = ![(1 : K), -2, 1] j := by
  obtain ⟨h0, h1, h2⟩ := three_node_moment_system (K := K) 2
  simp only [Nat.factorial_two, Nat.cast_ofNat, show ¬(0 = 2) by decide,
    show ¬(1 = 2) by decide, ↓reduceIte] at h0 h1 h2
  have hw2 : symmIntDiffWeights K 1 2 2 = 1 := by
    have h2w : (2 : K) * symmIntDiffWeights K 1 2 2 = (2 : K) * 1 := by linear_combination h1 + h2
    exact mul_left_cancel₀ two_ne_zero h2w
  have hw0 : symmIntDiffWeights K 1 2 0 = 1 := by linear_combination h2 - hw2
  have hw1 : symmIntDiffWeights K 1 2 1 = -2 := by linear_combination h0 - h2
  fin_cases j <;> first | exact hw0 | exact hw1 | exact hw2

/-- Closed-form three-node first-derivative operator `(2 * h)⁻¹ • (v 2 - v 0)` over any
characteristic-zero field `K` and `K`-module `E`. -/
theorem symmIntStencilOpOn_one_one {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] (h : K) (v : Fin 3 → E) :
    symmIntStencilOpOn K 1 1 h v = (2 * h)⁻¹ • (v 2 - v 0) := by
  rw [symmIntStencilOpOn_apply, Fin.sum_univ_three, symmIntDiffWeights_one_one 0,
    symmIntDiffWeights_one_one 1, symmIntDiffWeights_one_one 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero,
    zpow_neg, zpow_natCast, pow_one, mul_inv, smul_sub]
  have h1 : (-(1 / 2 : K)) • v 0 + (1 / 2 : K) • v 2 = (1 / 2 : K) • (v 2 - v 0) := by
    rw [smul_sub, neg_smul, add_comm, sub_eq_add_neg]
  rw [h1, smul_smul, one_div, smul_sub]; module

/-- Closed-form three-node second-derivative operator `(h ^ 2)⁻¹ • (v 2 - (2 : K) • v 1 + v 0)`
over any characteristic-zero field `K` and `K`-module `E`. -/
theorem symmIntStencilOpOn_one_two {K E : Type*} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] (h : K) (v : Fin 3 → E) :
    symmIntStencilOpOn K 1 2 h v = (h ^ 2)⁻¹ • (v 2 - (2 : K) • v 1 + v 0) := by
  rw [symmIntStencilOpOn_apply, Fin.sum_univ_three, symmIntDiffWeights_one_two 0,
    symmIntDiffWeights_one_two 1, symmIntDiffWeights_one_two 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, zpow_neg,
    zpow_natCast]
  congr 1; rw [neg_smul]; module

/-- Explicit centered first-derivative weights at `(p, q) = (1, 1)`: `(-1/2, 0, 1/2)`. -/
theorem centeredDiffWeights_one_one (j : Fin 3) :
    centeredDiffWeights 1 1 j = ![-(1 / 2 : ℝ), 0, 1 / 2] j :=
  symmIntDiffWeights_one_one j

/-- Explicit centered second-derivative weights at `(p, q) = (2, 1)`: `(1, -2, 1)`. -/
theorem centeredDiffWeights_two_one (j : Fin 3) :
    centeredDiffWeights 2 1 j = ![(1 : ℝ), -2, 1] j :=
  symmIntDiffWeights_one_two j

/-- Explicit second-order centered first-difference formula at `(p, q) = (1, 1)`. -/
theorem centeredDiffOp_one_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (g : ℤ → E) :
    centeredDiffOp 1 1 h g = (2 * h)⁻¹ • (g 1 - g (-1)) := by
  rw [centeredDiffOp]; exact symmIntStencilOpOn_one_one h _

/-- Explicit second-order centered second-difference formula at `(p, q) = (2, 1)`. -/
theorem centeredDiffOp_two_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (g : ℤ → E) :
    centeredDiffOp 2 1 h g = (h ^ 2)⁻¹ • (g 1 - (2 : ℝ) • g 0 + g (-1)) := by
  rw [centeredDiffOp, symmIntStencilOp, centeredHalfWidth_two]
  exact symmIntStencilOpOn_one_two h _

end LowOrder

/-! ### 5. Uniform Taylor Remainders, Peano Expansion, and Banach-Space Consistency -/

section TaylorRemainder

/-- Operator norm bound for `symmIntStencilOp M k h` in terms of `|h|⁻¹ ^ k` and the
`|symmIntDiffWeights ℝ M k j|`-weighted nodal norms. -/
theorem norm_symmIntStencilOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M k : ℕ) (h : ℝ) (v : Fin (2 * M + 1) → E) :
    ‖symmIntStencilOp M k h v‖ ≤
      |h|⁻¹ ^ k * ∑ j : Fin (2 * M + 1), |symmIntDiffWeights ℝ M k j| * ‖v j‖ := by
  rw [symmIntStencilOp_apply, norm_smul, Real.norm_eq_abs, abs_zpow, zpow_neg, zpow_natCast,
    ← inv_pow]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans ?_)
    (pow_nonneg (inv_nonneg.mpr (abs_nonneg h)) k)
  exact Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]

private theorem norm_sub_taylorWithinEval_Icc_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {l r a x C : ℝ} {n : ℕ}
    (hlr : l < r) (hf : ContDiffOn ℝ (n + 1) f (Set.Icc l r))
    (ha : a ∈ Set.Icc l r) (hx : x ∈ Set.Icc l r)
    (hC : ∀ y ∈ Set.Icc l r, ‖iteratedDerivWithin (n + 1) f (Set.Icc l r) y‖ ≤ C) :
    ‖f x - taylorWithinEval f n (Set.Icc l r) a x‖ ≤
      C * |x - a| ^ (n + 1) / (n.factorial : ℝ) := by
  have hf' := hf.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self)
    (uniqueDiffOn_Icc hlr)
  have hderiv : ∀ t ∈ Set.Icc l r,
      HasDerivWithinAt (fun y ↦ taylorWithinEval f n (Set.Icc l r) y x)
        (((n.factorial : ℝ)⁻¹ * (x - t) ^ n) •
          iteratedDerivWithin (n + 1) f (Set.Icc l r) t) (Set.Icc l r) t :=
    fun t ht ↦ hasDerivWithinAt_taylorWithinEval_at_Icc x hlr ht hf.of_succ hf'
  have hbound : ∀ t ∈ Set.Icc l r, |x - t| ≤ |x - a| →
      ‖((n.factorial : ℝ)⁻¹ * (x - t) ^ n) • iteratedDerivWithin (n + 1) f (Set.Icc l r) t‖ ≤
        (n.factorial : ℝ)⁻¹ * |x - a| ^ n * C := fun t ht hxt ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, Nat.abs_cast]
    gcongr; exact hC t ht
  rcases le_total a x with hax | hxa
  · have hsub : Set.Icc a x ⊆ Set.Icc l r := Set.Icc_subset_Icc ha.1 hx.2
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht ↦ (hderiv t (hsub ht)).mono hsub)
      (fun t ht ↦ hbound t (hsub (Set.Ico_subset_Icc_self ht)) (by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le), abs_of_nonneg (sub_nonneg.mpr hax)]
        linarith [ht.1])) x (right_mem_Icc.mpr hax)
    simp only [taylorWithinEval_self] at hmv
    refine hmv.trans_eq ?_; rw [abs_of_nonneg (sub_nonneg.mpr hax)]; ring
  · have hsub : Set.Icc x a ⊆ Set.Icc l r := Set.Icc_subset_Icc hx.1 ha.2
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht ↦ (hderiv t (hsub ht)).mono hsub)
      (fun t ht ↦ hbound t (hsub (Set.Ico_subset_Icc_self ht)) (by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr hxa)]
        linarith [ht.2])) a (right_mem_Icc.mpr hxa)
    simp only [taylorWithinEval_self] at hmv; rw [norm_sub_rev] at hmv
    refine hmv.trans_eq ?_; rw [abs_of_nonpos (sub_nonpos.mpr hxa)]; ring

/-- **Uniform quantitative Taylor remainder bound** on `[a - δ, a + δ]` over any real normed
space `E`. -/
theorem norm_centeredDiffOp_gridSample_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {a h δ C : ℝ} (hh : 0 < |h|) (hδ : (centeredHalfWidth p q : ℝ) * |h| ≤ δ)
    (hu : ContDiffOn ℝ (p + 2 * q) u (Set.Icc (a - δ) (a + δ)))
    (hC : ∀ y ∈ Set.Icc (a - δ) (a + δ),
      ‖iteratedDerivWithin (p + 2 * q) u (Set.Icc (a - δ) (a + δ)) y‖ ≤ C) :
    ‖centeredDiffOp p q h (gridSample a h u) -
        iteratedDerivWithin p u (Set.Icc (a - δ) (a + δ)) a‖ ≤
      centeredDiffErrorConst p q * C * |h| ^ (2 * q) := by
  set M : ℕ := centeredHalfWidth p q
  let s : Set ℝ := Set.Icc (a - δ) (a + δ)
  let n : ℕ := p + 2 * q - 1
  have hM_pos : 0 < M := by dsimp [M, centeredHalfWidth]; omega
  have hδ_pos : 0 < δ := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hM_pos) hh) hδ
  have hlr : a - δ < a + δ := by linarith
  have hn_succ : n + 1 = p + 2 * q := by dsimp [n]; omega
  have hu_n : ContDiffOn ℝ (n + 1) u s := by convert hu using 1; exact_mod_cast hn_succ
  let P : ℝ → E := taylorWithinEval u n s a
  have hdiff : centeredDiffOp p q h (gridSample a h u) - iteratedDerivWithin p u s a =
      centeredDiffOp p q h (gridSample a h (fun x ↦ u x - P x)) := by
    rw [← centeredDiffOp_gridSample_taylorWithin u hp hq s a (abs_pos.mp hh), ← centeredDiffOp_sub]
    rfl
  rw [hdiff, centeredDiffOp_def, norm_smul, Real.norm_eq_abs, abs_zpow]
  simp only [gridSample_apply]
  have hnode_mem : ∀ j : Fin (2 * M + 1), a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h ∈ s := by
    intro j
    have hjM_abs : |(((j : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (M : ℝ) := by
      rw [show (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) = (j : ℝ) - (M : ℝ) by push_cast; rfl, abs_le]
      have hj_real : (j : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      constructor <;> linarith
    have hI : |(((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h| ≤ δ := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hjM_abs hh.le).trans hδ
    exact ⟨by linarith [(abs_le.mp hI).1], by linarith [(abs_le.mp hI).2]⟩
  have hsum_le :
      ‖∑ j : Fin (2 * M + 1), centeredDiffWeights p q j •
          (u (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h) -
            P (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h))‖ ≤
        ∑ j : Fin (2 * M + 1), |centeredDiffWeights p q j| *
          (C * (|((j : ℝ) - (M : ℝ))| * |h|) ^ (p + 2 * q) / ((p + 2 * q - 1).factorial : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hrem := norm_sub_taylorWithinEval_Icc_le hlr hu_n ⟨by linarith, by linarith⟩
      (hnode_mem j) (by simpa only [hn_succ] using hC)
    rw [hn_succ, add_sub_cancel_left, abs_mul] at hrem
    simpa only [P, n, show (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) = (j : ℝ) - (M : ℝ) by push_cast; rfl]
      using hrem
  have hcalc := mul_le_mul_of_nonneg_left hsum_le (zpow_nonneg (abs_nonneg h) (-(p : ℤ)))
  change |h| ^ (-(p : ℤ)) *
      ‖∑ j : Fin (2 * M + 1), centeredDiffWeights p q j •
          (u (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h) -
            P (a + (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) * h))‖ ≤ _
  refine hcalc.trans_eq ?_
  have hterm_eq : ∀ j : Fin (2 * M + 1),
      |centeredDiffWeights p q j| * (C * (|((j : ℝ) - (M : ℝ))| * |h|) ^ (p + 2 * q) /
          ((p + 2 * q - 1).factorial : ℝ)) =
        (|centeredDiffWeights p q j| * |((j : ℝ) - (M : ℝ))| ^ (p + 2 * q) /
          ((p + 2 * q - 1).factorial : ℝ)) * (C * |h| ^ (p + 2 * q)) := fun j ↦ by
    rw [mul_pow]; ring
  simp_rw [hterm_eq, ← Finset.sum_mul]
  have hpow : |h| ^ (-(p : ℤ)) * |h| ^ (p + 2 * q) = |h| ^ (2 * q) := by
    rw [zpow_neg, zpow_natCast, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p hh.ne'),
      one_mul]
  rw [← centeredDiffErrorConst_def]
  calc |h| ^ (-(p : ℤ)) * (centeredDiffErrorConst p q * (C * |h| ^ (p + 2 * q)))
      = centeredDiffErrorConst p q * C * (|h| ^ (-(p : ℤ)) * |h| ^ (p + 2 * q)) := by ring
    _ = centeredDiffErrorConst p q * C * |h| ^ (2 * q) := by rw [hpow]

/-- **Asymptotic consistency**: for `1 ≤ p`, `1 ≤ q`, and `u : ℝ → E` of class `C^{p + 2 * q}`
at `a`, `centeredDiffOp p q h (gridSample a h u) - iteratedDeriv p u a = O(h ^ (2 * q))`. -/
theorem centeredDiffOp_gridSample_sub_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a : ℝ}
    (hu : ContDiffAt ℝ (p + 2 * q) u a) :
    (fun h : ℝ ↦ centeredDiffOp p q h (gridSample a h u) - iteratedDeriv p u a) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ (2 * q)) := by
  have hu' : ContDiffAt ℝ ((p + 2 * q : ℕ) : WithTop ℕ∞) u a := by push_cast; exact hu
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu'.contDiffOn le_rfl
    (fun h ↦ absurd (WithTop.coe_inj.mp h) (ENat.natCast_ne_top _))
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let δ : ℝ := ε / 2
  have hsub : Set.Icc (a - δ) (a + δ) ⊆ U := fun y hy ↦ hε_ball <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]
    have h1 : a - δ ≤ y := hy.1
    have h2 : y ≤ a + δ := hy.2
    dsimp [δ] at h1 h2; constructor <;> linarith
  have hu_Icc : ContDiffOn ℝ (p + 2 * q) u (Set.Icc (a - δ) (a + δ)) := hU_cd.mono hsub
  have hlr : a - δ < a + δ := by dsimp [δ]; linarith
  obtain ⟨y₀, _, hy₀_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hlr.le)
    (hu_Icc.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlr)).norm
  have hderiv_eq : iteratedDerivWithin p u (Set.Icc (a - δ) (a + δ)) a = iteratedDeriv p u a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlr)
      (hu.of_le (by exact_mod_cast Nat.le_add_right p (2 * q)))
      ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hM_pos : (0 : ℝ) < (centeredHalfWidth p q : ℝ) := by
    exact_mod_cast show 0 < centeredHalfWidth p q by dsimp [centeredHalfWidth]; omega
  rw [Asymptotics.isBigO_iff]
  refine ⟨centeredDiffErrorConst p q *
    ‖iteratedDerivWithin (p + 2 * q) u (Set.Icc (a - δ) (a + δ)) y₀‖, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Metric.ball_mem_nhds 0 (div_pos (half_pos hε_pos) hM_pos))] with h (hh_ne : h ≠ 0) hball
  have hball_lt : |h| < δ / (centeredHalfWidth p q : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hball
  have hle := norm_centeredDiffOp_gridSample_sub_le hp hq (abs_pos.mpr hh_ne)
    ((lt_div_iff₀' hM_pos).mp hball_lt).le hu_Icc (fun y hy ↦ hy₀_max hy)
  rw [hderiv_eq] at hle; simpa only [Real.norm_eq_abs, norm_pow] using hle

private lemma taylor_ball_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {N : ℕ} {a : ℝ} (hu : ContDiffAt ℝ (N : ℕ) u a) :
    ∃ s : Set ℝ, UniqueDiffOn ℝ s ∧ a ∈ s ∧
      (∀ m ≤ N, iteratedDerivWithin m u s a = iteratedDeriv m u a) ∧
      (fun x : ℝ ↦ u x - taylorWithinEval u N s a x) =o[𝓝 a] (fun x : ℝ ↦ (x - a) ^ N) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hu.eventually (by simp))
  refine ⟨Metric.ball a r, Metric.isOpen_ball.uniqueDiffOn, Metric.mem_ball_self hr, ?_, ?_⟩
  · intro m hm
    exact iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
      (hu.of_le (mod_cast hm)) (Metric.mem_ball_self hr)
  · have ho := taylor_isLittleO (convex_ball a r) (Metric.mem_ball_self hr)
      (fun x hx ↦ (hball x hx).contDiffWithinAt : ContDiffOn ℝ N u (Metric.ball a r))
    rwa [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))] at ho

/-- **Peano asymptotic truncation-error expansion for centered stencils on normed spaces**: if
`y : ℝ → E` is `C ^ (k + symmIntAccuracyOrder M k)` at `t₀` with `1 ≤ k ≤ 2 * M`, subtracting
`iteratedDeriv k y t₀` and the leading `h ^ symmIntAccuracyOrder M k` Taylor moment from
`symmIntStencilOp M k h` leaves a `o(h ^ symmIntAccuracyOrder M k)` remainder on `𝓝[≠] 0`. -/
theorem symmIntStencilOp_sub_iteratedDeriv_sub_leading_isLittleO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + symmIntAccuracyOrder M k : ℕ) y t₀) :
    (fun h : ℝ ↦
      symmIntStencilOp M k h (fun j ↦ y (t₀ + symmIntStencil M j * h)) -
        iteratedDeriv k y t₀ -
        h ^ symmIntAccuracyOrder M k •
          (symmIntErrorCoeff M k • iteratedDeriv (k + symmIntAccuracyOrder M k) y t₀))
      =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ symmIntAccuracyOrder M k := by
  set ω := symmIntAccuracyOrder M k
  set N := k + ω
  have hω1 : 1 ≤ ω := one_le_symmIntAccuracyOrder hk1 hkM
  have hN1 : 1 ≤ N := by omega
  obtain ⟨s, hs_unique, ht₀, hder, htaylor_o⟩ := taylor_ball_isLittleO hy
  set R : ℝ → E := fun x ↦ y x - taylorWithinEval y N s t₀ x
  have hR_node : ∀ j : Fin (2 * M + 1),
      (fun h : ℝ ↦ symmIntDiffWeights ℝ M k j • R (t₀ + symmIntStencil M j * h))
        =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ N := fun j ↦ by
    have htend : Tendsto (fun h : ℝ ↦ t₀ + symmIntStencil M j * h) (𝓝 0) (𝓝 t₀) := by
      simpa using (by fun_prop : Continuous (fun h : ℝ ↦ t₀ + symmIntStencil M j * h)).tendsto 0
    have hbig : (fun h : ℝ ↦ ((t₀ + symmIntStencil M j * h) - t₀) ^ N) =O[𝓝 (0 : ℝ)]
        fun h : ℝ ↦ h ^ N := by
      rw [show (fun h : ℝ ↦ ((t₀ + symmIntStencil M j * h) - t₀) ^ N) =
          fun h : ℝ ↦ (symmIntStencil M j) ^ N * h ^ N by
        ext h; rw [add_sub_cancel_left, mul_pow]]
      exact (Asymptotics.isBigO_refl _ _).const_mul_left _
    exact ((htaylor_o.comp_tendsto htend).trans_isBigO hbig).const_smul_left _
  have hR_sum :
      (fun h : ℝ ↦
        ∑ j : Fin (2 * M + 1), symmIntDiffWeights ℝ M k j • R (t₀ + symmIntStencil M j * h))
        =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ N :=
    (Asymptotics.IsLittleO.sum (s := Finset.univ) fun j _ ↦ hR_node j).congr'
      (Eventually.of_forall fun h ↦ Finset.sum_apply h Finset.univ _) EventuallyEq.rfl
  have hR_scaled :
      (fun h : ℝ ↦ symmIntStencilOp M k h (fun j ↦ R (t₀ + symmIntStencil M j * h)))
        =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ ω := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [(Asymptotics.isLittleO_iff.mp hR_sum hc).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hh hh_ne
    have hhk_ne : ‖h‖ ^ k ≠ 0 := pow_ne_zero k (norm_ne_zero_iff.mpr hh_ne)
    rw [symmIntStencilOp_apply, norm_smul, Real.norm_eq_abs, abs_zpow, zpow_neg, zpow_natCast,
      ← Real.norm_eq_abs]
    calc (‖h‖ ^ k)⁻¹ *
          ‖∑ j : Fin (2 * M + 1), symmIntDiffWeights ℝ M k j • R (t₀ + symmIntStencil M j * h)‖
        ≤ (‖h‖ ^ k)⁻¹ * (c * ‖h ^ N‖) :=
          mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (pow_nonneg (norm_nonneg h) k))
      _ = (‖h‖ ^ k)⁻¹ * (c * ((‖h‖ ^ k) * ‖h ^ ω‖)) := by
          rw [show N = k + ω from rfl, pow_add, norm_mul, norm_pow]
      _ = c * ‖h ^ ω‖ := by
          rw [← mul_assoc, mul_comm (‖h‖ ^ k)⁻¹ c, mul_assoc, inv_mul_cancel_left₀ hhk_ne]
  refine hR_scaled.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh_ne : h ≠ 0)
  let PVec : Fin (2 * M + 1) → E := fun j ↦
    ∑ m ∈ Finset.range ((N - 1) + 1),
      ((t₀ + symmIntStencil M j * h) - t₀) ^ m • ((m.factorial : ℝ)⁻¹ • iteratedDeriv m y t₀)
  let LVec : Fin (2 * M + 1) → E := fun j ↦
    ((N.factorial : ℝ)⁻¹ * (symmIntStencil M j * h) ^ N) • iteratedDeriv N y t₀
  let RVec : Fin (2 * M + 1) → E := fun j ↦ R (t₀ + symmIntStencil M j * h)
  have hfun : (fun j ↦ y (t₀ + symmIntStencil M j * h)) = PVec + LVec + RVec := by
    ext j
    have hsplit : taylorWithinEval y N s t₀ (t₀ + symmIntStencil M j * h) = PVec j + LVec j := by
      dsimp only [PVec, LVec]
      rw [taylor_within_apply, Finset.sum_range_succ, Nat.sub_add_cancel hN1]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hder m (le_of_lt (Finset.mem_range.mp hm)), mul_comm ((m.factorial : ℝ)⁻¹), mul_smul]
      · rw [hder N le_rfl, add_sub_cancel_left]
    simp only [Pi.add_apply, RVec, R]; rw [hsplit]; abel
  have hpoly : symmIntStencilOp M k h PVec = iteratedDeriv k y t₀ := by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [PVec]; simp only [symmIntStencilOp, symmIntStencil]
    rw [symmIntStencilOpOn_sum_pow_smul hk1 hkM (by omega) hh_ne t₀]
    simp only [show k ≤ N - 1 by omega, ↓reduceIte, smul_smul, mul_inv_cancel₀ hfac, one_smul]
  have hlead : symmIntStencilOp M k h LVec =
      h ^ ω • (symmIntErrorCoeff M k • iteratedDeriv N y t₀) := by
    dsimp only [LVec]
    rw [symmIntStencilOp, symmIntStencilOpOn_smul_const, smul_smul, symmIntErrorCoeff_def]
    congr 1
    have hpull : (∑ j : Fin (2 * M + 1),
          symmIntDiffWeights ℝ M k j * ((N.factorial : ℝ)⁻¹ * (symmIntStencil M j * h) ^ N)) =
        h ^ N * ((N.factorial : ℝ)⁻¹ *
          ∑ j : Fin (2 * M + 1), symmIntDiffWeights ℝ M k j * (symmIntStencil M j) ^ N) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    have hpow : h ^ (-(k : ℤ)) * h ^ N = h ^ ω := by
      rw [show N = k + ω from rfl, pow_add, zpow_neg, zpow_natCast,
        inv_mul_cancel_left₀ (pow_ne_zero k hh_ne)]
    rw [hpull, ← mul_assoc, hpow]
  have hadd : ∀ u v : Fin (2 * M + 1) → E,
      symmIntStencilOp M k h (u + v) = symmIntStencilOp M k h u + symmIntStencilOp M k h v :=
    symmIntStencilOpOn_add M k h
  change symmIntStencilOp M k h RVec = _
  rw [show symmIntStencilOp M k h RVec = symmIntStencilOp M k h (PVec + LVec + RVec) -
      iteratedDeriv k y t₀ - h ^ ω • (symmIntErrorCoeff M k • iteratedDeriv N y t₀) by
    rw [hadd, hadd, hpoly, hlead]; abel, ← hfun]

/-- **Asymptotic accuracy on normed spaces**: for `1 ≤ k ≤ 2 * M` and any `y : ℝ → E` of class
`C ^ (k + symmIntAccuracyOrder M k)` at `t₀`, `symmIntStencilOp M k h` achieves order
`O(h ^ symmIntAccuracyOrder M k)` as `h → 0` (`h ≠ 0`). -/
theorem symmIntStencilOp_sub_iteratedDeriv_isBigO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) {y : ℝ → E} {t₀ : ℝ}
    (hy : ContDiffAt ℝ (k + symmIntAccuracyOrder M k : ℕ) y t₀) :
    (fun h : ℝ ↦
      symmIntStencilOp M k h (fun j ↦ y (t₀ + symmIntStencil M j * h)) -
        iteratedDeriv k y t₀)
      =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ symmIntAccuracyOrder M k := by
  let v₀ : E := symmIntErrorCoeff M k • iteratedDeriv (k + symmIntAccuracyOrder M k) y t₀
  have ho := (symmIntStencilOp_sub_iteratedDeriv_sub_leading_isLittleO hk1 hkM hy).isBigO
  have hlead : (fun h : ℝ ↦ h ^ symmIntAccuracyOrder M k • v₀)
      =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ symmIntAccuracyOrder M k :=
    Asymptotics.isBigO_iff.mpr ⟨‖v₀‖, Eventually.of_forall fun h ↦ by rw [norm_smul, mul_comm]⟩
  simpa only [v₀, sub_add_cancel] using ho.add hlead

private theorem eval_add_mul_taylor_isBigO_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {N : ℕ} {a : ℝ} (hu : ContDiffAt ℝ (N + 1 : ℕ) u a)
    (c : ℝ) :
    (fun h : ℝ ↦ u (a + c * h) - ∑ r ∈ Finset.range (N + 1),
      ((r.factorial : ℝ)⁻¹ * (c * h) ^ r) • iteratedDeriv r u a)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  obtain ⟨s, _, _, hder, ho⟩ := taylor_ball_isLittleO hu
  have htay_O : (fun y : ℝ ↦ u y - taylorWithinEval u N s a y) =O[𝓝 a]
      (fun y : ℝ ↦ (y - a) ^ (N + 1)) := by
    have hterm :
        (fun y : ℝ ↦ (((N + 1).factorial : ℝ)⁻¹ * (y - a) ^ (N + 1)) •
          iteratedDeriv (N + 1) u a) =O[𝓝 a] (fun y : ℝ ↦ (y - a) ^ (N + 1)) :=
      Asymptotics.IsBigO.of_bound ‖((N + 1).factorial : ℝ)⁻¹ • iteratedDeriv (N + 1) u a‖
        (Eventually.of_forall fun y ↦ by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          ring_nf; exact le_rfl)
    refine (ho.isBigO.add hterm).congr_left fun y ↦ ?_
    rw [taylorWithinEval_succ, hder (N + 1) le_rfl, Nat.factorial_succ]; push_cast; abel
  have htend : Tendsto (fun h : ℝ ↦ a + c * h) (𝓝 0) (𝓝 a) := by
    simpa using (by fun_prop : Continuous (fun h : ℝ ↦ a + c * h)).tendsto 0
  have hpow : (fun h : ℝ ↦ (a + c * h - a) ^ (N + 1)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
    rw [show (fun h : ℝ ↦ (a + c * h - a) ^ (N + 1)) = fun h ↦ c ^ (N + 1) * h ^ (N + 1) by
      ext h; rw [add_sub_cancel_left, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun h ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]
  exact congrArg (u (a + c * h) - ·) (Finset.sum_congr rfl fun m hm ↦ by
    rw [hder m (Finset.mem_range.mp hm).le, add_sub_cancel_left])

/-- **Arbitrary-order Taylor expansion with explicit leading term**: for `1 ≤ k ≤ 2 * M` and
`u : ℝ → E` of class `ContDiffAt ℝ (k + symmIntAccuracyOrder M k + 2) u a` into a normed real
vector space `E`, subtracting `iteratedDeriv k u a + (symmIntErrorCoeff M k * h ^ ω) •`
`iteratedDeriv (k + ω) u a` leaves an `O(h ^ (ω + 2))` remainder on `𝓝[≠] 0`. -/
theorem symmIntStencilOp_taylor_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ 2 * M) {u : ℝ → E} {a : ℝ}
    (hu : ContDiffAt ℝ (k + symmIntAccuracyOrder M k + 2 : ℕ) u a) :
    (fun h : ℝ ↦
      symmIntStencilOp M k h (fun j ↦ u (a + symmIntStencil M j * h)) -
        (iteratedDeriv k u a +
          (symmIntErrorCoeff M k * h ^ symmIntAccuracyOrder M k) •
            iteratedDeriv (k + symmIntAccuracyOrder M k) u a))
      =O[𝓝[≠] 0] (fun h ↦ h ^ (symmIntAccuracyOrder M k + 2)) := by
  set ω := symmIntAccuracyOrder M k
  have hsum_raw :
      (fun h : ℝ ↦ ∑ j : Fin (2 * M + 1), symmIntDiffWeights ℝ M k j •
        (u (a + symmIntStencil M j * h) - ∑ r ∈ Finset.range (k + ω + 2),
          ((r.factorial : ℝ)⁻¹ * (symmIntStencil M j * h) ^ r) • iteratedDeriv r u a))
      =O[𝓝 0] (fun h ↦ h ^ (k + ω + 2)) :=
    (Asymptotics.IsBigO.sum (s := Finset.univ) fun j _ ↦
      (eval_add_mul_taylor_isBigO_normed hu (symmIntStencil M j)).const_smul_left
        (symmIntDiffWeights ℝ M k j)).congr_left fun h ↦ Finset.sum_apply h Finset.univ _
  have hsum_O :
      (fun h : ℝ ↦
        (∑ j : Fin (2 * M + 1), symmIntDiffWeights ℝ M k j • u (a + symmIntStencil M j * h)) -
        (h ^ k • iteratedDeriv k u a +
          (symmIntErrorCoeff M k * h ^ (k + ω)) • iteratedDeriv (k + ω) u a))
      =O[𝓝 0] (fun h ↦ h ^ (k + ω + 2)) := by
    refine hsum_raw.congr_left fun h ↦ ?_
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]; congr 1
    have hcomm :
        (∑ j : Fin (2 * M + 1), ∑ r ∈ Finset.range (k + ω + 2),
          symmIntDiffWeights ℝ M k j •
            ((r.factorial : ℝ)⁻¹ * (symmIntStencil M j * h) ^ r) • iteratedDeriv r u a) =
        ∑ r ∈ Finset.range (k + ω + 2), ((r.factorial : ℝ)⁻¹ *
          (∑ j : Fin (2 * M + 1), symmIntDiffWeights ℝ M k j * symmIntStencil M j ^ r) * h ^ r) •
          iteratedDeriv r u a := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_pow]; congr 1; ring
    rw [show k + ω + 1 + 1 = k + ω + 2 by omega, hcomm,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast :
        (((k + ω + 1).factorial : ℝ)⁻¹ * (∑ j : Fin (2 * M + 1),
          symmIntDiffWeights ℝ M k j * symmIntStencil M j ^ (k + ω + 1)) * h ^ (k + ω + 1)) •
          iteratedDeriv (k + ω + 1) u a = 0 := by
      obtain ⟨r, hr⟩ := even_symmIntAccuracyOrder M k
      simp only [symmIntStencil]
      rw [sum_symmIntDiffWeights_mul_pow_of_odd_add (K := ℝ) ⟨k + r, by dsimp [ω] at hr ⊢; omega⟩]
      simp
    have hlow :
        (∑ r ∈ Finset.range (k + ω), ((r.factorial : ℝ)⁻¹ * (∑ j : Fin (2 * M + 1),
          symmIntDiffWeights ℝ M k j * symmIntStencil M j ^ r) * h ^ r) •
          iteratedDeriv r u a) = h ^ k • iteratedDeriv k u a := by
      have hω1 := one_le_symmIntAccuracyOrder hk1 hkM
      have hk_mem : k ∈ Finset.range (k + ω) := Finset.mem_range.mpr (by omega)
      simp only [symmIntStencil]
      rw [Finset.sum_eq_single k
        (fun r hr hrk ↦ by
          rw [sum_symmIntDiffWeights_mul_pow_of_lt (K := ℝ) hk1 hkM (Finset.mem_range.mp hr),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hrk)]; simp)
        (fun hnot ↦ absurd hk_mem hnot),
        sum_symmIntDiffWeights_mul_pow_of_lt (K := ℝ) hk1 hkM (Finset.mem_range.mp hk_mem),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
    rw [hlow, hlast, add_zero, symmIntErrorCoeff_def]
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (-(k : ℤ))) (𝓝[≠] 0)).smul
    (hsum_O.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [symmIntStencilOp_apply, smul_sub, smul_add, smul_smul]; congr 1
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hh), one_smul,
      show (h ^ k)⁻¹ * (symmIntErrorCoeff M k * h ^ (k + ω)) =
        symmIntErrorCoeff M k * h ^ ω by rw [pow_add]; field_simp [pow_ne_zero k hh]]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [smul_eq_mul]
    rw [zpow_neg, zpow_natCast, show k + ω + 2 = k + (ω + 2) by omega, pow_add,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hh), one_mul]

end TaylorRemainder

/-! ### 6. Polynomial Exactness and Sharpness Witnesses -/

section Witnesses

/-- **Polynomial exactness**: for `1 ≤ p`, `1 ≤ q`, `h ≠ 0`, and any polynomial `P : ℝ[X]` of
degree strictly less than `p + 2 * q`, `centeredDiffOp p q h` recovers `(derivative^[p] P).eval a`
exactly at every basepoint `a : ℝ`. -/
theorem centeredDiffOp_gridSample_polynomial {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {P : ℝ[X]} (hP : P.degree < p + 2 * q) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp p q h (gridSample a h (fun t ↦ P.eval t)) =
      (Polynomial.derivative^[p] P).eval a := by
  have htay_eq :
      taylorWithinEval (fun t ↦ P.eval t) (p + 2 * q - 1) Set.univ a = fun t ↦ P.eval t := by
    ext t
    have hshift := polynomial_eval_add_eq_sum_derivative P hP a (t - a)
    have hsucc : p + 2 * q - 1 + 1 = p + 2 * q := by omega
    rw [taylor_within_apply, hsucc, add_sub_cancel] at *
    rw [hshift]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_univ, iteratedDeriv_polynomial_eval, smul_eq_mul]
  have hres := centeredDiffOp_gridSample_taylor (fun t ↦ P.eval t) hp hq a hh
  rw [htay_eq, iteratedDeriv_polynomial_eval] at hres; exact hres

/-- **Monomial exactness witness**: for `1 ≤ p`, `1 ≤ q`, `r < p + 2 * q`, and `h ≠ 0`,
`centeredDiffOp p q h` differentiates `t ↦ t ^ r` with zero truncation error at every `a : ℝ`. -/
theorem centeredDiffOp_gridSample_pow {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : r < p + 2 * q) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp p q h (gridSample a h (fun t : ℝ ↦ t ^ r)) =
      iteratedDeriv p (fun t : ℝ ↦ t ^ r) a := by
  have hdeg : (Polynomial.X ^ r : ℝ[X]).degree < p + 2 * q := by
    rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hr
  have hpoly := centeredDiffOp_gridSample_polynomial hp hq hdeg a hh
  rw [← iteratedDeriv_polynomial_eval (Polynomial.X ^ r : ℝ[X]) p a] at hpoly
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hpoly

/-- **Sharp leading-error witness at `(p, q) = (1, 1)`**: on `u(t) = t ^ 3`, for every `a : ℝ`
and `h ≠ 0`, the truncation error of `centeredDiffOp 1 1 h` equals `h ^ 2` identically. -/
theorem centeredDiffOp_one_one_cubic_error (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp 1 1 h (gridSample a h (fun t : ℝ ↦ t ^ 3)) -
        iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) a =
      h ^ 2 := by
  rw [centeredDiffOp_one_one h, iteratedDeriv_pow]
  simp only [gridSample_apply, Int.cast_one, one_mul, Int.cast_neg, neg_mul, smul_eq_mul,
    Nat.descFactorial_one, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by rfl]
  field_simp [hh]; ring

/-- **Sharp leading-error witness at `(p, q) = (2, 1)`**: on `u(t) = t ^ 4`, for every `a : ℝ`
and `h ≠ 0`, the truncation error of `centeredDiffOp 2 1 h` equals `2 * h ^ 2` identically. -/
theorem centeredDiffOp_two_one_quartic_error (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    centeredDiffOp 2 1 h (gridSample a h (fun t : ℝ ↦ t ^ 4)) -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) a =
      2 * h ^ 2 := by
  rw [centeredDiffOp_two_one h, iteratedDeriv_pow]
  simp only [gridSample_apply, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero,
    Int.cast_neg, neg_mul, smul_eq_mul, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.cast_mul, mul_one, show (4 : ℕ) - 2 = 2 by rfl]
  field_simp [hh]; ring

/-- `h ↦ h ^ n` is never `o(h ^ n)` along `𝓝[≠] 0`. -/
theorem not_pow_isLittleO_self (n : ℕ) :
    ¬ ((fun h : ℝ ↦ h ^ n) =o[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ n) := by
  intro ho
  have hlt := (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1 / 2)).and
    self_mem_nhdsWithin
  obtain ⟨h, hle, hh_ne⟩ := hlt.exists
  have hpos : 0 < ‖h ^ n‖ := norm_pos_iff.mpr (pow_ne_zero n hh_ne)
  linarith

end Witnesses

end NumericalAnalysis
