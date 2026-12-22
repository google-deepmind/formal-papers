module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Arbitrary-Order WENO Weights, Derivative Stencils, and Balsara–Shu Indicators

Reusable foundation module for arbitrary-order Hamilton–Jacobi WENO derivative reconstructions
directly on `ℝ`, `Fin r → ℝ`, and `Polynomial ℝ`:

1. **General `r`-stencil WENO weights and convex blending**: `wenoRawWeight`, `wenoWeights`,
   `wenoRecon`, positivity (`wenoRawWeight_pos`, `sum_wenoRawWeight_pos`, `wenoWeights_pos`,
   `wenoWeights_nonneg`), partition of unity and strict `(0, 1)` bounds (`sum_wenoWeights_eq_one`,
   `wenoWeights_lt_one`, `wenoWeights_mem_Ioo`), recovery of linear weights
   (`wenoWeights_eq_of_beta_eq`, `wenoWeights_eq_of_beta_zero`, `wenoRecon_eq_linear_of_beta_zero`),
   and convex-combination properties (`wenoRecon_const`, `wenoRecon_add_const`,
   `le_wenoRecon_of_forall_le`, `wenoRecon_le_of_forall_le`).
2. **General `Fin M`-node finite-difference derivative stencil engine**: `fdStencilOp`,
   `HasDerivOrder`, exactness on polynomials of degree at most `p` (`fdStencilOp_polynomial_exact`),
   and arbitrary-order $\mathcal{O}(h^p)$ consistency for `ContDiff ℝ (p + 1)` functions
   (`fdStencilOp_sub_deriv_isBigO`).
3. **Balsara–Shu $L^2$-integral smoothness indicator engine**: `balsaraShuBeta`, unconditional
   nonnegativity (`balsaraShuBeta_nonneg`), Gram-matrix expansion (`balsaraShuBeta_eq_sum_gram`),
   exact vanishing characterization (`balsaraShuBeta_eq_zero_iff`), and exact closed-form evaluation
   of polynomial $L^2(-1, 0)$ inner products (`integral_polynomial_eval_mul_eval`).
4. **Concrete `r = 2` non-vacuity witnesses**: explicit WENO3 Balsara–Shu indicator recovery,
   discontinuity weight concentration, and third-order optimal derivative stencil verification.

## Main declarations

* `NumericalAnalysis.wenoRawWeight`, `NumericalAnalysis.wenoWeights`, `NumericalAnalysis.wenoRecon`,
  `NumericalAnalysis.wenoRawWeight_pos`, `NumericalAnalysis.sum_wenoRawWeight_pos`,
  `NumericalAnalysis.wenoWeights_pos`, `NumericalAnalysis.wenoWeights_nonneg`,
  `NumericalAnalysis.sum_wenoWeights_eq_one`, `NumericalAnalysis.wenoWeights_lt_one`,
  `NumericalAnalysis.wenoWeights_mem_Ioo`, `NumericalAnalysis.wenoWeights_eq_of_beta_eq`,
  `NumericalAnalysis.wenoWeights_eq_of_beta_zero`,
  `NumericalAnalysis.wenoRecon_eq_linear_of_beta_zero`, `NumericalAnalysis.wenoRecon_const`,
  `NumericalAnalysis.wenoRecon_add_const`, `NumericalAnalysis.le_wenoRecon_of_forall_le`,
  `NumericalAnalysis.wenoRecon_le_of_forall_le`.
* `NumericalAnalysis.fdStencilOp`, `NumericalAnalysis.fdStencilOp_const`,
  `NumericalAnalysis.HasDerivOrder`, `NumericalAnalysis.fdStencilOp_polynomial_exact`,
  `NumericalAnalysis.fdStencilOp_sub_deriv_isBigO`.
* `NumericalAnalysis.balsaraShuBeta`, `NumericalAnalysis.balsaraShuBeta_nonneg`,
  `NumericalAnalysis.balsaraShuBeta_eq_sum_gram`, `NumericalAnalysis.balsaraShuBeta_eq_zero_iff`,
  `NumericalAnalysis.integral_polynomial_eval_mul_eval`.
* `NumericalAnalysis.r2_weno3_nonvacuity_witness`,
  `NumericalAnalysis.r2_hjWeno3_optimal_stencil_witness`.

## References

* Yuan Liu, Jianliang Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping
  methods for static Hamilton-Jacobi equations*, arXiv:2608.01304 (2026) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Topology

namespace NumericalAnalysis

/-! ### 1. General `r`-Stencil WENO Nonlinear Weights and Convex Blending -/

section WenoWeights

/-- Unnormalized Jiang–Shu WENO weight `d / (ε + β) ^ 2`. -/
noncomputable def wenoRawWeight (ε d β : ℝ) : ℝ := d / (ε + β) ^ 2

/-- Normalized Jiang–Shu WENO nonlinear weights on `r` stencils:
`ω k = α k / ∑ l, α l` with `α l = wenoRawWeight ε (d l) (β l)`. -/
noncomputable def wenoWeights {r : ℕ} (ε : ℝ) (d β : Fin r → ℝ) : Fin r → ℝ :=
  fun k ↦ wenoRawWeight ε (d k) (β k) / ∑ l : Fin r, wenoRawWeight ε (d l) (β l)

/-- General `r`-stencil WENO convex combination `∑ k, wenoWeights ε d β k * s k`. -/
noncomputable def wenoRecon {r : ℕ} (ε : ℝ) (d β s : Fin r → ℝ) : ℝ :=
  ∑ k : Fin r, wenoWeights ε d β k * s k

/-- Definitional expansion of `NumericalAnalysis.wenoRawWeight`. -/
theorem wenoRawWeight_def (ε d β : ℝ) : wenoRawWeight ε d β = d / (ε + β) ^ 2 := rfl

/-- Definitional expansion of `NumericalAnalysis.wenoWeights`. -/
theorem wenoWeights_def {r : ℕ} (ε : ℝ) (d β : Fin r → ℝ) :
    wenoWeights ε d β =
      fun k ↦ wenoRawWeight ε (d k) (β k) / ∑ l : Fin r, wenoRawWeight ε (d l) (β l) := rfl

@[simp, grind =] theorem wenoWeights_apply {r : ℕ} (ε : ℝ) (d β : Fin r → ℝ) (k : Fin r) :
    wenoWeights ε d β k =
      wenoRawWeight ε (d k) (β k) / ∑ l : Fin r, wenoRawWeight ε (d l) (β l) := rfl

@[simp, grind =] theorem wenoRecon_def {r : ℕ} (ε : ℝ) (d β s : Fin r → ℝ) :
    wenoRecon ε d β s = ∑ k : Fin r, wenoWeights ε d β k * s k := rfl

@[simp, grind =] theorem wenoRawWeight_zero (ε β : ℝ) : wenoRawWeight ε 0 β = 0 := by
  simp [wenoRawWeight_def]

/-- Strict positivity of `wenoRawWeight` when `0 < ε`, `0 < d`, and `0 ≤ β`. -/
theorem wenoRawWeight_pos {ε d β : ℝ} (hε : 0 < ε) (hd : 0 < d) (hβ : 0 ≤ β) :
    0 < wenoRawWeight ε d β :=
  div_pos hd (sq_pos_of_pos (add_pos_of_pos_of_nonneg hε hβ))

/-- Strict positivity of the sum of raw WENO weights when `0 < r`, `0 < ε`, `∀ k, 0 < d k`, and
`∀ k, 0 ≤ β k`. -/
theorem sum_wenoRawWeight_pos {r : ℕ} (hr : 0 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) :
    0 < ∑ k : Fin r, wenoRawWeight ε (d k) (β k) :=
  Finset.sum_pos (fun k _ ↦ wenoRawWeight_pos hε (hd k) (hβ k)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩

/-- Strict positivity of each normalized WENO weight (`0 < ε`, `∀ k, 0 < d k`, `∀ k, 0 ≤ β k`). -/
theorem wenoWeights_pos {r : ℕ} {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) (k : Fin r) :
    0 < wenoWeights ε d β k :=
  div_pos (wenoRawWeight_pos hε (hd k) (hβ k))
    (Finset.sum_pos (fun l _ ↦ wenoRawWeight_pos hε (hd l) (hβ l)) ⟨k, Finset.mem_univ k⟩)

/-- Nonnegativity of each normalized WENO weight (`0 < ε`, `∀ k, 0 < d k`, `∀ k, 0 ≤ β k`). -/
theorem wenoWeights_nonneg {r : ℕ} {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) (k : Fin r) :
    0 ≤ wenoWeights ε d β k :=
  (wenoWeights_pos hε hd hβ k).le

/-- Partition of unity: for `0 < r`, normalized WENO weights sum to `1`. -/
theorem sum_wenoWeights_eq_one {r : ℕ} (hr : 0 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) :
    ∑ k : Fin r, wenoWeights ε d β k = 1 := by
  simp only [wenoWeights_apply, ← Finset.sum_div]
  exact div_self (sum_wenoRawWeight_pos hr hε hd hβ).ne'

/-- Strict upper bound `wenoWeights ε d β k < 1` when `1 < r`, `0 < ε`, `∀ k, 0 < d k`, and
`∀ k, 0 ≤ β k`. -/
theorem wenoWeights_lt_one {r : ℕ} (hr : 1 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) (k : Fin r) :
    wenoWeights ε d β k < 1 := by
  have hsum := sum_wenoWeights_eq_one (by omega : 0 < r) hε hd hβ
  let l : Fin r := if hk : k.val = 0 then ⟨1, hr⟩ else ⟨0, by omega⟩
  have hlk : l ≠ k := by
    dsimp [l]; split_ifs with hk
    · simp [Fin.ext_iff, hk]
    · exact fun h ↦ hk (congrArg Fin.val h).symm
  have hsplit := Finset.add_sum_erase Finset.univ (fun m : Fin r ↦ wenoWeights ε d β m)
    (Finset.mem_univ k)
  have hl_pos : 0 < ∑ m ∈ Finset.univ.erase k, wenoWeights ε d β m :=
    Finset.sum_pos (fun m _ ↦ wenoWeights_pos hε hd hβ m)
      ⟨l, Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩⟩
  linarith

/-- Open-unit-interval membership `wenoWeights ε d β k ∈ Set.Ioo 0 1` when `1 < r`. -/
theorem wenoWeights_mem_Ioo {r : ℕ} (hr : 1 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) (k : Fin r) :
    wenoWeights ε d β k ∈ Set.Ioo 0 1 :=
  ⟨wenoWeights_pos hε hd hβ k, wenoWeights_lt_one hr hε hd hβ k⟩

/-- Exact recovery of optimal linear weights when `∑ k, d k = 1` and `∀ k, β k = c` with
`0 < ε + c`. -/
theorem wenoWeights_eq_of_beta_eq {r : ℕ} {ε c : ℝ} {d β : Fin r → ℝ}
    (hd : ∑ k : Fin r, d k = 1) (hεc : 0 < ε + c) (hβ : ∀ k, β k = c) (k : Fin r) :
    wenoWeights ε d β k = d k := by
  have hden_ne : (ε + c) ^ 2 ≠ 0 := (sq_pos_of_pos hεc).ne'
  rw [wenoWeights_apply]
  have hraw : ∀ l : Fin r, wenoRawWeight ε (d l) (β l) = d l / (ε + c) ^ 2 := fun l ↦ by
    rw [wenoRawWeight_def, hβ l]
  simp_rw [hraw, ← Finset.sum_div, hd]; field_simp

/-- Exact recovery of optimal linear weights when `0 < ε`, `∑ k, d k = 1`, and `∀ k, β k = 0`. -/
theorem wenoWeights_eq_of_beta_zero {r : ℕ} {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∑ k : Fin r, d k = 1) (hβ : ∀ k, β k = 0) (k : Fin r) :
    wenoWeights ε d β k = d k :=
  wenoWeights_eq_of_beta_eq hd (by simpa using hε) hβ k

/-- When `0 < ε`, `∑ k, d k = 1`, and `∀ k, β k = 0`, `wenoRecon` equals `∑ k, d k * s k`. -/
theorem wenoRecon_eq_linear_of_beta_zero {r : ℕ} {ε : ℝ} {d β s : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∑ k : Fin r, d k = 1) (hβ : ∀ k, β k = 0) :
    wenoRecon ε d β s = ∑ k : Fin r, d k * s k := by
  rw [wenoRecon_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [wenoWeights_eq_of_beta_zero hε hd hβ k]

/-- Constant reproduction for `wenoRecon` (`0 < r`, `0 < ε`, `∀ k, 0 < d k`, `∀ k, 0 ≤ β k`). -/
theorem wenoRecon_const {r : ℕ} (hr : 0 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) (c : ℝ) :
    wenoRecon ε d β (fun _ ↦ c) = c := by
  rw [wenoRecon_def, ← Finset.sum_mul, sum_wenoWeights_eq_one hr hε hd hβ, one_mul]

/-- Shift equivariance of `wenoRecon` under constant shift `c`. -/
theorem wenoRecon_add_const {r : ℕ} (hr : 0 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) (s : Fin r → ℝ) (c : ℝ) :
    wenoRecon ε d β (fun k ↦ s k + c) = wenoRecon ε d β s + c := by
  simp only [wenoRecon_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_wenoWeights_eq_one hr hε hd hβ, one_mul]

/-- Convex lower bound: if `∀ k, a ≤ s k`, then `a ≤ wenoRecon ε d β s`. -/
theorem le_wenoRecon_of_forall_le {r : ℕ} (hr : 0 < r) {ε : ℝ} {d β s : Fin r → ℝ} {a : ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) (hs : ∀ k, a ≤ s k) :
    a ≤ wenoRecon ε d β s := by
  calc a = wenoRecon ε d β (fun _ ↦ a) := (wenoRecon_const hr hε hd hβ a).symm
    _ ≤ wenoRecon ε d β s := by
      rw [wenoRecon_def, wenoRecon_def]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hs k) (wenoWeights_nonneg hε hd hβ k)

/-- Convex upper bound: if `∀ k, s k ≤ b`, then `wenoRecon ε d β s ≤ b`. -/
theorem wenoRecon_le_of_forall_le {r : ℕ} (hr : 0 < r) {ε : ℝ} {d β s : Fin r → ℝ} {b : ℝ}
    (hε : 0 < ε) (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 ≤ β k) (hs : ∀ k, s k ≤ b) :
    wenoRecon ε d β s ≤ b := by
  calc wenoRecon ε d β s ≤ wenoRecon ε d β (fun _ ↦ b) := by
        rw [wenoRecon_def, wenoRecon_def]
        exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hs k) (wenoWeights_nonneg hε hd hβ k)
    _ = b := wenoRecon_const hr hε hd hβ b

end WenoWeights

/-! ### 2. General `Fin M`-Node Finite-Difference Derivative Stencils and Taylor Consistency -/

section FiniteDifferenceStencils

/-- General `M`-node finite-difference first-derivative stencil operator at step `h` with
weights `w : Fin M → ℝ` and dimensionless offsets `offs : Fin M → ℝ`. -/
noncomputable def fdStencilOp {M : ℕ} (w offs : Fin M → ℝ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin M, w j * u (x + offs j * h)) / h

/-- Definitional expansion of `NumericalAnalysis.fdStencilOp`. -/
theorem fdStencilOp_def {M : ℕ} (w offs : Fin M → ℝ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fdStencilOp w offs h u x = (∑ j : Fin M, w j * u (x + offs j * h)) / h := rfl

/-- Constant-function evaluation of `fdStencilOp` when the stencil weights sum to zero. -/
theorem fdStencilOp_const {M : ℕ} {w : Fin M → ℝ} (hw : ∑ j : Fin M, w j = 0)
    (offs : Fin M → ℝ) (h c x : ℝ) : fdStencilOp w offs h (fun _ ↦ c) x = 0 := by
  rw [fdStencilOp_def, ← Finset.sum_mul, hw, zero_mul, zero_div]

/-- Order condition expressing that `(w, offs)` is exact for first derivatives on polynomials of
degree at most `p`: `∑ j, w j * (offs j) ^ m = if m = 1 then 1 else 0` for all `m ≤ p`. -/
def HasDerivOrder (p : ℕ) {M : ℕ} (w offs : Fin M → ℝ) : Prop :=
  ∀ m : ℕ, m ≤ p → ∑ j : Fin M, w j * (offs j) ^ m = if m = 1 then 1 else 0

/-- Definitional characterization of `NumericalAnalysis.HasDerivOrder`. -/
theorem hasDerivOrder_def (p : ℕ) {M : ℕ} (w offs : Fin M → ℝ) :
    HasDerivOrder p w offs =
      (∀ m : ℕ, m ≤ p → ∑ j : Fin M, w j * (offs j) ^ m = if m = 1 then 1 else 0) := rfl

@[simp, grind =] theorem hasDerivOrder_iff (p : ℕ) {M : ℕ} (w offs : Fin M → ℝ) :
    HasDerivOrder p w offs ↔
      ∀ m : ℕ, m ≤ p → ∑ j : Fin M, w j * (offs j) ^ m = if m = 1 then 1 else 0 := Iff.rfl

/-- Downward monotonicity of `HasDerivOrder` in the accuracy order `p`. -/
theorem HasDerivOrder.mono {p q M : ℕ} {w offs : Fin M → ℝ} (hq : q ≤ p)
    (hord : HasDerivOrder p w offs) : HasDerivOrder q w offs := fun m hm ↦ hord m (hm.trans hq)

/-- Every stencil satisfying `HasDerivOrder p w offs` has weights summing to `0`. -/
theorem HasDerivOrder.sum_weights_eq_zero {p M : ℕ} {w offs : Fin M → ℝ}
    (hord : HasDerivOrder p w offs) : ∑ j : Fin M, w j = 0 := by
  simpa using hord 0 (Nat.zero_le p)

/-- Exactness of `fdStencilOp` on polynomials of degree at most `p`: if `HasDerivOrder p w offs`,
`h ≠ 0`, and `P.natDegree ≤ p`, then `fdStencilOp w offs h (fun t ↦ P.eval t) x` equals
`(Polynomial.derivative P).eval x`. -/
theorem fdStencilOp_polynomial_exact {p M : ℕ} {w offs : Fin M → ℝ}
    (hord : HasDerivOrder p w offs) {h : ℝ} (hh : h ≠ 0) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ p) (x : ℝ) :
    fdStencilOp w offs h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  set Q : Polynomial ℝ := Polynomial.taylor x P
  have hQ_lt : Q.natDegree < p + 1 := by rw [Polynomial.natDegree_taylor]; omega
  have hsum : ∑ j : Fin M, w j * P.eval (x + offs j * h) =
      ∑ m ∈ Finset.range (p + 1), (Q.coeff m * h ^ m) * ∑ j : Fin M, w j * (offs j) ^ m := by
    have heval : ∀ j : Fin M, w j * P.eval (x + offs j * h) =
        ∑ m ∈ Finset.range (p + 1), (Q.coeff m * h ^ m) * (w j * (offs j) ^ m) := fun j ↦ by
      rw [add_comm x (offs j * h), ← Polynomial.taylor_eval x P (offs j * h),
        Polynomial.eval_eq_sum_range' hQ_lt (offs j * h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow]; ring
    simp_rw [heval]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum]
  rw [fdStencilOp_def, hsum]
  have hcancel : ∀ m ∈ Finset.range (p + 1),
      (Q.coeff m * h ^ m) * (∑ j : Fin M, w j * (offs j) ^ m) =
        if m = 1 then Q.coeff 1 * h else 0 := fun m hm ↦ by
    rw [hord m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    split_ifs with hm1
    · subst hm1; ring
    · ring
  rw [Finset.sum_congr rfl hcancel, Finset.sum_ite_eq']
  split_ifs with h1
  · rw [mul_div_cancel_right₀ _ hh, Polynomial.taylor_coeff_one]
  · have hp0 : p = 0 := by rw [Finset.mem_range] at h1; omega
    subst hp0
    simp [Polynomial.derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero hP)]

private theorem isBigO_fun_sum {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {g : α → ℝ} (h : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g :=
  (Asymptotics.IsBigO.sum h).congr_left fun x ↦ Finset.sum_apply x s f

private theorem eval_add_mul_taylor_isBigO {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) (x c : ℝ) :
    (fun h : ℝ ↦ u (x + c * h) - ∑ m ∈ Finset.range (N + 1),
      ((m.factorial : ℝ)⁻¹ * iteratedDeriv m u x) * (c * h) ^ m)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have htay_O : (fun y : ℝ ↦ u y - taylorWithinEval u N univ x y) =O[𝓝 x]
      (fun y : ℝ ↦ (y - x) ^ (N + 1)) := by
    refine ((taylor_isLittleO_univ hu).isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (((N + 1).factorial : ℝ)⁻¹ * iteratedDeriv (N + 1) u x))).congr_left fun _ ↦ ?_
    rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_succ]
    push_cast; ring
  have htend : Tendsto (fun h : ℝ ↦ x + c * h) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun h : ℝ ↦ x + c * h) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have hpow : (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
    rw [show (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) = fun h ↦ c ^ (N + 1) * h ^ (N + 1) by
      ext h; rw [add_sub_cancel_left, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun _ ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]; ring

/-- Arbitrary-order $\mathcal{O}(h^p)$ consistency of a finite-difference derivative stencil:
if `1 ≤ p`, `HasDerivOrder p w offs`, and `ContDiff ℝ (p + 1) u`, then at every `x : ℝ`,
`fdStencilOp w offs h u x - deriv u x = O(h ^ p)` as `h → 0`, `h ≠ 0`. -/
theorem fdStencilOp_sub_deriv_isBigO {p M : ℕ} (hp : 1 ≤ p) {w offs : Fin M → ℝ}
    (hord : HasDerivOrder p w offs) {u : ℝ → ℝ} (hu : ContDiff ℝ (p + 1) u) (x : ℝ) :
    (fun h ↦ fdStencilOp w offs h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ p) := by
  have hsum_O : (fun h : ℝ ↦ (∑ j : Fin M, w j * u (x + offs j * h)) - deriv u x * h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) := by
    refine (isBigO_fun_sum (s := Finset.univ) fun j _ ↦
      (eval_add_mul_taylor_isBigO hu x (offs j)).const_mul_left (w j)).congr_left fun h ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib]; congr 1
    have hswap : ∑ j : Fin M, w j * ∑ m ∈ Finset.range (p + 1),
          ((m.factorial : ℝ)⁻¹ * iteratedDeriv m u x) * (offs j * h) ^ m =
        ∑ m ∈ Finset.range (p + 1),
          ((m.factorial : ℝ)⁻¹ * iteratedDeriv m u x * h ^ m) *
            ∑ j : Fin M, w j * (offs j) ^ m := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [hswap]
    have hcancel : ∀ m ∈ Finset.range (p + 1),
        ((m.factorial : ℝ)⁻¹ * iteratedDeriv m u x * h ^ m) * (∑ j : Fin M, w j * (offs j) ^ m) =
          if m = 1 then deriv u x * h else 0 := fun m hm ↦ by
      rw [hord m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      split_ifs with hm1
      · subst hm1; simp [iteratedDeriv_one]
      · ring
    rw [Finset.sum_congr rfl hcancel, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr (by omega : 1 < p + 1))]
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0)).mul
    (hsum_O.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [fdStencilOp_def, mul_sub, inv_mul_eq_div]
    congr 1; rw [mul_comm (h⁻¹), mul_assoc, mul_inv_cancel₀ hh, mul_one]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hh, one_mul]

end FiniteDifferenceStencils

/-! ### 3. Balsara–Shu $L^2$-Integral Smoothness Indicator Engine -/

section BalsaraShu

/-- Balsara–Shu $L^2(-1, 0)$ integral smoothness indicator associated with basis polynomials
`q : Fin r → Polynomial ℝ` and coefficient vector `D : Fin r → ℝ`:
`∑ l ∈ Finset.Ico 1 r, ∫ x in (-1 : ℝ)..0, (eval x (∑ u, D u • derivative^[l] (q u))) ^ 2`. -/
noncomputable def balsaraShuBeta {r : ℕ} (q : Fin r → Polynomial ℝ) (D : Fin r → ℝ) : ℝ :=
  ∑ l ∈ Finset.Ico 1 r,
    ∫ x in (-1 : ℝ)..0,
      (Polynomial.eval x (∑ u : Fin r, D u • (Polynomial.derivative^[l] (q u)))) ^ 2

/-- Definitional expansion of `NumericalAnalysis.balsaraShuBeta`. -/
theorem balsaraShuBeta_def {r : ℕ} (q : Fin r → Polynomial ℝ) (D : Fin r → ℝ) :
    balsaraShuBeta q D =
      ∑ l ∈ Finset.Ico 1 r,
        ∫ x in (-1 : ℝ)..0,
          (Polynomial.eval x (∑ u : Fin r, D u • (Polynomial.derivative^[l] (q u)))) ^ 2 := rfl

/-- Unconditional nonnegativity of the Balsara–Shu smoothness indicator. -/
theorem balsaraShuBeta_nonneg {r : ℕ} (q : Fin r → Polynomial ℝ) (D : Fin r → ℝ) :
    0 ≤ balsaraShuBeta q D := by
  rw [balsaraShuBeta_def]
  exact Finset.sum_nonneg fun l _ ↦
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 0) fun x _ ↦ sq_nonneg _

/-- Quadratic-form / Gram-matrix expansion of `balsaraShuBeta q D` in terms of `D u * D v` and
the $L^2(-1, 0)$ inner products of derivatives of `q u` and `q v`. -/
theorem balsaraShuBeta_eq_sum_gram {r : ℕ} (q : Fin r → Polynomial ℝ) (D : Fin r → ℝ) :
    balsaraShuBeta q D =
      ∑ u : Fin r, ∑ v : Fin r,
        D u * D v *
          (∑ l ∈ Finset.Ico 1 r,
            ∫ x in (-1 : ℝ)..0,
              (Polynomial.derivative^[l] (q u)).eval x *
                (Polynomial.derivative^[l] (q v)).eval x) := by
  rw [balsaraShuBeta_def]
  have hterm : ∀ l ∈ Finset.Ico 1 r,
      ∫ x in (-1 : ℝ)..0,
        (Polynomial.eval x (∑ u : Fin r, D u • (Polynomial.derivative^[l] (q u)))) ^ 2 =
      ∑ u : Fin r, ∑ v : Fin r,
        D u * D v *
          ∫ x in (-1 : ℝ)..0,
            (Polynomial.derivative^[l] (q u)).eval x *
              (Polynomial.derivative^[l] (q v)).eval x := fun l _ ↦ by
    have hpoly : ∀ x : ℝ,
        (Polynomial.eval x (∑ u : Fin r, D u • (Polynomial.derivative^[l] (q u)))) ^ 2 =
          ∑ u : Fin r, ∑ v : Fin r,
            D u * D v *
              ((Polynomial.derivative^[l] (q u)).eval x *
                (Polynomial.derivative^[l] (q v)).eval x) := fun x ↦ by
      rw [Polynomial.eval_finsetSum]; simp_rw [Polynomial.eval_smul, smul_eq_mul]
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hcont : ∀ u v : Fin r, Continuous fun x : ℝ ↦ D u * D v *
        ((Polynomial.derivative^[l] (q u)).eval x *
          (Polynomial.derivative^[l] (q v)).eval x) := fun _ _ ↦
      continuous_const.mul ((Polynomial.continuous _).mul (Polynomial.continuous _))
    simp_rw [hpoly]
    rw [intervalIntegral.integral_finsetSum fun u _ ↦
      (continuous_finsetSum Finset.univ fun v _ ↦ hcont u v).intervalIntegrable (-1) 0]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun v _ ↦ (hcont u v).intervalIntegrable (-1) 0]
    exact Finset.sum_congr rfl fun v _ ↦ intervalIntegral.integral_const_mul _ _
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm

private theorem derivative_iterate_linear_comb {r : ℕ} (q : Fin r → Polynomial ℝ)
    (D : Fin r → ℝ) :
    ∀ l : ℕ, Polynomial.derivative^[l] (∑ u : Fin r, D u • q u) =
      ∑ u : Fin r, D u • (Polynomial.derivative^[l] (q u))
  | 0 => rfl
  | l + 1 => by
      rw [Function.iterate_succ_apply', derivative_iterate_linear_comb q D l, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Polynomial.derivative_smul, Function.iterate_succ_apply']

private theorem integral_polynomial_sq_eq_zero_iff (Q : Polynomial ℝ) :
    (∫ x in (-1 : ℝ)..0, (Q.eval x) ^ 2) = 0 ↔ Q = 0 := by
  constructor
  · intro h
    by_contra hQ
    have hinf : Set.Infinite (Set.Icc (-1 : ℝ) 0) := Set.Icc_infinite (by norm_num : (-1 : ℝ) < 0)
    have hnot : ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 0, Q.eval x = 0 := fun hzero ↦
      hQ (Q.eq_zero_of_infinite_isRoot (hinf.mono fun x hx ↦ hzero x hx))
    push Not at hnot
    rcases hnot with ⟨c, hc, hce⟩
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (-1 : ℝ) < 0) continuousOn_const
      ((Polynomial.continuous Q).pow 2).continuousOn
      (fun x _ ↦ sq_nonneg (Q.eval x)) ⟨c, hc, sq_pos_of_ne_zero hce⟩
    simp only [intervalIntegral.integral_zero] at hlt
    change 0 < ∫ x in (-1 : ℝ)..0, (Q.eval x) ^ 2 at hlt
    linarith
  · intro hQ; subst hQ; simp

/-- Exact vanishing characterization for `2 ≤ r`: `balsaraShuBeta q D = 0` if and only if
the reconstructed polynomial `∑ u, D u • q u` has zero formal derivative (i.e., is constant). -/
theorem balsaraShuBeta_eq_zero_iff {r : ℕ} (hr : 2 ≤ r) (q : Fin r → Polynomial ℝ)
    (D : Fin r → ℝ) :
    balsaraShuBeta q D = 0 ↔ Polynomial.derivative (∑ u : Fin r, D u • q u) = 0 := by
  have hrewrite : balsaraShuBeta q D = ∑ l ∈ Finset.Ico 1 r,
      ∫ x in (-1 : ℝ)..0, ((Polynomial.derivative^[l] (∑ u : Fin r, D u • q u)).eval x) ^ 2 := by
    rw [balsaraShuBeta_def]
    exact Finset.sum_congr rfl fun l _ ↦ by simp_rw [derivative_iterate_linear_comb]
  rw [hrewrite]
  constructor
  · intro hsum
    have hnonneg : ∀ l ∈ Finset.Ico 1 r, 0 ≤ ∫ x in (-1 : ℝ)..0,
        ((Polynomial.derivative^[l] (∑ u : Fin r, D u • q u)).eval x) ^ 2 := fun l _ ↦
      intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 0) fun x _ ↦ sq_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum 1
      (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    rw [Function.iterate_one] at h1
    exact (integral_polynomial_sq_eq_zero_iff _).mp h1
  · intro hderiv
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hl).1
    have hk : Polynomial.derivative^[k + 1] (∑ u : Fin r, D u • q u) = 0 := by
      rw [Function.iterate_succ_apply, hderiv]; clear hl
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]
    simp [hk]

/-- Closed-form evaluation of the $L^2(-1, 0)$ inner product of two polynomials:
`∫ x in (-1 : ℝ)..0, p.eval x * q.eval x` equals
`∑ k ∈ Finset.range ((p * q).natDegree + 1), (p * q).coeff k * (-1 : ℝ) ^ k / (k + 1 : ℝ)`. -/
theorem integral_polynomial_eval_mul_eval (p q : Polynomial ℝ) :
    ∫ x in (-1 : ℝ)..0, p.eval x * q.eval x =
      ∑ k ∈ Finset.range ((p * q).natDegree + 1),
        (p * q).coeff k * (-1 : ℝ) ^ k / (k + 1 : ℝ) := by
  have heval : ∀ x : ℝ, p.eval x * q.eval x =
      ∑ k ∈ Finset.range ((p * q).natDegree + 1), (p * q).coeff k * x ^ k := fun x ↦ by
    rw [← Polynomial.eval_mul, Polynomial.eval_eq_sum_range]
  simp_rw [heval]
  rw [intervalIntegral.integral_finsetSum (f := fun k (x : ℝ) ↦ (p * q).coeff k * x ^ k)
    fun k _ ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable (-1) 0]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      zero_sub, pow_succ', neg_one_mul, neg_neg, mul_div_assoc']

end BalsaraShu

/-! ### 4. Concrete `r = 2` Non-Vacuity Witnesses -/

section Witnesses

private theorem balsaraShuBeta_lagrange2 (d₁ d₂ : ℝ) :
    let q : Fin 2 → Polynomial ℝ := fun k ↦ if k = 0 then -Polynomial.X else Polynomial.X + 1
    let D : Fin 2 → ℝ := fun k ↦ if k = 0 then d₁ else d₂
    balsaraShuBeta q D = (d₂ - d₁) ^ 2 := by
  intro q D
  rw [balsaraShuBeta_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    Fin.sum_univ_two]
  have heval : ∀ x : ℝ, (Polynomial.eval x (D 0 • Polynomial.derivative^[1] (q 0) +
      D 1 • Polynomial.derivative^[1] (q 1))) ^ 2 = (d₂ - d₁) ^ 2 := fun x ↦ by
    simp only [D, q, Function.iterate_one, Fin.isValue, ↓reduceIte, one_ne_zero,
      Polynomial.derivative_neg, Polynomial.derivative_X, Polynomial.derivative_add,
      Polynomial.derivative_one, add_zero, Polynomial.eval_add, Polynomial.eval_smul,
      Polynomial.eval_neg, Polynomial.eval_one, smul_eq_mul]
    ring
  simp_rw [heval]
  simp [intervalIntegral.integral_const]

/-- Concrete `r = 2` witness connecting `balsaraShuBeta`, `wenoWeights`, and `wenoRecon`:
on `(0, 0, 1)` with `ε = 1 / 100`, the smooth left stencil receives weight `> 99 / 100` while
constant differences recover `(1 / 3, 2 / 3)` and linear blending. -/
theorem r2_weno3_nonvacuity_witness :
    let q : Fin 2 → Polynomial ℝ := fun k ↦ if k = 0 then -Polynomial.X else Polynomial.X + 1
    let d : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 3 else 2 / 3
    let β : Fin 2 → ℝ := fun k ↦
      if k = 0 then balsaraShuBeta q (fun j ↦ if j = 0 then 0 else 0)
      else balsaraShuBeta q (fun j ↦ if j = 0 then 0 else 1)
    let βConst : Fin 2 → ℝ := fun _ ↦ balsaraShuBeta q (fun _ ↦ 5)
    (99 / 100 : ℝ) < wenoWeights (1 / 100) d β 0 ∧
      wenoWeights (1 / 100) d β 0 ∈ Set.Ioo 0 1 ∧
      ∑ k : Fin 2, wenoWeights (1 / 100) d β k = 1 ∧
      (∀ k : Fin 2, wenoWeights (1 / 100) d βConst k = d k) ∧
      (∀ s : Fin 2 → ℝ, wenoRecon (1 / 100) d βConst s = ∑ k : Fin 2, d k * s k) := by
  intro q d β βConst
  have hβ0 : β 0 = 0 := by simpa [β] using balsaraShuBeta_lagrange2 0 0
  have hβ1 : β 1 = 1 := by simpa [β] using balsaraShuBeta_lagrange2 0 1
  have hβC : balsaraShuBeta q (fun _ ↦ (5 : ℝ)) = 0 := by
    refine (balsaraShuBeta_eq_zero_iff le_rfl q (fun _ ↦ 5)).mpr ?_
    rw [Fin.sum_univ_two]
    simp only [q, Fin.isValue, ↓reduceIte, one_ne_zero, Polynomial.derivative_add,
      Polynomial.derivative_smul, Polynomial.derivative_neg, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, smul_neg]
    ring
  have hd_pos : ∀ k : Fin 2, 0 < d k := fun k ↦ by fin_cases k <;> norm_num [d]
  have hd_sum : ∑ k : Fin 2, d k = 1 := by rw [Fin.sum_univ_two]; norm_num [d]
  have hβ_nonneg : ∀ k : Fin 2, 0 ≤ β k := fun k ↦ by fin_cases k <;> simp [hβ0, hβ1]
  refine ⟨?_, wenoWeights_mem_Ioo (by omega) (by norm_num) hd_pos hβ_nonneg 0,
    sum_wenoWeights_eq_one (by omega) (by norm_num) hd_pos hβ_nonneg,
    wenoWeights_eq_of_beta_zero (by norm_num) hd_sum (fun _ ↦ hβC),
    fun _ ↦ wenoRecon_eq_linear_of_beta_zero (by norm_num) hd_sum (fun _ ↦ hβC)⟩
  rw [wenoWeights_apply, Fin.sum_univ_two]; simp [wenoRawWeight_def, d, hβ0, hβ1]; norm_num

/-- Concrete `r = 2` (WENO3 optimal 4-node) derivative stencil witness: weights
`[1/6, -1, 1/2, 1/3]` at offsets `[-2, -1, 0, 1]` satisfy `HasDerivOrder 3`, hence
differentiate cubics exactly and achieve `O(h^3)` consistency on `ContDiff ℝ 4` functions. -/
theorem r2_hjWeno3_optimal_stencil_witness :
    let w : Fin 4 → ℝ := fun j ↦ match j with | 0 => 1 / 6 | 1 => -1 | 2 => 1 / 2 | 3 => 1 / 3
    let offs : Fin 4 → ℝ := fun j ↦ match j with | 0 => -2 | 1 => -1 | 2 => 0 | 3 => 1
    HasDerivOrder 3 w offs ∧
      (∀ (P : Polynomial ℝ) (x : ℝ) {h : ℝ}, P.natDegree ≤ 3 → h ≠ 0 →
        fdStencilOp w offs h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x) ∧
      (∀ (u : ℝ → ℝ) (x : ℝ), ContDiff ℝ 4 u →
        (fun h ↦ fdStencilOp w offs h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 3)) := by
  intro w offs
  have hord : HasDerivOrder 3 w offs := fun m hm ↦ by
    rw [Fin.sum_univ_four]
    rcases m with _ | _ | _ | _ | m <;> first | omega | norm_num [w, offs]
  exact ⟨hord, fun P x _ hP hne ↦ fdStencilOp_polynomial_exact hord hne P hP x,
    fun u x hu ↦ fdStencilOp_sub_deriv_isBigO (by omega) hord hu x⟩

end Witnesses

end NumericalAnalysis
