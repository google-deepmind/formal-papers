module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import PaperLib.NumericalAnalysis.Approximation.TensorChebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytic Tensor-Product Chebyshev Interpolation Error Bounds

This module proves the multivariate tensor-product Chebyshev interpolation error bound for smooth
functions satisfying analytic Gevrey-1 partial derivative bounds on an axis-aligned box
`NumericalAnalysis.AxisBox D`, under standard Lean axioms.

1. **Box $\ell^\infty$-diameter, Bernstein growth factor, and Lebesgue constant**:
   We define `NumericalAnalysis.AxisBox.diamInf` ($\max_r (b_r - a_r)$), the Joukowsky inverse
   growth factor `NumericalAnalysis.bernsteinGrowth` ($r \mapsto r + \sqrt{1 + r^2}$), the
   order-$k$ Chebyshev-zero Lebesgue constant `NumericalAnalysis.chebyshevZeroLebesgueConst`, and
   the explicit multivariate error expression `NumericalAnalysis.chebyshevAnalyticError`.
2. **One-dimensional real-analytic continuation to a Bernstein ellipse**:
   In `NumericalAnalysis.exists_holomorphic_bernsteinEllipse_of_iteratedDerivWithin`, we prove that
   a $C^\infty$ real function on $[a, b]$ with Gevrey-1 iterated derivative bounds admits a
   holomorphic extension $F$ of its affine pullback to the open Bernstein ellipse
   $\mathcal{E}_\rho$ with $\rho = \mathrm{bernsteinGrowth}\!\bigl(\frac{k}{k+1} \cdot
   \frac{2 \gamma_f}{\mathrm{diam}}\bigr)$ satisfying $|F(w)| \le C_f (k + 1)^\sigma$.
3. **Multivariate tensor-product Chebyshev error bound and witness**:
   Combining the univariate continuation with Chebyshev-zero Bernstein-ellipse approximation and
   coordinatewise telescoping weighted by `chebyshevZeroLebesgueConst`, we prove
   `NumericalAnalysis.abs_sub_tensorChebyshevInterp_le_of_iteratedDeriv` and its $C^\infty$
   box-regularity corollary `NumericalAnalysis.abs_sub_tensorChebyshevInterp_le_of_contDiffOn`,
   together with a non-vacuity witness on $[0, 1]^2$ for $x \mapsto \exp(x_0)$.

## Main declarations

* `NumericalAnalysis.AxisBox.diamInf`, `NumericalAnalysis.AxisBox.diamInf_def`,
  `NumericalAnalysis.AxisBox.diamInf_zero`, `NumericalAnalysis.AxisBox.diamInf_nonneg`,
  `NumericalAnalysis.AxisBox.upper_sub_lower_le_diamInf`,
  `NumericalAnalysis.AxisBox.diamInf_pos_iff`.
* `NumericalAnalysis.bernsteinGrowth`, `NumericalAnalysis.bernsteinGrowth_def`,
  `NumericalAnalysis.bernsteinGrowth_zero`, `NumericalAnalysis.one_lt_bernsteinGrowth`,
  `NumericalAnalysis.bernsteinGrowth_pos`, `NumericalAnalysis.bernsteinGrowth_sub_inv_div_two`,
  `NumericalAnalysis.mul_bernsteinGrowth_le`.
* `NumericalAnalysis.chebyshevZeroLebesgueConst`,
  `NumericalAnalysis.chebyshevZeroLebesgueConst_def`,
  `NumericalAnalysis.one_le_chebyshevZeroLebesgueConst`,
  `NumericalAnalysis.sum_abs_chebyshevZeroBasisFin_le_lebesgueConst`.
* `NumericalAnalysis.chebyshevAnalyticError`, `NumericalAnalysis.chebyshevAnalyticError_def`,
  `NumericalAnalysis.chebyshevAnalyticError_zero_dim`,
  `NumericalAnalysis.chebyshevAnalyticError_nonneg`.
* `NumericalAnalysis.exists_holomorphic_bernsteinEllipse_of_iteratedDerivWithin`.
* `NumericalAnalysis.abs_sub_tensorChebyshevInterp_le_of_iteratedDeriv`,
  `NumericalAnalysis.abs_sub_tensorChebyshevInterp_le_of_contDiffOn`.
* `NumericalAnalysis.abs_exp_sub_tensorChebyshevInterp_unitSquare_le`.

## References

* Abraham Khan, Arvind K. Saibaba, *Parametric Kernel Low-Rank Approximations Using Tensor Train
  Decomposition*, arXiv:2406.06344 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ContDiff Topology Nat

namespace NumericalAnalysis

/-! ### 1. Box $\ell^\infty$-diameter, Bernstein growth factor, and Lebesgue constant -/

/-- The $\ell^\infty$-diameter $\max_r (b_r - a_r)$ of an axis-aligned box `B : AxisBox D`
(defined as `0` when `D = 0`). -/
noncomputable def AxisBox.diamInf {D : ℕ} (B : AxisBox D) : ℝ :=
  if h : 0 < D then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun r ↦ B.upper r - B.lower r
  else 0

/-- Definitional formula for `NumericalAnalysis.AxisBox.diamInf`. -/
theorem AxisBox.diamInf_def {D : ℕ} (B : AxisBox D) :
    B.diamInf =
      if h : 0 < D then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun r ↦ B.upper r - B.lower r
      else 0 := by rfl

/-- The $\ell^\infty$-diameter of a zero-dimensional box is `0`. -/
@[simp]
theorem AxisBox.diamInf_zero (B : AxisBox 0) : B.diamInf = 0 := by
  rw [AxisBox.diamInf_def]; simp

/-- The $\ell^\infty$-diameter of an axis-aligned box is nonnegative. -/
theorem AxisBox.diamInf_nonneg {D : ℕ} (B : AxisBox D) : 0 ≤ B.diamInf := by
  rw [AxisBox.diamInf_def]
  split_ifs with h
  · exact le_trans (sub_nonneg.mpr (B.lower_le ⟨0, h⟩))
      (Finset.le_sup' (fun r ↦ B.upper r - B.lower r) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every coordinate side length `B.upper r - B.lower r` is bounded above by `B.diamInf`. -/
theorem AxisBox.upper_sub_lower_le_diamInf {D : ℕ} (B : AxisBox D) (r : Fin D) :
    B.upper r - B.lower r ≤ B.diamInf := by
  rw [AxisBox.diamInf_def]
  split_ifs with h
  · exact Finset.le_sup' (fun i ↦ B.upper i - B.lower i) (Finset.mem_univ r)
  · exact (h (Fin.pos r)).elim

/-- `B.diamInf` is positive if and only if some coordinate interval has positive length. -/
theorem AxisBox.diamInf_pos_iff {D : ℕ} (B : AxisBox D) :
    0 < B.diamInf ↔ ∃ r : Fin D, B.lower r < B.upper r := by
  rw [AxisBox.diamInf_def]
  split_ifs with h
  · constructor
    · intro hpos
      have ⟨r, _, hr⟩ := (Finset.lt_sup'_iff (s := Finset.univ)
        (H := ⟨⟨0, h⟩, Finset.mem_univ _⟩)).mp hpos
      exact ⟨r, sub_pos.mp hr⟩
    · rintro ⟨r, hr⟩
      exact lt_of_lt_of_le (sub_pos.mpr hr)
        (Finset.le_sup' (fun i ↦ B.upper i - B.lower i) (Finset.mem_univ r))
  · simp only [lt_self_iff_false, false_iff, not_exists]
    intro r
    exact (h (Fin.pos r)).elim

/-- Bernstein ellipse growth parameter $\rho(r) = r + \sqrt{1 + r^2}$, inverting the semi-minor
axis formula $(\rho - \rho^{-1}) / 2 = r$. -/
noncomputable def bernsteinGrowth (r : ℝ) : ℝ := r + Real.sqrt (1 + r ^ 2)

/-- Definitional formula for `NumericalAnalysis.bernsteinGrowth`. -/
theorem bernsteinGrowth_def (r : ℝ) : bernsteinGrowth r = r + Real.sqrt (1 + r ^ 2) := by rfl

/-- At $r = 0$, `bernsteinGrowth 0 = 1`. -/
@[simp]
theorem bernsteinGrowth_zero : bernsteinGrowth 0 = 1 := by
  rw [bernsteinGrowth_def]; simp

/-- For every $r > 0$, $\mathrm{bernsteinGrowth}(r) > 1$. -/
theorem one_lt_bernsteinGrowth {r : ℝ} (hr : 0 < r) : 1 < bernsteinGrowth r := by
  rw [bernsteinGrowth_def]
  have hsq : (1 : ℝ) ≤ Real.sqrt (1 + r ^ 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  linarith

/-- For every $r \ge 0$, $\mathrm{bernsteinGrowth}(r) > 0$. -/
theorem bernsteinGrowth_pos {r : ℝ} (hr : 0 ≤ r) : 0 < bernsteinGrowth r := by
  rw [bernsteinGrowth_def]
  have hsq : (0 : ℝ) < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Exact inversion identity $(\rho(r) - \rho(r)^{-1}) / 2 = r$ for all $r \in \mathbb{R}$. -/
theorem bernsteinGrowth_sub_inv_div_two (r : ℝ) :
    (bernsteinGrowth r - (bernsteinGrowth r)⁻¹) / 2 = r := by
  rw [bernsteinGrowth_def]
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : (r + Real.sqrt (1 + r ^ 2)) * (Real.sqrt (1 + r ^ 2) - r) = 1 := by
    nlinarith [hsq]
  have hinv : (r + Real.sqrt (1 + r ^ 2))⁻¹ = Real.sqrt (1 + r ^ 2) - r :=
    (eq_inv_of_mul_eq_one_right hprod).symm
  rw [hinv]
  ring

/-- Scaling monotonicity: $s \cdot \mathrm{bernsteinGrowth}(r) \le \mathrm{bernsteinGrowth}(s r)$
for $s \in [0, 1]$ and all $r \in \mathbb{R}$. -/
theorem mul_bernsteinGrowth_le {s r : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * bernsteinGrowth r ≤ bernsteinGrowth (s * r) := by
  rw [bernsteinGrowth_def, bernsteinGrowth_def, mul_add]
  have h1 : s * Real.sqrt (1 + r ^ 2) = Real.sqrt (s ^ 2 * (1 + r ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0]
  rw [h1]
  have h2 : s ^ 2 * (1 + r ^ 2) ≤ 1 + (s * r) ^ 2 := by
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith
  linarith [Real.sqrt_le_sqrt h2]

/-- The Lebesgue constant $\Lambda_{k-1}$ of order-$k$ ($k \ge 1$) Chebyshev-zero Lagrange
interpolation on $[-1, 1]$. -/
noncomputable def chebyshevZeroLebesgueConst (k : ℕ) (_hk : 1 ≤ k) : ℝ :=
  Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (k - 1))

/-- Definitional formula for `NumericalAnalysis.chebyshevZeroLebesgueConst`. -/
theorem chebyshevZeroLebesgueConst_def (k : ℕ) (hk : 1 ≤ k) :
    chebyshevZeroLebesgueConst k hk =
      Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (k - 1)) := by rfl

/-- The Chebyshev-zero Lebesgue constant is always at least $1$. -/
theorem one_le_chebyshevZeroLebesgueConst (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ chebyshevZeroLebesgueConst k hk :=
  Lagrange.one_le_lebesgueConstant (Polynomial.Chebyshev.chebyshevZeroNode_mem_Icc (k - 1))
    (Polynomial.Chebyshev.injective_chebyshevZeroNode (k - 1))

/-- Pointwise Lebesgue-function bound for the order-$k$ Chebyshev-zero Lagrange basis on
$[-1, 1]$. -/
theorem sum_abs_chebyshevZeroBasisFin_le_lebesgueConst (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j : Fin k, |chebyshevZeroBasisFin k hk j t| ≤ chebyshevZeroLebesgueConst k hk := by
  rw [chebyshevZeroLebesgueConst_def, Lagrange.lebesgueConstant_def]
  let tIcc : Set.Icc (-1 : ℝ) 1 := ⟨t, ht⟩
  have hsum :
      ∑ j : Fin k, |chebyshevZeroBasisFin k hk j t| =
        Lagrange.lebesgueFunction (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (k - 1)) tIcc := by
    rw [Lagrange.lebesgueFunction_apply]
    exact Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hk).symm) _ _ fun j ↦ by
      rw [chebyshevZeroBasisFin_def]; rfl
  rw [hsum]
  have hnn : 0 ≤ Lagrange.lebesgueFunction (-1) 1
      (Polynomial.Chebyshev.chebyshevZeroNode (k - 1)) tIcc := by
    rw [Lagrange.lebesgueFunction_apply]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm _ tIcc

/-- Explicit multivariate Chebyshev interpolation error bound for analytic Gevrey-1 functions on a
box of dimension `D` and $\ell^\infty$-diameter `diam`. -/
noncomputable def chebyshevAnalyticError (D : ℕ) (C_f γ_f diam : ℝ) (σ k : ℕ) (hk : 1 ≤ k) : ℝ :=
  2 * Real.exp 1 * (D : ℝ) * C_f * (chebyshevZeroLebesgueConst k hk + 1) ^ D *
    ((k : ℝ) + 1) ^ σ * (1 + diam / γ_f) * (bernsteinGrowth (2 * γ_f / diam)) ^ (-(k : ℤ))

/-- Definitional formula for `NumericalAnalysis.chebyshevAnalyticError`. -/
theorem chebyshevAnalyticError_def (D : ℕ) (C_f γ_f diam : ℝ) (σ k : ℕ) (hk : 1 ≤ k) :
    chebyshevAnalyticError D C_f γ_f diam σ k hk =
      2 * Real.exp 1 * (D : ℝ) * C_f * (chebyshevZeroLebesgueConst k hk + 1) ^ D *
        ((k : ℝ) + 1) ^ σ * (1 + diam / γ_f) *
        (bernsteinGrowth (2 * γ_f / diam)) ^ (-(k : ℤ)) := by rfl

/-- In dimension $D = 0$, `chebyshevAnalyticError` vanishes identically. -/
@[simp]
theorem chebyshevAnalyticError_zero_dim (C_f γ_f diam : ℝ) (σ k : ℕ) (hk : 1 ≤ k) :
    chebyshevAnalyticError 0 C_f γ_f diam σ k hk = 0 := by
  rw [chebyshevAnalyticError_def]; simp

/-- `chebyshevAnalyticError` is nonnegative whenever `0 ≤ C_f`, `0 ≤ γ_f`, and `0 ≤ diam`. -/
theorem chebyshevAnalyticError_nonneg (D : ℕ) {C_f γ_f diam : ℝ} (hCf : 0 ≤ C_f)
    (hγ : 0 ≤ γ_f) (hdiam : 0 ≤ diam) (σ k : ℕ) (hk : 1 ≤ k) :
    0 ≤ chebyshevAnalyticError D C_f γ_f diam σ k hk := by
  rw [chebyshevAnalyticError_def]
  have hL : 0 ≤ chebyshevZeroLebesgueConst k hk + 1 := by
    linarith [one_le_chebyshevZeroLebesgueConst k hk]
  have hbg : 0 ≤ bernsteinGrowth (2 * γ_f / diam) := (bernsteinGrowth_pos (by positivity)).le
  positivity

/-! ### 2. Private analytic and geometric helpers -/

private lemma sum_choose_add_eq (m n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j + m).choose j = (n + m + 1).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + m = n + m + 1 := by omega
    rw [h1, ← Nat.choose_succ_succ]

private lemma hasSum_negBinom (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun v : ℕ ↦ ((v + m).choose v : ℝ) * q ^ v) ((1 - q)⁻¹ ^ (m + 1)) := by
  induction m with
  | zero => simpa [pow_one] using hasSum_geometric_of_lt_one hq0 hq1
  | succ m ih =>
    have hg : HasSum (fun v : ℕ ↦ q ^ v) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0 hq1
    have hfn : Summable fun v : ℕ ↦ ‖((v + m).choose v : ℝ) * q ^ v‖ :=
      ih.summable.congr fun v ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hgn : Summable fun v : ℕ ↦ ‖q ^ v‖ :=
      hg.summable.congr fun v ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcp := hasSum_sum_range_mul_of_summable_norm hfn hgn
    rw [ih.tsum_eq, hg.tsum_eq, ← pow_succ] at hcp
    refine hcp.congr_fun fun n ↦ ?_
    have hterm :
        ∑ j ∈ Finset.range (n + 1), ((j + m).choose j : ℝ) * q ^ j * q ^ (n - j) =
          (∑ j ∈ Finset.range (n + 1), ((j + m).choose j : ℝ)) * q ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hterm, ← Nat.cast_sum, sum_choose_add_eq m n, Nat.add_assoc]

private lemma iteratedDerivWithin_subset_eq {f : ℝ → ℝ} {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ ∞ f t) :
    ∀ (v : ℕ) (x : ℝ), x ∈ s → iteratedDerivWithin v f s x = iteratedDerivWithin v f t x := by
  intro v; induction v with
  | zero => intro x _; simp [iteratedDerivWithin_zero]
  | succ v ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (fun y hy ↦ ih y hy) (ih x hx)]
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin v f t) t :=
      hf.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top v)) ht
    exact ((hdiff x (hst hx)).hasDerivWithinAt.mono hst).derivWithin (hs x hx)

private lemma iteratedDerivWithin_boxFromRef_comp {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Icc a b)) :
    ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      iteratedDerivWithin v (fun u ↦ g (boxFromRef a b u)) (Set.Icc (-1 : ℝ) 1) t =
        ((b - a) / 2) ^ v * iteratedDerivWithin v g (Set.Icc a b) (boxFromRef a b t) := by
  have huI : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have huab : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  intro v; induction v with
  | zero => intro t _; simp [iteratedDerivWithin_zero]
  | succ v ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (fun u hu ↦ ih u hu) (ih t ht)]
    have hdiffG : DifferentiableOn ℝ (iteratedDerivWithin v g (Set.Icc a b)) (Set.Icc a b) :=
      hg.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top v)) huab
    have hG : HasDerivWithinAt (iteratedDerivWithin v g (Set.Icc a b))
        (derivWithin (iteratedDerivWithin v g (Set.Icc a b)) (Set.Icc a b) (boxFromRef a b t))
        (Set.Icc a b) (boxFromRef a b t) :=
      (hdiffG (boxFromRef a b t) (boxFromRef_mem_Icc hab.le ht)).hasDerivWithinAt
    have hφ : HasDerivWithinAt (boxFromRef a b) ((b - a) / 2) (Set.Icc (-1 : ℝ) 1) t := by
      have h1 : HasDerivAt (fun u ↦ (a + b) / 2 + ((b - a) / 2) * u) ((b - a) / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul ((b - a) / 2)).const_add ((a + b) / 2)
      rw [show boxFromRef a b = fun u ↦ (a + b) / 2 + ((b - a) / 2) * u from
        funext (boxFromRef_def a b)]
      exact h1.hasDerivWithinAt
    have hmul := (hG.comp t hφ fun u hu ↦ boxFromRef_mem_Icc hab.le hu).const_mul
      (((b - a) / 2) ^ v)
    change derivWithin (fun y ↦ ((b - a) / 2) ^ v *
      (iteratedDerivWithin v g (Set.Icc a b) ∘ boxFromRef a b) y) (Set.Icc (-1 : ℝ) 1) t = _
    rw [hmul.derivWithin (huI t ht), pow_succ]; ring

private lemma dist_projIcc_lt_bernsteinSemiMinor {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ}
    (hw : w ∈ Complex.bernsteinEllipse ρ) :
    ‖w - ((Set.projIcc (-1 : ℝ) 1 (by norm_num) w.re : ℝ) : ℂ)‖ <
      Complex.bernsteinSemiMinor ρ := by
  rw [Complex.mem_bernsteinEllipse_iff hρ] at hw
  set a := Complex.bernsteinSemiMajor ρ
  set b := Complex.bernsteinSemiMinor ρ
  have ha0 : 0 < a := zero_lt_one.trans (Complex.one_lt_bernsteinSemiMajor hρ)
  have hb0 : 0 < b := Complex.bernsteinSemiMinor_pos hρ
  have hab : a ^ 2 - b ^ 2 = 1 :=
    Complex.bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq (zero_lt_one.trans hρ).ne'
  set t₀ : ℝ := (Set.projIcc (-1 : ℝ) 1 (by norm_num) w.re : ℝ)
  have hnorm_sq : ‖w - (t₀ : ℂ)‖ ^ 2 = (w.re - t₀) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [← sq_lt_sq₀ (norm_nonneg _) hb0.le, hnorm_sq]
  have hwre_sq : (w.re / a) ^ 2 < 1 := by linarith [sq_nonneg (w.im / b)]
  have hwim_sq : w.im ^ 2 < b ^ 2 * (1 - (w.re / a) ^ 2) := by
    have h1 : (w.im / b) ^ 2 < 1 - (w.re / a) ^ 2 := by linarith
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hb0)] at h1; linarith
  have hkey : w.re ^ 2 - b ^ 2 * (w.re / a) ^ 2 = (w.re / a) ^ 2 := by
    field_simp [ha0.ne']; nlinarith [hab]
  rcases le_or_gt w.re (-1) with hle | hgt
  · rw [show t₀ = -1 by simp [t₀, Set.projIcc_of_le_left _ hle]]
    nlinarith [hwre_sq, hwim_sq, hkey]
  · rcases le_or_gt w.re 1 with hle1 | hgt1
    · rw [show t₀ = w.re by simp [t₀, Set.projIcc_of_mem _ ⟨hgt.le, hle1⟩]]
      nlinarith [hwim_sq, sq_pos_of_pos hb0, sq_nonneg (w.re / a)]
    · rw [show t₀ = 1 by simp [t₀, Set.projIcc_of_right_le _ hgt1.le]]
      nlinarith [hwre_sq, hwim_sq, hkey]

/-! ### 3. 1D Real-Analytic Continuation to a Bernstein Ellipse -/

/-- **One-dimensional real-analytic continuation to a Bernstein ellipse**: if
$g \in C^\infty([a, b])$ satisfies the Gevrey-1 iterated derivative bounds
$$
  \bigl|g^{(v)}(t)\bigr|
  \le C_f\,\frac{(v + \sigma - 1)!}{\gamma_f^v\,(\sigma - 1)!}
$$
for all $v \in \mathbb{N}$ and $t \in [a, b]$, then the affine pullback $t \mapsto g(\phi_{a,b}(t))$
admits a holomorphic extension $F$ to the open Bernstein ellipse $\mathcal{E}_\rho$ with
$\rho = \mathrm{bernsteinGrowth}\!\bigl(\frac{k}{k+1} \cdot \frac{2 \gamma_f}{\mathrm{diam}}\bigr)$
satisfying $\sup_{w \in \mathcal{E}_\rho} \|F(w)\| \le C_f (k + 1)^\sigma$. -/
theorem exists_holomorphic_bernsteinEllipse_of_iteratedDerivWithin
    {a b diam C_f γ_f : ℝ} {σ k : ℕ} (hab : a ≤ b) (hdiam : 0 < diam) (hba : b - a ≤ diam)
    (hCf : 0 ≤ C_f) (hγ : 0 < γ_f) (hσ : 1 ≤ σ) (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg_smooth : ContDiffOn ℝ ∞ g (Set.Icc a b))
    (hg_bound : ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc a b →
      |iteratedDerivWithin v g (Set.Icc a b) t| ≤
        C_f * ((v + σ - 1).factorial : ℝ) / (γ_f ^ v * ((σ - 1).factorial : ℝ))) :
    let s : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    let ρ : ℝ := bernsteinGrowth (s * (2 * γ_f / diam))
    1 < ρ ∧ ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) ∧
      (∀ t : Set.Icc (-1 : ℝ) 1, F (t.val : ℂ) = (g (boxFromRef a b t.val) : ℂ)) ∧
      ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ C_f * ((k : ℝ) + 1) ^ σ := by
  intro s ρ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hs_pos : 0 < s := by positivity
  have hs_lt_one : s < 1 := by
    change (k : ℝ) / ((k : ℝ) + 1) < 1; rw [div_lt_one (by positivity)]; linarith
  have hρ : 1 < ρ := one_lt_bernsteinGrowth (mul_pos hs_pos (by positivity))
  refine ⟨hρ, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨fun _ ↦ (g a : ℂ), differentiableOn_const _, ?_, ?_⟩
    · intro t; rw [show boxFromRef a a t.val = a by rw [boxFromRef_def]; ring]
    · intro _ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h0 := hg_bound 0 a ⟨le_rfl, le_rfl⟩
      rw [iteratedDerivWithin_zero, zero_add, pow_zero, one_mul,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at h0
      have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ σ := one_le_pow₀ (by linarith)
      nlinarith
  · set h : ℝ := (b - a) / 2
    have hh_pos : 0 < h := by simp only [h]; linarith
    set R : ℝ := γ_f / h
    have hR_pos : 0 < R := div_pos hγ hh_pos
    have hr_le_R : 2 * γ_f / diam ≤ R := by
      simp only [R, h]; rw [div_le_div_iff₀ hdiam (by linarith)]; nlinarith
    have hsR_lt : s * R < R := by nlinarith
    set gtilde : ℝ → ℝ := fun t ↦ g (boxFromRef a b t)
    have hgtilde_smooth : ContDiffOn ℝ ∞ gtilde (Set.Icc (-1 : ℝ) 1) := by
      have hφ : ContDiffOn ℝ ∞ (boxFromRef a b) (Set.Icc (-1 : ℝ) 1) := by
        rw [show boxFromRef a b = fun u ↦ (a + b) / 2 + ((b - a) / 2) * u from
          funext (boxFromRef_def a b)]
        fun_prop
      exact hg_smooth.comp hφ fun u hu ↦ boxFromRef_mem_Icc hab_lt.le hu
    have hgtilde_bound : ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        |iteratedDerivWithin v gtilde (Set.Icc (-1 : ℝ) 1) t| / (v.factorial : ℝ) ≤
          C_f * ((v + (σ - 1)).choose v : ℝ) / R ^ v := by
      intro v t ht
      rw [iteratedDerivWithin_boxFromRef_comp hab_lt hg_smooth v t ht, abs_mul,
        abs_pow, abs_of_pos hh_pos]
      have hb1 := hg_bound v (boxFromRef a b t) (boxFromRef_mem_Icc hab_lt.le ht)
      have hchoose_nat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right v (σ - 1))
      rw [Nat.add_sub_cancel_left] at hchoose_nat
      have hchoose : ((v + (σ - 1)).choose v : ℝ) * (v.factorial : ℝ) *
          ((σ - 1).factorial : ℝ) = ((v + (σ - 1)).factorial : ℝ) := by exact_mod_cast hchoose_nat
      rw [show v + σ - 1 = v + (σ - 1) by omega] at hb1
      have hfac_v : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos v)
      have hfac_s : (0 : ℝ) < ((σ - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (σ - 1))
      have hstep : h ^ v * |iteratedDerivWithin v g (Set.Icc a b) (boxFromRef a b t)| /
          (v.factorial : ℝ) ≤ h ^ v * (C_f * ((v + (σ - 1)).factorial : ℝ) /
            (γ_f ^ v * ((σ - 1).factorial : ℝ))) / (v.factorial : ℝ) := by gcongr
      refine hstep.trans_eq ?_
      rw [show R ^ v = γ_f ^ v / h ^ v from div_pow γ_f h v, ← hchoose]
      field_simp [hfac_v.ne', hfac_s.ne', hγ.ne', hh_pos.ne']
    let coeff : ℝ → ℕ → ℂ := fun t₀ v ↦
      ((iteratedDerivWithin v gtilde (Set.Icc (-1 : ℝ) 1) t₀ / (v.factorial : ℝ) : ℝ) : ℂ)
    let P : ℝ → ℂ → ℂ := fun t₀ z ↦ ∑' v : ℕ, coeff t₀ v * (z - (t₀ : ℂ)) ^ v
    have hcoeff_norm : ∀ (t₀ : ℝ), t₀ ∈ Set.Icc (-1 : ℝ) 1 → ∀ v : ℕ,
        ‖coeff t₀ v‖ ≤ C_f * ((v + (σ - 1)).choose v : ℝ) / R ^ v := fun t₀ ht₀ v ↦ by
      simpa [coeff, Complex.norm_real, Real.norm_eq_abs, abs_div] using hgtilde_bound v t₀ ht₀
    have hP_summable : ∀ (t₀ : ℝ), t₀ ∈ Set.Icc (-1 : ℝ) 1 → ∀ z : ℂ, ‖z - (t₀ : ℂ)‖ < R →
        Summable (fun v : ℕ ↦ ‖coeff t₀ v * (z - (t₀ : ℂ)) ^ v‖) := by
      intro t₀ ht₀ z hz
      set q := ‖z - (t₀ : ℂ)‖ / R
      have hdom := (hasSum_negBinom (σ - 1) (by positivity)
        ((div_lt_one hR_pos).mpr hz)).summable.mul_left C_f
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) hdom
      rw [norm_mul, norm_pow]
      calc ‖coeff t₀ v‖ * ‖z - (t₀ : ℂ)‖ ^ v
          ≤ (C_f * ((v + (σ - 1)).choose v : ℝ) / R ^ v) * ‖z - (t₀ : ℂ)‖ ^ v := by
              gcongr; exact hcoeff_norm t₀ ht₀ v
        _ = C_f * (((v + (σ - 1)).choose v : ℝ) * q ^ v) := by rw [div_pow]; ring
    have hP_norm : ∀ (t₀ : ℝ), t₀ ∈ Set.Icc (-1 : ℝ) 1 → ∀ z : ℂ, ‖z - (t₀ : ℂ)‖ < R →
        ‖P t₀ z‖ ≤ C_f * (1 - ‖z - (t₀ : ℂ)‖ / R)⁻¹ ^ σ := by
      intro t₀ ht₀ z hz
      set q := ‖z - (t₀ : ℂ)‖ / R
      have hsum_dom : HasSum (fun v : ℕ ↦ C_f * (((v + (σ - 1)).choose v : ℝ) * q ^ v))
          (C_f * (1 - q)⁻¹ ^ σ) := by
        simpa [Nat.sub_add_cancel hσ] using
          (hasSum_negBinom (σ - 1) (by positivity) ((div_lt_one hR_pos).mpr hz)).mul_left C_f
      calc ‖P t₀ z‖ ≤ ∑' v : ℕ, ‖coeff t₀ v * (z - (t₀ : ℂ)) ^ v‖ :=
              norm_tsum_le_tsum_norm (hP_summable t₀ ht₀ z hz)
        _ ≤ ∑' v : ℕ, C_f * (((v + (σ - 1)).choose v : ℝ) * q ^ v) := by
              refine Summable.tsum_le_tsum (fun v ↦ ?_) (hP_summable t₀ ht₀ z hz) hsum_dom.summable
              rw [norm_mul, norm_pow]
              calc ‖coeff t₀ v‖ * ‖z - (t₀ : ℂ)‖ ^ v
                  ≤ (C_f * ((v + (σ - 1)).choose v : ℝ) / R ^ v) * ‖z - (t₀ : ℂ)‖ ^ v := by
                      gcongr; exact hcoeff_norm t₀ ht₀ v
                _ = C_f * (((v + (σ - 1)).choose v : ℝ) * q ^ v) := by rw [div_pow]; ring
        _ = C_f * (1 - q)⁻¹ ^ σ := hsum_dom.tsum_eq
    have hP_analytic : ∀ (t₀ : ℝ), t₀ ∈ Set.Icc (-1 : ℝ) 1 →
        AnalyticOnNhd ℂ (P t₀) (Metric.ball (t₀ : ℂ) R) := by
      intro t₀ ht₀
      let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (coeff t₀)
      let rR : NNReal := ⟨R, hR_pos.le⟩
      have hrad : (rR : ENNReal) ≤ p.radius := by
        refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
        have hr_lt : (r : ℝ) < R := ENNReal.coe_lt_coe.mp hr
        refine p.le_radius_of_summable ?_
        have hsum := hP_summable t₀ ht₀ ((t₀ : ℂ) + (r : ℂ)) (by
          simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg] using hr_lt)
        refine hsum.congr fun v ↦ ?_
        simp only [p, FormalMultilinearSeries.ofScalars_norm, add_sub_cancel_left, norm_mul,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]
      have hfps : HasFPowerSeriesOnBall (P t₀) p (t₀ : ℂ) (rR : ENNReal) :=
        { r_le := hrad
          r_pos := ENNReal.coe_pos.mpr hR_pos
          hasSum := fun {y} hy ↦ by
            rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
            have hyR : ‖y‖ < R := hy
            have hsum : Summable (fun v : ℕ ↦ coeff t₀ v * y ^ v) :=
              ((hP_summable t₀ ht₀ ((t₀ : ℂ) + y) (by simpa using hyR)).of_norm).congr
                fun v ↦ by simp
            have heq : (fun n : ℕ ↦ p n fun _ : Fin n ↦ y) = fun n : ℕ ↦ coeff t₀ n * y ^ n :=
              funext fun n ↦ by simp [p, smul_eq_mul, mul_comm]
            rw [heq]; simpa [P, add_sub_cancel_left] using hsum.hasSum }
      have hball : Metric.eball (t₀ : ℂ) (rR : ENNReal) = Metric.ball (t₀ : ℂ) R := Metric.eball_coe
      rw [← hball]; exact hfps.analyticOnNhd
    have hP_real : ∀ (t₀ t : ℝ), t₀ ∈ Set.Icc (-1 : ℝ) 1 → t ∈ Set.Icc (-1 : ℝ) 1 →
        |t - t₀| < R → P t₀ (t : ℂ) = (gtilde t : ℂ) := by
      intro t₀ t ht₀ ht hdist
      rcases eq_or_ne t₀ t with rfl | hne
      · simp only [P, sub_self]
        rw [tsum_eq_single 0 (fun v hv ↦ by simp [zero_pow hv])]
        simp [coeff, iteratedDerivWithin_zero]
      · have huIcc : Set.uIcc t₀ t ⊆ Set.Icc (-1 : ℝ) 1 := Set.uIcc_subset_Icc ht₀ ht
        have huniq : UniqueDiffOn ℝ (Set.uIcc t₀ t) := uniqueDiffOn_uIcc hne
        have hsub_eq : ∀ (v : ℕ) (y : ℝ), y ∈ Set.uIcc t₀ t →
            iteratedDerivWithin v gtilde (Set.uIcc t₀ t) y =
              iteratedDerivWithin v gtilde (Set.Icc (-1 : ℝ) 1) y :=
          iteratedDerivWithin_subset_eq huIcc huniq (uniqueDiffOn_Icc (by norm_num)) hgtilde_smooth
        have hreal_sum :
            HasSum (fun v : ℕ ↦
              (iteratedDerivWithin v gtilde (Set.Icc (-1 : ℝ) 1) t₀ / (v.factorial : ℝ)) *
                (t - t₀) ^ v) (gtilde t) := by
          rw [hasSum_iff_tendsto_nat_of_summable_norm]
          · set q := |t - t₀| / R
            have hdom_tendsto : Filter.Tendsto
                (fun N : ℕ ↦ C_f * (((N + (σ - 1)).choose N : ℝ) * q ^ N))
                Filter.atTop (𝓝 0) :=
              ((hasSum_negBinom (σ - 1) (by positivity)
                ((div_lt_one hR_pos).mpr hdist)).summable.mul_left C_f).tendsto_atTop_zero
            rw [Metric.tendsto_atTop] at hdom_tendsto ⊢
            intro ε hε
            obtain ⟨N₀, hN₀⟩ := hdom_tendsto ε hε
            refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
            obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
            have hcont : ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) gtilde (Set.uIcc t₀ t) :=
              (hgtilde_smooth.mono huIcc).of_le (WithTop.coe_le_coe.mpr le_top)
            have hdiff : DifferentiableOn ℝ
                (iteratedDerivWithin M gtilde (Set.uIcc t₀ t)) (Set.uIoo t₀ t) :=
              (hcont.differentiableOn_iteratedDerivWithin (by norm_cast; omega) huniq).mono
                Set.Ioo_subset_Icc_self
            obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange hne
              (hcont.of_le (by norm_cast; omega)) hdiff
            have htp :
                ∑ v ∈ Finset.range (M + 1),
                    (iteratedDerivWithin v gtilde (Set.Icc (-1 : ℝ) 1) t₀ / (v.factorial : ℝ)) *
                      (t - t₀) ^ v =
                  taylorWithinEval gtilde M (Set.uIcc t₀ t) t₀ t := by
              rw [taylor_within_apply]
              exact Finset.sum_congr rfl fun v _ ↦ by
                rw [hsub_eq v t₀ Set.left_mem_uIcc, smul_eq_mul]; ring
            rw [Real.dist_eq, abs_sub_comm, htp, hrem,
              hsub_eq (M + 1) x' (Set.Ioo_subset_Icc_self hx')]
            have hbound := hgtilde_bound (M + 1) x' (huIcc (Set.Ioo_subset_Icc_self hx'))
            have hlt_ε := hN₀ (M + 1) (by omega)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt_ε
            have hq_pow : q ^ (M + 1) = |t - t₀| ^ (M + 1) / R ^ (M + 1) := div_pow _ _ _
            calc |iteratedDerivWithin (M + 1) gtilde (Set.Icc (-1 : ℝ) 1) x' *
                    (t - t₀) ^ (M + 1) / ((M + 1).factorial : ℝ)|
                = (|iteratedDerivWithin (M + 1) gtilde (Set.Icc (-1 : ℝ) 1) x'| /
                    ((M + 1).factorial : ℝ)) * |t - t₀| ^ (M + 1) := by
                    rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]; ring
              _ ≤ (C_f * (((M + 1) + (σ - 1)).choose (M + 1) : ℝ) / R ^ (M + 1)) *
                    |t - t₀| ^ (M + 1) := by gcongr
              _ = C_f * ((((M + 1) + (σ - 1)).choose (M + 1) : ℝ) * q ^ (M + 1)) := by
                    rw [hq_pow]; ring
              _ < ε := hlt_ε
          · have hdistC : ‖(t : ℂ) - (t₀ : ℂ)‖ < R := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hdist
            refine (hP_summable t₀ ht₀ (t : ℂ) hdistC).congr fun v ↦ ?_
            simp only [coeff, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
              ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
        have hP_eq : P t₀ (t : ℂ) = ((∑' v : ℕ,
            (iteratedDerivWithin v gtilde (Set.Icc (-1 : ℝ) 1) t₀ / (v.factorial : ℝ)) *
              (t - t₀) ^ v : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]
          exact tsum_congr fun v ↦ by
            simp only [coeff, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        rw [hP_eq, hreal_sum.tsum_eq]
    have hP_glue : ∀ (t₁ t₂ : ℝ), t₁ ∈ Set.Icc (-1 : ℝ) 1 → t₂ ∈ Set.Icc (-1 : ℝ) 1 →
        ∀ z : ℂ, z ∈ Metric.ball (t₁ : ℂ) R → z ∈ Metric.ball (t₂ : ℂ) R →
        P t₁ z = P t₂ z := by
      intro t₁ t₂ ht₁ ht₂ z hz₁ hz₂
      let U : Set ℂ := Metric.ball (t₁ : ℂ) R ∩ Metric.ball (t₂ : ℂ) R
      have hU_pre : IsPreconnected U :=
        ((convex_ball (t₁ : ℂ) R).inter (convex_ball (t₂ : ℂ) R)).isPreconnected
      let m : ℝ := (t₁ + t₂) / 2
      have hm_Icc : m ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by dsimp only [m]; linarith [ht₁.1, ht₂.1], by dsimp only [m]; linarith [ht₁.2, ht₂.2]⟩
      have hdist_12 : |t₁ - t₂| < 2 * R := by
        have h3 := dist_triangle_left (t₁ : ℂ) (t₂ : ℂ) z
        have h4 : dist (t₁ : ℂ) (t₂ : ℂ) = |t₁ - t₂| := by
          rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h1 : dist z (t₁ : ℂ) < R := hz₁
        have h2 : dist z (t₂ : ℂ) < R := hz₂
        linarith
      have hm_U : (m : ℂ) ∈ U := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, show m - t₁ = -(t₁ - t₂) / 2 by simp only [m]; ring,
            abs_div, abs_neg, abs_two]
          linarith
        · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, show m - t₂ = (t₁ - t₂) / 2 by simp only [m]; ring,
            abs_div, abs_two]
          linarith
      have hfreq : ∃ᶠ w in 𝓝[≠] (m : ℂ), P t₁ w = P t₂ w := by
        rw [Filter.frequently_iff]
        intro V hV
        obtain ⟨W, hW_open, hmW, hWV⟩ := mem_nhdsWithin.mp hV
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp
          (hW_open.inter (Metric.isOpen_ball.inter Metric.isOpen_ball)) (m : ℂ) ⟨hmW, hm_U⟩
        let t' : ℝ := if m < 1 then min 1 (m + δ / 2) else max (-1) (m - δ / 2)
        have ht'_Icc : t' ∈ Set.Icc (-1 : ℝ) 1 := by
          dsimp only [t']; split_ifs
          · exact ⟨le_min (by norm_num) (by linarith [hm_Icc.1, hδ_pos]), min_le_left _ _⟩
          · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hm_Icc.2, hδ_pos])⟩
        have ht'_ne : t' ≠ m := by
          dsimp only [t']; split_ifs with hlt
          · exact ne_of_gt (lt_min hlt (by linarith))
          · exact ne_of_lt (max_lt (by linarith [hm_Icc.1, hm_Icc.2]) (by linarith))
        have ht'_dist : |t' - m| < δ := by
          dsimp only [t']; split_ifs with hlt
          · have h1 : m < min 1 (m + δ / 2) := lt_min hlt (by linarith)
            have h2 : min 1 (m + δ / 2) ≤ m + δ / 2 := min_le_right _ _
            rw [abs_of_pos (by linarith)]; linarith
          · have h1 : max (-1) (m - δ / 2) < m :=
              max_lt (by linarith [hm_Icc.1, hm_Icc.2]) (by linarith)
            have h2 : m - δ / 2 ≤ max (-1) (m - δ / 2) := le_max_right _ _
            rw [abs_of_neg (by linarith)]; linarith
        have ht'_mem : (t' : ℂ) ∈ W ∩ U := hδ_ball (by
          rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]
          exact ht'_dist)
        refine ⟨(t' : ℂ),
          hWV ⟨ht'_mem.1, Set.mem_compl_singleton_iff.mpr (by exact_mod_cast ht'_ne)⟩, ?_⟩
        have ht'_d1 : |t' - t₁| < R := by
          have := ht'_mem.2.1
          rwa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at this
        have ht'_d2 : |t' - t₂| < R := by
          have := ht'_mem.2.2
          rwa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at this
        rw [hP_real t₁ t' ht₁ ht'_Icc ht'_d1, hP_real t₂ t' ht₂ ht'_Icc ht'_d2]
      exact ((hP_analytic t₁ ht₁).mono Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
        ((hP_analytic t₂ ht₂).mono Set.inter_subset_right) hU_pre hm_U hfreq ⟨hz₁, hz₂⟩
    let proj : ℂ → ℝ := fun w ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) w.re : ℝ)
    let F : ℂ → ℂ := fun w ↦ P (proj w) w
    have hproj_mem : ∀ w : ℂ, proj w ∈ Set.Icc (-1 : ℝ) 1 :=
        fun w ↦ (Set.projIcc _ _ _ w.re).property
    have hproj_dist : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖w - (proj w : ℂ)‖ < s * R := by
      intro w hw
      have h2 : Complex.bernsteinSemiMinor ρ = s * (2 * γ_f / diam) := by
        rw [Complex.bernsteinSemiMinor_def]
        exact bernsteinGrowth_sub_inv_div_two (s * (2 * γ_f / diam))
      calc ‖w - (proj w : ℂ)‖ < s * (2 * γ_f / diam) :=
              h2 ▸ dist_projIcc_lt_bernsteinSemiMinor hρ hw
        _ ≤ s * R := mul_le_mul_of_nonneg_left hr_le_R hs_pos.le
    refine ⟨F, ?_, ?_, ?_⟩
    · intro w hw
      have hdist_w : ‖w - (proj w : ℂ)‖ < R := (hproj_dist w hw).trans hsR_lt
      have hdiff_P : DifferentiableAt ℂ (P (proj w)) w :=
        ((hP_analytic (proj w) (hproj_mem w)) w
          (by rwa [Metric.mem_ball, Complex.dist_eq])).differentiableAt
      have hev : F =ᶠ[𝓝 w] P (proj w) := by
        have hV_open : IsOpen (Metric.ball (proj w : ℂ) R ∩ Complex.bernsteinEllipse ρ) :=
          Metric.isOpen_ball.inter (Complex.isOpen_bernsteinEllipse hρ)
        refine Filter.eventually_of_mem (hV_open.mem_nhds
          ⟨by rwa [Metric.mem_ball, Complex.dist_eq], hw⟩) fun z hz ↦ ?_
        exact hP_glue (proj z) (proj w) (hproj_mem z) (hproj_mem w) z
          (by rw [Metric.mem_ball, Complex.dist_eq]; exact (hproj_dist z hz.2).trans hsR_lt) hz.1
      exact (hdiff_P.congr_of_eventuallyEq hev).differentiableWithinAt
    · intro t
      have hproj_t : proj (t.val : ℂ) = t.val := by simp [proj, Set.projIcc_of_mem _ t.property]
      simp only [F, hproj_t]
      exact hP_real t.val t.val t.property t.property (by simpa using hR_pos)
    · intro w hw
      have hdist_w : ‖w - (proj w : ℂ)‖ < s * R := hproj_dist w hw
      have hq_le : ‖w - (proj w : ℂ)‖ / R ≤ s := (div_le_iff₀ hR_pos).mpr hdist_w.le
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt_one
      have h1q_pos : 0 < 1 - ‖w - (proj w : ℂ)‖ / R := by linarith
      have h1q_le : (1 - ‖w - (proj w : ℂ)‖ / R)⁻¹ ≤ (1 - s)⁻¹ :=
        inv_anti₀ h1s_pos (by linarith)
      have h1s_eq : (1 - s)⁻¹ = (k : ℝ) + 1 := by
        simp only [s]; have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        field_simp [hk1.ne']; ring
      calc ‖F w‖ ≤ C_f * (1 - ‖w - (proj w : ℂ)‖ / R)⁻¹ ^ σ :=
              hP_norm (proj w) (hproj_mem w) w (hdist_w.trans hsR_lt)
        _ ≤ C_f * (1 - s)⁻¹ ^ σ := by gcongr
        _ = C_f * ((k : ℝ) + 1) ^ σ := by rw [h1s_eq]

/-! ### 4. Multivariate Tensor-Product Chebyshev Interpolation Error Bound -/

private noncomputable def coordInterpOp' {D : ℕ} (B : AxisBox D) (k : ℕ) (hk : 1 ≤ k) (r : Fin D)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ j : Fin k,
    g (updateCoord x r (boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin k hk j))) *
      chebyshevZeroBasisFin k hk j (boxToRef (B.lower r) (B.upper r) (x r))

private noncomputable def partialTensorInterp' {D : ℕ} (B : AxisBox D) (k : ℕ) (hk : 1 ≤ k)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  if hm : m ≤ D then
    ∑ α : Fin m → Fin k,
      f (WithLp.toLp 2 fun r : Fin D ↦
          if hr : (r : ℕ) < m then
            boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin k hk (α ⟨r.val, hr⟩))
          else x r) *
        ∏ i : Fin m, chebyshevZeroBasisFin k hk (α i)
          (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
            (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
                (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩))
  else 0

private def finProdEquiv' (m k : ℕ) : (Fin m → Fin k) × Fin k ≃ (Fin (m + 1) → Fin k) where
  toFun p i := Fin.lastCases p.2 p.1 i
  invFun β := (fun i : Fin m ↦ β i.castSucc, β (Fin.last m))
  left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
  right_inv β := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp

private lemma partialTensorInterp'_zero {D : ℕ} (B : AxisBox D) (k : ℕ) (hk : 1 ≤ k)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialTensorInterp' B k hk 0 f x = f x := by
  simp only [partialTensorInterp', Nat.zero_le, ↓reduceDIte, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, Nat.not_lt_zero]
  rw [Fintype.sum_unique]

private lemma partialTensorInterp'_D_eq {D : ℕ} (B : AxisBox D) (k : ℕ) (hk : 1 ≤ k)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialTensorInterp' B k hk D f x = tensorChebyshevInterp B k hk f x := by
  simp only [partialTensorInterp', le_rfl, ↓reduceDIte, tensorChebyshevInterp_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; congr 1; ext r; simp [r.isLt]

private lemma partialTensorInterp'_sub {D : ℕ} (B : AxisBox D) (k : ℕ) (hk : 1 ≤ k)
    (m : ℕ) (hm : m ≤ D) (f g : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialTensorInterp' B k hk m (fun z ↦ f z - g z) x =
      partialTensorInterp' B k hk m f x - partialTensorInterp' B k hk m g x := by
  simp only [partialTensorInterp', hm, ↓reduceDIte, sub_mul, Finset.sum_sub_distrib]

private lemma partialTensorInterp'_comm_step {D : ℕ} (B : AxisBox D) (k : ℕ) (hk : 1 ≤ k)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) {m : ℕ} (hm : m < D) (z : EuclideanSpace ℝ (Fin D)) :
    partialTensorInterp' B k hk (m + 1) f z =
      partialTensorInterp' B k hk m (coordInterpOp' B k hk ⟨m, hm⟩ f) z := by
  have hm1 : m + 1 ≤ D := Nat.succ_le_of_lt hm
  simp only [partialTensorInterp', hm1, Nat.le_of_lt hm, ↓reduceDIte]
  let e := finProdEquiv' m k
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [coordInterpOp', Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt :
      (WithLp.toLp 2 fun r : Fin D ↦
          if hr : (r : ℕ) < m + 1 then
            boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin k hk (e (α, j) ⟨r.val, hr⟩))
          else z r) =
        updateCoord (WithLp.toLp 2 fun r : Fin D ↦
            if hr : (r : ℕ) < m then
              boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin k hk (α ⟨r.val, hr⟩))
            else z r) ⟨m, hm⟩
          (boxFromRef (B.lower ⟨m, hm⟩) (B.upper ⟨m, hm⟩) (chebyshevZeroNodeFin k hk j)) := by
    ext r
    by_cases hrm : (r : ℕ) < m
    · have hrm1 : (r : ℕ) < m + 1 := Nat.lt_succ_of_lt hrm
      have hne : r ≠ ⟨m, hm⟩ := fun h ↦ (Nat.ne_of_lt hrm) (congr_arg Fin.val h)
      change (if hr : (r : ℕ) < m + 1 then _ else _) = _
      rw [updateCoord_apply_ne _ hne]; simp only [hrm1, ↓reduceDIte]
      change _ = if hr : (r : ℕ) < m then _ else _
      simp only [hrm, ↓reduceDIte]
      change boxFromRef (B.lower r) (B.upper r)
          (chebyshevZeroNodeFin k hk (Fin.lastCases j α ⟨r.val, hrm1⟩)) = _
      rw [show (⟨r.val, hrm1⟩ : Fin (m + 1)) = Fin.castSucc ⟨r.val, hrm⟩ from rfl,
        Fin.lastCases_castSucc]
    · by_cases hreq : (r : ℕ) = m
      · have hrm1 : (r : ℕ) < m + 1 := by omega
        have hfin : r = ⟨m, hm⟩ := Fin.ext hreq; subst hfin
        change (if hr : (⟨m, hm⟩ : Fin D).val < m + 1 then _ else _) = _
        rw [updateCoord_apply_same]; simp only [hrm1, ↓reduceDIte]
        change boxFromRef (B.lower ⟨m, hm⟩) (B.upper ⟨m, hm⟩)
            (chebyshevZeroNodeFin k hk (Fin.lastCases j α ⟨m, hrm1⟩)) = _
        rw [show (⟨m, hrm1⟩ : Fin (m + 1)) = Fin.last m from rfl, Fin.lastCases_last]
      · have hrm1 : ¬ (r : ℕ) < m + 1 := by omega
        have hne : r ≠ ⟨m, hm⟩ := fun h ↦ hreq (congr_arg Fin.val h)
        change (if hr : (r : ℕ) < m + 1 then _ else _) = _
        rw [updateCoord_apply_ne _ hne]; simp only [hrm1, ↓reduceDIte]
        change _ = if hr : (r : ℕ) < m then _ else _
        simp only [hrm, ↓reduceDIte]
  have hprod :
      ∏ i : Fin (m + 1), chebyshevZeroBasisFin k hk (e (α, j) i)
          (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm1⟩)
            (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm1⟩)
            (z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm1⟩)) =
        (∏ i : Fin m, chebyshevZeroBasisFin k hk (α i)
            (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hm)⟩)
              (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hm)⟩)
              (z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hm)⟩))) *
          chebyshevZeroBasisFin k hk j
            (boxToRef (B.lower ⟨m, hm⟩) (B.upper ⟨m, hm⟩) (z ⟨m, hm⟩)) := by
    rw [Fin.prod_univ_castSucc]; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [e, finProdEquiv']
    · simp [e, finProdEquiv']
  rw [hpt, hprod]; simp only [lt_self_iff_false, ↓reduceDIte]; ring

private lemma abs_partialTensorInterp'_le {D : ℕ} (B : AxisBox D) (k : ℕ) (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin D) → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hg : ∀ z ∈ B.toSet, |g z| ≤ E) (m : ℕ) (hm : m ≤ D) {x : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ B.toSet) :
    |partialTensorInterp' B k hk m g x| ≤ (chebyshevZeroLebesgueConst k hk) ^ m * E := by
  simp only [partialTensorInterp', hm, ↓reduceDIte]
  have hmem : ∀ α : Fin m → Fin k,
      (WithLp.toLp 2 fun r : Fin D ↦
        if hr : (r : ℕ) < m then
          boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin k hk (α ⟨r.val, hr⟩))
        else x r) ∈ B.toSet := fun α r ↦ by
    change (if hr : (r : ℕ) < m then
        boxFromRef (B.lower r) (B.upper r) (chebyshevZeroNodeFin k hk (α ⟨r.val, hr⟩))
      else x r) ∈ Set.Icc (B.lower r) (B.upper r)
    split_ifs
    · exact boxFromRef_mem_Icc (B.lower_le r) (chebyshevZeroNodeFin_mem_Icc k hk _)
    · exact hx r
  calc |∑ α : Fin m → Fin k, g _ * ∏ i : Fin m, chebyshevZeroBasisFin k hk (α i) _|
      ≤ ∑ α : Fin m → Fin k, |g _| * ∏ i : Fin m, |chebyshevZeroBasisFin k hk (α i) _| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun α _ ↦ by rw [abs_mul, Finset.abs_prod]
    _ ≤ ∑ α : Fin m → Fin k, E * ∏ i : Fin m, |chebyshevZeroBasisFin k hk (α i) _| :=
          Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right (hg _ (hmem α))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = E * ∏ i : Fin m, ∑ j : Fin k, |chebyshevZeroBasisFin k hk j
          (boxToRef (B.lower ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
            (B.upper ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
                (x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩))| := by
          rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ E * ∏ _i : Fin m, chebyshevZeroLebesgueConst k hk := by
          gcongr with i _
          exact sum_abs_chebyshevZeroBasisFin_le_lebesgueConst k hk
            (boxToRef_mem_Icc (B.lower_le _) (hx _))
    _ = (chebyshevZeroLebesgueConst k hk) ^ m * E := by simp [mul_comm]

private lemma abs_sub_coordInterpOp'_le {D : ℕ} (B : AxisBox D) (k : ℕ) (hk : 1 ≤ k)
    {ρ M : ℝ} (hρ : 1 < ρ) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_cont : ContinuousOn f B.toSet)
    (r : Fin D) {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ B.toSet)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t : Set.Icc (-1 : ℝ) 1,
      F (t.val : ℂ) = (f (updateCoord x r (boxFromRef (B.lower r) (B.upper r) t.val)) : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    |f x - coordInterpOp' B k hk r f x| ≤ 4 * M * ρ ^ (-((k - 1 : ℕ) : ℤ)) / (ρ - 1) := by
  let sliceMap : Set.Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin D) :=
    fun t ↦ updateCoord x r (boxFromRef (B.lower r) (B.upper r) t.val)
  have hslice_cont : Continuous sliceMap := by
    refine (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.comp (continuous_pi fun s ↦ ?_)
    by_cases hsr : s = r
    · subst hsr; simp only [Function.update_self, boxFromRef_def]; fun_prop
    · simp only [Function.update_of_ne hsr]; exact continuous_const
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ f (sliceMap t), hf_cont.comp_continuous hslice_cont fun t ↦
      updateCoord_mem_toSet hx r (boxFromRef_mem_Icc (B.lower_le r) t.property)⟩
  let t₀ : Set.Icc (-1 : ℝ) 1 :=
    ⟨boxToRef (B.lower r) (B.upper r) (x r), boxToRef_mem_Icc (B.lower_le r) (hx r)⟩
  have hgx : g t₀ = f x := by
    change f (updateCoord x r (boxFromRef (B.lower r) (B.upper r)
      (boxToRef (B.lower r) (B.upper r) (x r)))) = f x
    rw [boxFromRef_boxToRef (hx r), updateCoord_self]
  have hproj :
      Polynomial.Chebyshev.chebyshevZeroProjector (k - 1) g t₀ = coordInterpOp' B k hk r f x := by
    rw [Polynomial.Chebyshev.chebyshevZeroProjector_def, Lagrange.nodalProjector_apply,
      coordInterpOp']
    exact (Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hk).symm) _ _ fun _ ↦ rfl).symm
  calc |f x - coordInterpOp' B k hk r f x|
      = ‖(g - Polynomial.Chebyshev.chebyshevZeroProjector (k - 1) g) t₀‖ := by
          rw [sub_apply, hgx, hproj, Real.norm_eq_abs]
    _ ≤ ‖g - Polynomial.Chebyshev.chebyshevZeroProjector (k - 1) g‖ :=
          ContinuousMap.norm_coe_le_norm _ t₀
    _ ≤ 4 * M * ρ ^ (-((k - 1 : ℕ) : ℤ)) / (ρ - 1) :=
          Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le hρ g hF_diff hF_ext hF_bound
            (k - 1)

/-- **Multivariate tensor-product Chebyshev interpolation error bound for analytic Gevrey-1
functions**: if $f$ is continuous on an axis-aligned box $B \subset \mathbb{R}^D$ with
$\mathrm{diam}_\infty(B) > 0$, and every coordinate slice of $f$ is $C^\infty$ and satisfies the
Gevrey-1 derivative bounds
$$
  \bigl|\partial_r^v f(x)\bigr|
  \le C_f\,\frac{(v + \sigma - 1)!}{\gamma_f^v\,(\sigma - 1)!},
$$
then for every interpolation order $k \ge 1$ and every $x \in B$,
$$
  \bigl|f(x) - (I_B^{(k)} f)(x)\bigr|
  \le \mathrm{chebyshevAnalyticError}(D, C_f, \gamma_f, \mathrm{diam}_\infty(B), \sigma, k).
$$ -/
theorem abs_sub_tensorChebyshevInterp_le_of_iteratedDeriv {D : ℕ} (B : AxisBox D) (k : ℕ)
    (hk : 1 ≤ k) {C_f γ_f : ℝ} {σ : ℕ} (hCf : 0 ≤ C_f) (hγ : 0 < γ_f) (hσ : 1 ≤ σ)
    (hdiam : 0 < B.diamInf) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_cont : ContinuousOn f B.toSet)
    (hslice_smooth : ∀ (r : Fin D) (x : EuclideanSpace ℝ (Fin D)), x ∈ B.toSet →
      ContDiffOn ℝ ∞ (fun t ↦ f (updateCoord x r t)) (Set.Icc (B.lower r) (B.upper r)))
    (hslice_bound : ∀ (r : Fin D) (x : EuclideanSpace ℝ (Fin D)), x ∈ B.toSet →
      ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc (B.lower r) (B.upper r) →
        |iteratedDerivWithin v (fun s ↦ f (updateCoord x r s))
            (Set.Icc (B.lower r) (B.upper r)) t| ≤
          C_f * ((v + σ - 1).factorial : ℝ) / (γ_f ^ v * ((σ - 1).factorial : ℝ)))
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ B.toSet) :
    |f x - tensorChebyshevInterp B k hk f x| ≤
      chebyshevAnalyticError D C_f γ_f B.diamInf σ k hk := by
  have hD_pos : 0 < D := by obtain ⟨r, _⟩ := B.diamInf_pos_iff.mp hdiam; exact Fin.pos r
  set s : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  set r₀ : ℝ := 2 * γ_f / B.diamInf
  set ρ : ℝ := bernsteinGrowth (s * r₀)
  set ρ₀ : ℝ := bernsteinGrowth r₀
  set M : ℝ := C_f * ((k : ℝ) + 1) ^ σ
  set Λ : ℝ := chebyshevZeroLebesgueConst k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hs_pos : 0 < s := by positivity
  have hs_le1 : s ≤ 1 := by
    change (k : ℝ) / ((k : ℝ) + 1) ≤ 1; rw [div_le_one (by positivity)]; linarith
  have hr₀_pos : 0 < r₀ := by positivity
  have hρ : 1 < ρ := one_lt_bernsteinGrowth (mul_pos hs_pos hr₀_pos)
  have hρ₀ : 1 < ρ₀ := one_lt_bernsteinGrowth hr₀_pos
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans hρ₀
  have hΛ_ge1 : 1 ≤ Λ := one_le_chebyshevZeroLebesgueConst k hk
  have hρ1_pos : 0 < ρ - 1 := sub_pos.mpr hρ
  have hE_nn : 0 ≤ 4 * M * ρ ^ (-((k - 1 : ℕ) : ℤ)) / (ρ - 1) := by positivity
  have htele :
      f x - tensorChebyshevInterp B k hk f x =
        ∑ r : Fin D,
          (partialTensorInterp' B k hk r.val f x - partialTensorInterp' B k hk (r.val +
              1) f x) := by
    rw [← partialTensorInterp'_D_eq B k hk f x,
      Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
        partialTensorInterp' B k hk m f x - partialTensorInterp' B k hk (m + 1) f x),
      Finset.sum_range_sub' (fun m : ℕ ↦ partialTensorInterp' B k hk m f x) D,
      partialTensorInterp'_zero]
  have hstep1 :
      |f x - tensorChebyshevInterp B k hk f x| ≤
        (∑ r : Fin D, Λ ^ (r : ℕ)) * (4 * M * ρ ^ (-((k - 1 : ℕ) : ℤ)) / (ρ - 1)) := by
    rw [htele]
    calc |∑ r : Fin D, (partialTensorInterp' B k hk r.val f x -
            partialTensorInterp' B k hk (r.val + 1) f x)|
        ≤ ∑ r : Fin D, |partialTensorInterp' B k hk r.val f x -
            partialTensorInterp' B k hk (r.val + 1) f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin D, Λ ^ (r : ℕ) * (4 * M * ρ ^ (-((k - 1 : ℕ) : ℤ)) / (ρ - 1)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [partialTensorInterp'_comm_step B k hk f r.isLt x,
              ← partialTensorInterp'_sub B k hk r.val (Nat.le_of_lt r.isLt)]
            refine abs_partialTensorInterp'_le B k hk hE_nn (fun z hz ↦ ?_) r.val
              (Nat.le_of_lt r.isLt) hx
            obtain ⟨-, F, hFd, hFe, hFb⟩ :=
              exists_holomorphic_bernsteinEllipse_of_iteratedDerivWithin (B.lower_le r) hdiam
                (B.upper_sub_lower_le_diamInf r) hCf hγ hσ hk (hslice_smooth r z hz)
                (hslice_bound r z hz)
            exact abs_sub_coordInterpOp'_le B k hk hρ hf_cont r hz hFd hFe hFb
      _ = (∑ r : Fin D, Λ ^ (r : ℕ)) * (4 * M * ρ ^ (-((k - 1 : ℕ) : ℤ)) / (ρ - 1)) :=
            (Finset.sum_mul _ _ _).symm
  have hsum_le : ∑ r : Fin D, Λ ^ (r : ℕ) ≤ (D : ℝ) * (Λ + 1) ^ (D - 1) := by
    calc ∑ r : Fin D, Λ ^ (r : ℕ) ≤ ∑ _r : Fin D, (Λ + 1) ^ (D - 1) :=
            Finset.sum_le_sum fun r _ ↦
              (pow_le_pow_left₀ (by linarith) (by linarith) (r : ℕ)).trans
                (pow_le_pow_right₀ (by linarith) (Nat.le_sub_one_of_lt r.isLt))
      _ = (D : ℝ) * (Λ + 1) ^ (D - 1) := by simp
  have hpow_shift : ρ ^ (-((k - 1 : ℕ) : ℤ)) = ρ * ρ ^ (-(k : ℤ)) := by
    rw [show (-((k - 1 : ℕ) : ℤ)) = 1 + (-(k : ℤ)) by omega, zpow_add₀ hρ_pos.ne', zpow_one]
  have hratio_le : ρ / (ρ - 1) ≤ 1 + B.diamInf / γ_f := by
    have hs_ge_half : (1 : ℝ) / 2 ≤ s := by
      change (1 : ℝ) / 2 ≤ (k : ℝ) / ((k : ℝ) + 1)
      rw [div_le_div_iff₀ two_pos (by positivity)]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hsr₀ : γ_f / B.diamInf ≤ s * r₀ := by
      calc γ_f / B.diamInf = (1 / 2) * (2 * γ_f / B.diamInf) := by ring
        _ ≤ s * r₀ := mul_le_mul_of_nonneg_right hs_ge_half hr₀_pos.le
    have hρ_sub1 : γ_f / B.diamInf ≤ ρ - 1 := by
      have hsq : (1 : ℝ) ≤ Real.sqrt (1 + (s * r₀) ^ 2) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
      have hρ_eq : ρ = s * r₀ + Real.sqrt (1 + (s * r₀) ^ 2) := bernsteinGrowth_def _
      linarith
    rw [show ρ / (ρ - 1) = 1 + (ρ - 1)⁻¹ by field_simp [hρ1_pos.ne']; ring]
    have hinv_le : (ρ - 1)⁻¹ ≤ (γ_f / B.diamInf)⁻¹ := inv_anti₀ (div_pos hγ hdiam) hρ_sub1
    rw [inv_div] at hinv_le; linarith
  have hρ_zpow : ρ ^ (-(k : ℤ)) ≤ Real.exp 1 * ρ₀ ^ (-(k : ℤ)) := by
    have hmul : s * ρ₀ ≤ ρ := mul_bernsteinGrowth_le hs_pos.le hs_le1
    have h1 : ρ ^ (-(k : ℤ)) ≤ (s * ρ₀) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos (mul_pos hs_pos hρ₀_pos) k)
        (pow_le_pow_left₀ (mul_pos hs_pos hρ₀_pos).le hmul k)
    have h2 : (s * ρ₀) ^ (-(k : ℤ)) = s⁻¹ ^ k * ρ₀ ^ (-(k : ℤ)) := by
      rw [mul_zpow, zpow_neg, zpow_natCast, inv_pow]
    have h3 : s⁻¹ ^ k ≤ Real.exp 1 := by
      rw [show s⁻¹ = 1 + 1 / (k : ℝ) by simp only [s]; field_simp [hk_pos.ne']]
      have hexp : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) hexp k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_natCast_mul k _).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
    calc ρ ^ (-(k : ℤ)) ≤ s⁻¹ ^ k * ρ₀ ^ (-(k : ℤ)) := h2 ▸ h1
      _ ≤ Real.exp 1 * ρ₀ ^ (-(k : ℤ)) := by gcongr
  have h4_le : (4 : ℝ) ≤ 2 * (Λ + 1) := by linarith
  have hpowD : (Λ + 1) ^ (D - 1) * (Λ + 1) = (Λ + 1) ^ D := by
    rw [← pow_succ, Nat.sub_add_cancel hD_pos]
  have hfac_le :
      4 * M * (ρ / (ρ - 1)) * ρ ^ (-(k : ℤ)) ≤
        (2 * (Λ + 1)) * M * (1 + B.diamInf / γ_f) * (Real.exp 1 * ρ₀ ^ (-(k : ℤ))) := by
    have h1 : 4 * M * (ρ / (ρ - 1)) ≤ (2 * (Λ + 1)) * M * (1 + B.diamInf / γ_f) := by gcongr
    exact mul_le_mul h1 hρ_zpow (by positivity) (by positivity)
  calc |f x - tensorChebyshevInterp B k hk f x|
      ≤ (∑ r : Fin D, Λ ^ (r : ℕ)) * (4 * M * (ρ / (ρ - 1)) * ρ ^ (-(k : ℤ))) := by
          refine hstep1.trans_eq ?_; rw [hpow_shift]; ring
    _ ≤ ((D : ℝ) * (Λ + 1) ^ (D - 1)) *
          ((2 * (Λ + 1)) * M * (1 + B.diamInf / γ_f) * (Real.exp 1 * ρ₀ ^ (-(k : ℤ)))) :=
          mul_le_mul hsum_le hfac_le (by positivity) (by positivity)
    _ = chebyshevAnalyticError D C_f γ_f B.diamInf σ k hk := by
          rw [chebyshevAnalyticError_def]
          have hEq : (D : ℝ) * (Λ + 1) ^ (D - 1) *
              (2 * (Λ + 1) * M * (1 + B.diamInf / γ_f) * (Real.exp 1 * ρ₀ ^ (-(k : ℤ)))) =
              2 * Real.exp 1 * (D : ℝ) * C_f * ((Λ + 1) ^ (D - 1) * (Λ + 1)) *
                ((k : ℝ) + 1) ^ σ * (1 + B.diamInf / γ_f) * ρ₀ ^ (-(k : ℤ)) := by
            simp only [M]; ring
          rw [hEq, hpowD]

/-- Convenience corollary of `abs_sub_tensorChebyshevInterp_le_of_iteratedDeriv` assuming
joint smoothness `ContDiffOn ℝ ∞ f B.toSet` directly. -/
theorem abs_sub_tensorChebyshevInterp_le_of_contDiffOn {D : ℕ} (B : AxisBox D) (k : ℕ)
    (hk : 1 ≤ k) {C_f γ_f : ℝ} {σ : ℕ} (hCf : 0 ≤ C_f) (hγ : 0 < γ_f) (hσ : 1 ≤ σ)
    (hdiam : 0 < B.diamInf) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiffOn ℝ ∞ f B.toSet)
    (hslice_bound : ∀ (r : Fin D) (x : EuclideanSpace ℝ (Fin D)), x ∈ B.toSet →
      ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc (B.lower r) (B.upper r) →
        |iteratedDerivWithin v (fun s ↦ f (updateCoord x r s))
            (Set.Icc (B.lower r) (B.upper r)) t| ≤
          C_f * ((v + σ - 1).factorial : ℝ) / (γ_f ^ v * ((σ - 1).factorial : ℝ)))
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ B.toSet) :
    |f x - tensorChebyshevInterp B k hk f x| ≤
      chebyshevAnalyticError D C_f γ_f B.diamInf σ k hk := by
  refine abs_sub_tensorChebyshevInterp_le_of_iteratedDeriv B k hk hCf hγ hσ hdiam
    hf.continuousOn (fun r y hy ↦ ?_) hslice_bound hx
  have hupd : ContDiffOn ℝ ∞ (fun t ↦ updateCoord y r t) (Set.Icc (B.lower r) (B.upper r)) := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ Function.update y.ofLp r t) := by
      refine contDiff_pi.mpr fun s ↦ ?_
      by_cases hsr : s = r
      · subst hsr; simp only [Function.update_self]; exact contDiff_id
      · simp only [Function.update_of_ne hsr]; exact contDiff_const
    exact ((EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      h1).contDiffOn
  exact hf.comp hupd fun t ht ↦ updateCoord_mem_toSet hy r ht

/-! ### 5. Concrete non-vacuity witness -/

private lemma iteratedDerivWithin_exp_Icc {a b : ℝ} (hab : a < b) :
    ∀ (v : ℕ) (t : ℝ), t ∈ Set.Icc a b →
      iteratedDerivWithin v Real.exp (Set.Icc a b) t = Real.exp t := by
  intro v; induction v with
  | zero => intro t _; simp [iteratedDerivWithin_zero]
  | succ v ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun u hu ↦ ih u hu) (ih t ht)]
    exact (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- **Concrete non-vacuity witness**: on the unit square $B = [0, 1]^2$, the smooth function
$f(x) = \exp(x_0)$ satisfies all hypotheses of
`abs_sub_tensorChebyshevInterp_le_of_contDiffOn` with $C_f = e$, $\gamma_f = 1$, $\sigma = 1$, and
$\mathrm{diam}_\infty(B) = 1$, yielding the explicit exponential Chebyshev error bound for every
$k \ge 1$. -/
theorem abs_exp_sub_tensorChebyshevInterp_unitSquare_le (k : ℕ) (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (AxisBox.mk (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)).toSet) :
    |Real.exp (x 0) -
        tensorChebyshevInterp
          (AxisBox.mk (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one))
          k hk (fun y ↦ Real.exp (y 0)) x| ≤
      chebyshevAnalyticError 2 (Real.exp 1) 1 1 1 k hk := by
  let B : AxisBox 2 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
  have hdiam_eq : B.diamInf = 1 := by
    rw [AxisBox.diamInf_def]
    split_ifs with h
    · refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp [B]) ?_
      exact le_trans (by simp [B])
        (Finset.le_sup' (fun r : Fin 2 ↦ B.upper r - B.lower r) (Finset.mem_univ 0))
    · omega
  have hmain := abs_sub_tensorChebyshevInterp_le_of_contDiffOn B k hk (Real.exp_pos 1).le
    zero_lt_one le_rfl (by rw [hdiam_eq]; exact zero_lt_one) (f := fun y ↦ Real.exp (y 0)) ?_ ?_ hx
  · rwa [hdiam_eq] at hmain
  · exact (Real.contDiff_exp.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).contDiffOn
  · intro r y hy v t ht
    have hfac : (1 : ℝ) ≤ (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
    have hrhs : Real.exp 1 * ((v + 1 - 1).factorial : ℝ) /
        ((1 : ℝ) ^ v * ((1 - 1).factorial : ℝ)) = Real.exp 1 * (v.factorial : ℝ) := by simp
    rw [hrhs]
    fin_cases r
    · have hfun : (fun s : ℝ ↦ Real.exp (updateCoord y 0 s 0)) = Real.exp :=
        funext fun s ↦ by simp
      change |iteratedDerivWithin v (fun s ↦ Real.exp (updateCoord y 0 s 0)) (Set.Icc 0 1) t| ≤ _
      rw [hfun, iteratedDerivWithin_exp_Icc zero_lt_one v t ht, abs_of_pos (Real.exp_pos t)]
      exact (Real.exp_le_exp.mpr ht.2).trans (le_mul_of_one_le_right (Real.exp_pos 1).le hfac)
    · have hfun : (fun s : ℝ ↦ Real.exp (updateCoord y 1 s 0)) = fun _ ↦ Real.exp (y 0) :=
        funext fun s ↦ by simp
      change |iteratedDerivWithin v (fun s ↦ Real.exp (updateCoord y 1 s 0)) (Set.Icc 0 1) t| ≤ _
      rw [hfun, iteratedDerivWithin_const]
      split_ifs
      · rw [abs_of_pos (Real.exp_pos (y 0))]
        exact (Real.exp_le_exp.mpr (hy 0).2).trans
          (le_mul_of_one_le_right (Real.exp_pos 1).le hfac)
      · rw [abs_zero]; positivity

end NumericalAnalysis

end
