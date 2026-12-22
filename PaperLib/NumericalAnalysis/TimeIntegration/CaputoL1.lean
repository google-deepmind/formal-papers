module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Uniform-Grid Caputo L1 Quadrature and Truncation Error Analysis

1. **Quadrature weights and discrete operator**: `MeasureTheory.caputoL1Weight`, `caputoL1DiffSum`,
   `caputoL1Seq`, and `caputoL1` for uniform grids $t_n = a + n\,\Delta\eta$ ($\Delta\eta > 0$,
   $\alpha < 1$): weights and positivity, summation-by-parts history rearrangement, cell-kernel
   integrals and affine exactness, Lin–Xu $\mathcal{O}(\Delta\eta^{2 - \alpha})$ error bounds, and
   the quadratic witness $t^2$.

## Main declarations

- `MeasureTheory.caputoL1Weight`, `MeasureTheory.caputoL1Weight_def`,
  `MeasureTheory.caputoL1DiffSum`, `MeasureTheory.caputoL1DiffSum_def`,
  `MeasureTheory.caputoL1DiffSum_zero`, `MeasureTheory.caputoL1DiffSum_const`,
  `MeasureTheory.caputoL1DiffSum_zero_fun`, `MeasureTheory.caputoL1DiffSum_add`,
  `MeasureTheory.caputoL1DiffSum_neg`, `MeasureTheory.caputoL1DiffSum_sub`,
  `MeasureTheory.caputoL1DiffSum_smul`, `MeasureTheory.caputoL1DiffSum_congr`,
  `MeasureTheory.caputoL1Seq`, `MeasureTheory.caputoL1Seq_def`, `MeasureTheory.caputoL1`,
  `MeasureTheory.caputoL1_def`, `MeasureTheory.caputoL1Seq_const`, `MeasureTheory.caputoL1_const`,
  `MeasureTheory.caputoL1_zero`, `MeasureTheory.caputoL1Seq_add`, `MeasureTheory.caputoL1Seq_neg`,
  `MeasureTheory.caputoL1Seq_sub`, `MeasureTheory.caputoL1Seq_smul`, `MeasureTheory.caputoL1_add`,
  `MeasureTheory.caputoL1_neg`, `MeasureTheory.caputoL1_sub`, `MeasureTheory.caputoL1_smul`.
- `MeasureTheory.caputoL1Weight_zero`, `MeasureTheory.caputoL1Weight_pos`,
  `MeasureTheory.sum_caputoL1Weight_range`, `MeasureTheory.caputoL1Weight_succ_lt`,
  `MeasureTheory.caputoL1Weight_sub_one_gt`, `MeasureTheory.strictAnti_caputoL1Weight`,
  `MeasureTheory.caputoL1Weight_lt_one_of_pos`, `MeasureTheory.caputoL1Weight_ne_one_of_pos`,
  `MeasureTheory.tendsto_caputoL1Weight_atTop`, `MeasureTheory.caputoL1DiffSum_eq_sub_history`,
  `MeasureTheory.caputoL1Weight_sub_succ_pos`, `MeasureTheory.sum_caputoL1_history_weights`.
- `MeasureTheory.integral_Ioo_rpow_eq_caputoL1Weight`,
  `MeasureTheory.caputoDeriv_sub_caputoL1_eq_sum`,
  `MeasureTheory.caputoL1_affine_eq_caputoDeriv`.
- `MeasureTheory.abs_caputoDeriv_sub_caputoL1_le`,
  `MeasureTheory.abs_caputoDeriv_sub_caputoL1_le_of_contDiff`,
  `MeasureTheory.abs_caputoDeriv_sub_caputoL1_le_sharp`,
  `MeasureTheory.abs_caputoDeriv_sub_caputoL1_le_linXu`.
- `MeasureTheory.caputoDeriv_sq_zero`, `MeasureTheory.caputoL1_sq_zero`,
  `MeasureTheory.caputoDeriv_sub_caputoL1_sq_zero`,
  `MeasureTheory.caputoDeriv_sub_caputoL1_sq_zero_pos`.

## References

* Nizamudheen V, Riyasudheen TK, Noufal Asharaf, Shefeeq T, *Modified Cubic B-spline Based
  Differential Quadrature Methods for Time-fractional Black-Scholes Equation*, arXiv:2508.06780
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Interval Topology

namespace MeasureTheory

/-! ### 1. L1 Quadrature Weights and Discrete Caputo Operator -/

/-- The uniform-grid Caputo $L1$ quadrature weight
$\delta_p(\alpha) = (p + 1)^{1 - \alpha} - p^{1 - \alpha}$. -/
noncomputable def caputoL1Weight (α : ℝ) (p : ℕ) : ℝ :=
  ((p : ℝ) + 1) ^ (1 - α) - (p : ℝ) ^ (1 - α)

/-- Definitional unfolding of `MeasureTheory.caputoL1Weight`. -/
lemma caputoL1Weight_def (α : ℝ) (p : ℕ) :
    caputoL1Weight α p = ((p : ℝ) + 1) ^ (1 - α) - (p : ℝ) ^ (1 - α) := rfl

section ModuleOps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The unnormalized discrete $L1$ difference sum
$\sum_{p = 0}^k \delta_p(\alpha)\,(u_{k + 1 - p} - u_{k - p})$. -/
noncomputable def caputoL1DiffSum (α : ℝ) (u : ℕ → E) (k : ℕ) : E :=
  ∑ p ∈ Finset.range (k + 1), caputoL1Weight α p • (u (k + 1 - p) - u (k - p))

/-- Definitional unfolding of `MeasureTheory.caputoL1DiffSum`. -/
lemma caputoL1DiffSum_def (α : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1DiffSum α u k =
      ∑ p ∈ Finset.range (k + 1), caputoL1Weight α p • (u (k + 1 - p) - u (k - p)) := rfl

/-- For $\alpha < 1$, the initial weight is $\delta_0(\alpha) = 1$. -/
@[simp, grind =] theorem caputoL1Weight_zero {α : ℝ} (hα : α < 1) : caputoL1Weight α 0 = 1 := by
  rw [caputoL1Weight_def, Nat.cast_zero, zero_add, Real.one_rpow,
    Real.zero_rpow (sub_ne_zero.mpr hα.ne'), sub_zero]

/-- For $\alpha < 1$, the $k = 0$ difference sum equals `u 1 - u 0`. -/
@[simp, grind =] theorem caputoL1DiffSum_zero {α : ℝ} (hα : α < 1) (u : ℕ → E) :
    caputoL1DiffSum α u 0 = u 1 - u 0 := by
  simp [caputoL1DiffSum_def, caputoL1Weight_zero hα]

/-- The $L1$ difference sum vanishes identically on every constant sequence. -/
@[simp] theorem caputoL1DiffSum_const (α : ℝ) (c : E) (k : ℕ) :
    caputoL1DiffSum α (fun _ ↦ c) k = 0 := by
  simp [caputoL1DiffSum_def]

/-- The $L1$ difference sum vanishes on the zero sequence. -/
@[simp] theorem caputoL1DiffSum_zero_fun (α : ℝ) (k : ℕ) :
    caputoL1DiffSum α (0 : ℕ → E) k = 0 := by
  simp [caputoL1DiffSum_def]

/-- Additivity of `MeasureTheory.caputoL1DiffSum` in the nodal sequence. -/
theorem caputoL1DiffSum_add (α : ℝ) (u v : ℕ → E) (k : ℕ) :
    caputoL1DiffSum α (u + v) k = caputoL1DiffSum α u k + caputoL1DiffSum α v k := by
  simp only [caputoL1DiffSum_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [add_sub_add_comm, smul_add]

/-- Negation commutes with `MeasureTheory.caputoL1DiffSum`. -/
@[simp] theorem caputoL1DiffSum_neg (α : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1DiffSum α (-u) k = -caputoL1DiffSum α u k := by
  simp only [caputoL1DiffSum_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← smul_neg, neg_sub_neg, neg_sub]

/-- Subtractivity of `MeasureTheory.caputoL1DiffSum` in the nodal sequence. -/
theorem caputoL1DiffSum_sub (α : ℝ) (u v : ℕ → E) (k : ℕ) :
    caputoL1DiffSum α (u - v) k = caputoL1DiffSum α u k - caputoL1DiffSum α v k := by
  simp only [caputoL1DiffSum_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sub_sub_sub_comm, smul_sub]

/-- Real scalar homogeneity of `MeasureTheory.caputoL1DiffSum`. -/
theorem caputoL1DiffSum_smul (α c : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1DiffSum α (c • u) k = c • caputoL1DiffSum α u k := by
  simp only [caputoL1DiffSum_def, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← smul_sub, smul_comm]

/-- Prefix congruence for `MeasureTheory.caputoL1DiffSum`. -/
theorem caputoL1DiffSum_congr {α : ℝ} {u v : ℕ → E} {k : ℕ}
    (h : ∀ n ≤ k + 1, u n = v n) :
    caputoL1DiffSum α u k = caputoL1DiffSum α v k := by
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [h (k + 1 - p) (Nat.sub_le (k + 1) p), h (k - p) ((Nat.sub_le k p).trans (Nat.le_succ k))]

end ModuleOps

section NormedOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The uniform-grid discrete Caputo $L1$ operator applied to a sequence `u : ℕ → E`,
approximating $({}^C D_{a^+}^\alpha f)(t_{k + 1})$ at step `k + 1`:
$(\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} u)_{k + 1} =
\frac{\Delta\eta^{-\alpha}}{\Gamma(2 - \alpha)} \sum_{p=0}^k \delta_p(\alpha)(u_{k+1-p} - u_{k-p})$.
-/
noncomputable def caputoL1Seq (α dt : ℝ) (u : ℕ → E) (k : ℕ) : E :=
  (dt ^ (-α) / Real.Gamma (2 - α)) • caputoL1DiffSum α u k

/-- Definitional unfolding of `MeasureTheory.caputoL1Seq`. -/
lemma caputoL1Seq_def (α dt : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1Seq α dt u k =
      (dt ^ (-α) / Real.Gamma (2 - α)) • caputoL1DiffSum α u k := rfl

/-- The discrete Caputo $L1$ approximation of a function `f : ℝ → E` at
$t_{k+1} = a + (k+1)\Delta\eta$. -/
noncomputable def caputoL1 (α a dt : ℝ) (f : ℝ → E) (k : ℕ) : E :=
  caputoL1Seq α dt (fun n ↦ f (a + (n : ℝ) * dt)) k

/-- Definitional unfolding of `MeasureTheory.caputoL1`. -/
lemma caputoL1_def (α a dt : ℝ) (f : ℝ → E) (k : ℕ) :
    caputoL1 α a dt f k = caputoL1Seq α dt (fun n ↦ f (a + (n : ℝ) * dt)) k := rfl

/-- `MeasureTheory.caputoL1Seq` vanishes on every constant sequence. -/
@[simp] theorem caputoL1Seq_const (α dt : ℝ) (c : E) (k : ℕ) :
    caputoL1Seq α dt (fun _ ↦ c) k = 0 := by simp [caputoL1Seq_def]

/-- `MeasureTheory.caputoL1` vanishes on every constant function. -/
@[simp] theorem caputoL1_const (α a dt : ℝ) (c : E) (k : ℕ) :
    caputoL1 α a dt (fun _ ↦ c) k = 0 := by simp [caputoL1_def]

/-- `MeasureTheory.caputoL1` vanishes on the zero function. -/
@[simp] theorem caputoL1_zero (α a dt : ℝ) (k : ℕ) :
    caputoL1 α a dt (0 : ℝ → E) k = 0 := by simp [caputoL1_def, caputoL1Seq_def]

/-- Additivity of `MeasureTheory.caputoL1Seq` in the nodal sequence. -/
theorem caputoL1Seq_add (α dt : ℝ) (u v : ℕ → E) (k : ℕ) :
    caputoL1Seq α dt (u + v) k = caputoL1Seq α dt u k + caputoL1Seq α dt v k := by
  simp [caputoL1Seq_def, caputoL1DiffSum_add, smul_add]

/-- Negation commutes with `MeasureTheory.caputoL1Seq`. -/
@[simp] theorem caputoL1Seq_neg (α dt : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1Seq α dt (-u) k = -caputoL1Seq α dt u k := by simp [caputoL1Seq_def, smul_neg]

/-- Subtractivity of `MeasureTheory.caputoL1Seq` in the nodal sequence. -/
theorem caputoL1Seq_sub (α dt : ℝ) (u v : ℕ → E) (k : ℕ) :
    caputoL1Seq α dt (u - v) k = caputoL1Seq α dt u k - caputoL1Seq α dt v k := by
  simp [caputoL1Seq_def, caputoL1DiffSum_sub, smul_sub]

/-- Scalar homogeneity of `MeasureTheory.caputoL1Seq` in the nodal sequence. -/
theorem caputoL1Seq_smul (α dt c : ℝ) (u : ℕ → E) (k : ℕ) :
    caputoL1Seq α dt (c • u) k = c • caputoL1Seq α dt u k := by
  rw [caputoL1Seq_def, caputoL1Seq_def, caputoL1DiffSum_smul, smul_comm]

/-- Additivity of `MeasureTheory.caputoL1` in the sampled function. -/
theorem caputoL1_add (α a dt : ℝ) (f g : ℝ → E) (k : ℕ) :
    caputoL1 α a dt (f + g) k = caputoL1 α a dt f k + caputoL1 α a dt g k :=
  caputoL1Seq_add α dt (fun n ↦ f (a + (n : ℝ) * dt)) (fun n ↦ g (a + (n : ℝ) * dt)) k

/-- Negation commutes with `MeasureTheory.caputoL1`. -/
@[simp] theorem caputoL1_neg (α a dt : ℝ) (f : ℝ → E) (k : ℕ) :
    caputoL1 α a dt (-f) k = -caputoL1 α a dt f k := by
  simp only [caputoL1Seq_def, caputoL1DiffSum_def, caputoL1_def, Pi.neg_apply]
  rw [← smul_neg]; congr 1; simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [← smul_neg, neg_sub_neg, neg_sub]

/-- Subtractivity of `MeasureTheory.caputoL1` in the sampled function. -/
theorem caputoL1_sub (α a dt : ℝ) (f g : ℝ → E) (k : ℕ) :
    caputoL1 α a dt (f - g) k = caputoL1 α a dt f k - caputoL1 α a dt g k :=
  caputoL1Seq_sub α dt (fun n ↦ f (a + (n : ℝ) * dt)) (fun n ↦ g (a + (n : ℝ) * dt)) k

/-- Real scalar homogeneity of `MeasureTheory.caputoL1`. -/
theorem caputoL1_smul (α a dt c : ℝ) (f : ℝ → E) (k : ℕ) :
    caputoL1 α a dt (c • f) k = c • caputoL1 α a dt f k :=
  caputoL1Seq_smul α dt c (fun n ↦ f (a + (n : ℝ) * dt)) k

end NormedOps

/-! ### 2. Algebraic, Monotonicity, and Summation-by-Parts Weight Properties -/

/-- For $\alpha < 1$, every $L1$ quadrature weight is strictly positive: $\delta_p(\alpha) > 0$. -/
theorem caputoL1Weight_pos {α : ℝ} (hα1 : α < 1) (p : ℕ) :
    0 < caputoL1Weight α p := by
  rw [caputoL1Weight_def, sub_pos]
  exact Real.rpow_lt_rpow (Nat.cast_nonneg p) (by linarith) (sub_pos.mpr hα1)

/-- Telescoping identity for the $L1$ quadrature weights: for $\alpha < 1$,
$\sum_{p = 0}^k \delta_p(\alpha) = (k + 1)^{1 - \alpha}$. -/
theorem sum_caputoL1Weight_range {α : ℝ} (hα1 : α < 1) (k : ℕ) :
    ∑ p ∈ Finset.range (k + 1), caputoL1Weight α p = ((k : ℝ) + 1) ^ (1 - α) := by
  have hsum : ∑ p ∈ Finset.range (k + 1), caputoL1Weight α p =
      ∑ p ∈ Finset.range (k + 1), (((p + 1 : ℕ) : ℝ) ^ (1 - α) - (p : ℝ) ^ (1 - α)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [caputoL1Weight_def]; push_cast; rfl
  rw [hsum, Finset.sum_range_sub (fun p : ℕ ↦ (p : ℝ) ^ (1 - α)) (k + 1),
    Nat.cast_zero, Real.zero_rpow (sub_ne_zero.mpr hα1.ne'), sub_zero]
  push_cast; rfl

/-- Strict decay of consecutive $L1$ quadrature weights: for $0 < \alpha < 1$,
$\delta_{p + 1}(\alpha) < \delta_p(\alpha)$. -/
theorem caputoL1Weight_succ_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p : ℕ) :
    caputoL1Weight α (p + 1) < caputoL1Weight α p := by
  let φ : ℝ → ℝ := fun x ↦ (x + 1) ^ (1 - α) - x ^ (1 - α)
  have hφ_cont : ContinuousOn φ (Icc (p : ℝ) ((p : ℝ) + 1)) := by
    refine ContinuousOn.sub ?_ ?_
    · refine (continuousOn_id.add continuousOn_const).rpow_const fun x hx ↦ Or.inl ?_
      dsimp at hx ⊢
      linarith [hx.1, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    · exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hα1).le
  have hφ_deriv : ∀ x ∈ Ioo (p : ℝ) ((p : ℝ) + 1),
      HasDerivAt φ ((1 - α) * ((x + 1) ^ (-α) - x ^ (-α))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg p) hx.1
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (1 - α))
        (1 * (1 - α) * (x + 1) ^ ((1 - α) - 1)) x :=
      ((hasDerivAt_id' x).add_const 1).rpow_const (Or.inl (by linarith))
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - α))
        (1 * (1 - α) * x ^ ((1 - α) - 1)) x :=
      (hasDerivAt_id' x).rpow_const (Or.inl hx_pos.ne')
    refine (h1.sub h2).congr_deriv ?_
    rw [show (1 - α) - 1 = -α by ring]
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun x ↦ (1 - α) * ((x + 1) ^ (-α) - x ^ (-α))) (by linarith : (p : ℝ) < (p : ℝ) + 1)
    hφ_cont hφ_deriv
  have hξ_pos : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg p) hξ.1
  have hpow_lt : (ξ + 1) ^ (-α) < ξ ^ (-α) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hξ_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hξ_pos α)
      (Real.rpow_lt_rpow hξ_pos.le (by linarith) hα0)
  have hderiv_neg : (1 - α) * ((ξ + 1) ^ (-α) - ξ ^ (-α)) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hα1) (sub_neg.mpr hpow_lt)
  have hden : ((p : ℝ) + 1) - (p : ℝ) = 1 := by ring
  have hsub_neg : φ ((p : ℝ) + 1) - φ (p : ℝ) < 0 := by
    have heq : φ ((p : ℝ) + 1) - φ (p : ℝ) = (1 - α) * ((ξ + 1) ^ (-α) - ξ ^ (-α)) := by
      have h1 := hslope
      rw [hden, div_one] at h1
      exact h1.symm
    linarith
  have hp1 : φ ((p : ℝ) + 1) = caputoL1Weight α (p + 1) := by
    simp [φ, caputoL1Weight_def, Nat.cast_add, Nat.cast_one]
  have hp0 : φ (p : ℝ) = caputoL1Weight α p := rfl
  linarith

/-- For $0 < \alpha < 1$ and $p \ge 1$, $\delta_p(\alpha) < \delta_{p - 1}(\alpha)$. -/
theorem caputoL1Weight_sub_one_gt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : ℕ} (hp : 1 ≤ p) :
    caputoL1Weight α p < caputoL1Weight α (p - 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
  simpa using caputoL1Weight_succ_lt hα0 hα1 q

/-- For $0 < \alpha < 1$, `caputoL1Weight α` is strictly decreasing on $\mathbb{N}$. -/
theorem strictAnti_caputoL1Weight {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAnti (caputoL1Weight α) :=
  strictAnti_nat_of_succ_lt fun p ↦ caputoL1Weight_succ_lt hα0 hα1 p

/-- For $0 < \alpha < 1$ and $p \ge 1$, $\delta_p(\alpha) < 1$. -/
theorem caputoL1Weight_lt_one_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : ℕ} (hp : 1 ≤ p) :
    caputoL1Weight α p < 1 := by
  calc caputoL1Weight α p < caputoL1Weight α 0 := strictAnti_caputoL1Weight hα0 hα1 hp
    _ = 1 := caputoL1Weight_zero hα1

/-- For $0 < \alpha < 1$ and $p \ge 1$, $\delta_p(\alpha) \neq 1$. -/
theorem caputoL1Weight_ne_one_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : ℕ} (hp : 1 ≤ p) :
    caputoL1Weight α p ≠ 1 :=
  (caputoL1Weight_lt_one_of_pos hα0 hα1 hp).ne

/-- Asymptotic decay of the $L1$ weights: for $0 < \alpha < 1$,
$\lim_{p \to \infty} \delta_p(\alpha) = 0$. -/
theorem tendsto_caputoL1Weight_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (caputoL1Weight α) atTop (nhds 0) := by
  have hbound : ∀ᶠ p : ℕ in atTop,
      caputoL1Weight α p ∈ Icc 0 ((1 - α) * (p : ℝ) ^ (-α)) := by
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    refine ⟨(caputoL1Weight_pos hα1 p).le, ?_⟩
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Icc (p : ℝ) ((p : ℝ) + 1)) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hα1).le
    have hderiv : ∀ x ∈ Ioo (p : ℝ) ((p : ℝ) + 1),
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans hp_pos hx.1
      refine ((hasDerivAt_id' x).rpow_const (Or.inl hx_pos.ne')).congr_deriv ?_
      rw [show (1 - α) - 1 = -α by ring]; ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - α))
      (fun x ↦ (1 - α) * x ^ (-α)) (by linarith : (p : ℝ) < (p : ℝ) + 1) hcont hderiv
    have heq : caputoL1Weight α p = (1 - α) * ξ ^ (-α) := by
      have hden : ((p : ℝ) + 1) - (p : ℝ) = 1 := by ring
      rw [caputoL1Weight_def, ← div_one (((p : ℝ) + 1) ^ (1 - α) - (p : ℝ) ^ (1 - α))]
      simpa [hden] using hslope.symm
    rw [heq]
    have hpow_le : ξ ^ (-α) ≤ (p : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (lt_trans hp_pos hξ.1).le, Real.rpow_neg hp_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos α)
        (Real.rpow_le_rpow hp_pos.le hξ.1.le hα0.le)
    exact mul_le_mul_of_nonneg_left hpow_le (sub_pos.mpr hα1).le
  have hlim : Tendsto (fun p : ℕ ↦ (1 - α) * (p : ℝ) ^ (-α)) atTop (nhds 0) := by
    have h1 : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-α)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Summation-by-parts / positive-coefficient history rearrangement for all `k ∈ ℕ`:
$\sum_{p=0}^k \delta_p (u_{k+1-p} - u_{k-p}) =
u_{k+1} - \sum_{p=0}^{k-1} (\delta_p - \delta_{p+1}) u_{k-p} - \delta_k u_0$. -/
theorem caputoL1DiffSum_eq_sub_history {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : ℝ} {k : ℕ} (hα1 : α < 1) (u : ℕ → E) :
    caputoL1DiffSum α u k =
      u (k + 1) -
        (∑ p ∈ Finset.range k,
          (caputoL1Weight α p - caputoL1Weight α (p + 1)) • u (k - p)) -
        caputoL1Weight α k • u 0 := by
  rw [caputoL1DiffSum_def]
  have hsplit : ∑ p ∈ Finset.range (k + 1),
        caputoL1Weight α p • (u (k + 1 - p) - u (k - p)) =
      (∑ p ∈ Finset.range (k + 1), caputoL1Weight α p • u (k + 1 - p)) -
        ∑ p ∈ Finset.range (k + 1), caputoL1Weight α p • u (k - p) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hfirst : ∑ p ∈ Finset.range (k + 1), caputoL1Weight α p • u (k + 1 - p) =
      u (k + 1) + ∑ p ∈ Finset.range k, caputoL1Weight α (p + 1) • u (k - p) := by
    rw [Finset.sum_range_succ', caputoL1Weight_zero hα1, one_smul, Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show k + 1 - (p + 1) = k - p by omega]
  have hsecond : ∑ p ∈ Finset.range (k + 1), caputoL1Weight α p • u (k - p) =
      (∑ p ∈ Finset.range k, caputoL1Weight α p • u (k - p)) + caputoL1Weight α k • u 0 := by
    rw [Finset.sum_range_succ, Nat.sub_self]
  have hcomb : (∑ p ∈ Finset.range k, caputoL1Weight α (p + 1) • u (k - p)) -
      ∑ p ∈ Finset.range k, caputoL1Weight α p • u (k - p) =
      -∑ p ∈ Finset.range k, (caputoL1Weight α p - caputoL1Weight α (p + 1)) • u (k - p) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [sub_smul, neg_sub]
  rw [hsplit, hfirst, hsecond]
  calc
    u (k + 1) + (∑ p ∈ Finset.range k, caputoL1Weight α (p + 1) • u (k - p)) -
        ((∑ p ∈ Finset.range k, caputoL1Weight α p • u (k - p)) + caputoL1Weight α k • u 0)
        = u (k + 1) +
            ((∑ p ∈ Finset.range k, caputoL1Weight α (p + 1) • u (k - p)) -
              ∑ p ∈ Finset.range k, caputoL1Weight α p • u (k - p)) -
            caputoL1Weight α k • u 0 := by abel
    _ = u (k + 1) -
          (∑ p ∈ Finset.range k,
            (caputoL1Weight α p - caputoL1Weight α (p + 1)) • u (k - p)) -
          caputoL1Weight α k • u 0 := by rw [hcomb, ← sub_eq_add_neg]

/-- Positivity of the history-form difference weights $\delta_p(\alpha) - \delta_{p+1}(\alpha) > 0$
for $0 < \alpha < 1$. -/
theorem caputoL1Weight_sub_succ_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p : ℕ) :
    0 < caputoL1Weight α p - caputoL1Weight α (p + 1) :=
  sub_pos.mpr (caputoL1Weight_succ_lt hα0 hα1 p)

/-- Normalization of the history-form weights: for $k \in \mathbb{N}$ and $\alpha < 1$,
$\sum_{p=0}^{k-1} (\delta_p(\alpha) - \delta_{p+1}(\alpha)) + \delta_k(\alpha) = 1$. -/
theorem sum_caputoL1_history_weights {α : ℝ} (hα1 : α < 1) (k : ℕ) :
    (∑ p ∈ Finset.range k, (caputoL1Weight α p - caputoL1Weight α (p + 1))) +
      caputoL1Weight α k = 1 := by
  rw [Finset.sum_range_sub' (fun p ↦ caputoL1Weight α p) k, caputoL1Weight_zero hα1]
  ring

/-! ### 3. Cell-Kernel Integral and Piecewise-Linear Error Representation -/

/-- Exact evaluation of the singular cell kernel integral: for $\alpha < 1$, $\Delta\eta > 0$,
and $j \le k$,
$\int_{(t_j, t_{j+1})} (t_{k+1} - \zeta)^{-\alpha}\,\mathrm{d}\zeta =
\frac{\Delta\eta^{1-\alpha}}{1-\alpha} \delta_{k-j}(\alpha)$. -/
theorem integral_Ioo_rpow_eq_caputoL1Weight {α a dt : ℝ} {j k : ℕ}
    (hα1 : α < 1) (hdt : 0 < dt) (hjk : j ≤ k) :
    ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
      (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) =
        dt ^ (1 - α) / (1 - α) * caputoL1Weight α (k - j) := by
  set tkp1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * dt
  set tj : ℝ := a + (j : ℝ) * dt
  set tj1 : ℝ := a + ((j + 1 : ℕ) : ℝ) * dt
  have hle : tj ≤ tj1 := by dsimp [tj, tj1]; push_cast; nlinarith
  have hsub1 : tkp1 - tj1 = ((k - j : ℕ) : ℝ) * dt := by
    dsimp [tkp1, tj1]; rw [Nat.cast_sub hjk]; push_cast; ring
  have hsub0 : tkp1 - tj = (((k - j : ℕ) : ℝ) + 1) * dt := by
    dsimp [tkp1, tj]; rw [Nat.cast_sub hjk]; push_cast; ring
  have hint : ∫ u in (tkp1 - tj1)..(tkp1 - tj), u ^ (-α) =
      ((tkp1 - tj) ^ (1 - α) - (tkp1 - tj1) ^ (1 - α)) / (1 - α) := by
    rw [integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α)) tkp1, hint, hsub1, hsub0,
    Real.mul_rpow (by positivity) hdt.le, Real.mul_rpow (Nat.cast_nonneg _) hdt.le,
    caputoL1Weight_def]
  ring

private lemma cell_Icc_subset {a dt : ℝ} {j k : ℕ} (hdt : 0 ≤ dt) (hjk : j ≤ k) :
    Icc (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt) ⊆
      Icc a (a + ((k + 1 : ℕ) : ℝ) * dt) := by
  refine Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hdt)) ?_
  have hle : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hjk
  linarith [mul_le_mul_of_nonneg_right hle hdt]

private lemma integrableOn_cell_kernel_deriv {a dt : ℝ} {α : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 1 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    {j : ℕ} (hjk : j ≤ k) :
    IntegrableOn
      (fun ζ ↦ (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) * deriv f ζ)
      (Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt)) := by
  have hsub_oo : Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt) ⊆
      Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt) := by
    refine Ioo_subset_Ioo (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hdt.le)) ?_
    have hle : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hjk
    linarith [mul_le_mul_of_nonneg_right hle hdt.le]
  have hfull : IntegrableOn
      (fun ζ ↦ (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) * deriv f ζ)
      (Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt)) := by
    have hlt : a < a + ((k + 1 : ℕ) : ℝ) * dt := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      linarith [mul_pos hk1 hdt]
    have hcont : ContinuousOn (derivWithin f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
        (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hrl := ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (by linarith : 0 < 1 - α) hcont
    rw [riemannLiouvilleIntegrable_iff] at hrl
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    refine (hrl.smul (Real.Gamma (1 - α))).congr' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id (s := Ioo a _))
        fun ζ hζ ↦ Or.inl (sub_pos.mpr hζ.2).ne').mul ?_
      exact (hcont.mono Ioo_subset_Icc_self).congr fun ζ hζ ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds hζ.1 hζ.2)).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      have hd : derivWithin f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)) ζ = deriv f ζ :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hζ.1 hζ.2)
      simp only [Pi.smul_apply, smul_eq_mul, show (1 - α) - 1 = -α by ring, hd]
      field_simp [hG.ne']
  exact hfull.mono_set hsub_oo

private lemma integrableOn_cell_kernel_const {a dt : ℝ} {α : ℝ} {k j : ℕ}
    (hα1 : α < 1) (hdt : 0 < dt) (hjk : j ≤ k) (c : ℝ) :
    IntegrableOn
      (fun ζ ↦ (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) * c)
      (Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt)) := by
  have hsub_oo : Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt) ⊆
      Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt) := by
    refine Ioo_subset_Ioo (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hdt.le)) ?_
    have hle : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hjk
    linarith [mul_le_mul_of_nonneg_right hle hdt.le]
  have hrl := ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (by linarith : 0 < 1 - α)
    (continuousOn_const (c := c) (s := Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
  rw [riemannLiouvilleIntegrable_iff] at hrl
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hfull : IntegrableOn
      (fun ζ ↦ (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) * c)
      (Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt)) := by
    refine (hrl.smul (Real.Gamma (1 - α))).congr' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      exact (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id (s := Ioo a _))
        fun ζ hζ ↦ Or.inl (sub_pos.mpr hζ.2).ne').mul continuousOn_const
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ _
      simp only [Pi.smul_apply, smul_eq_mul, show (1 - α) - 1 = -α by ring]
      field_simp [hG.ne']
  exact hfull.mono_set hsub_oo

private lemma setIntegral_Ioo_split_grid {g : ℝ → ℝ} {a dt : ℝ} (hdt : 0 < dt) (k : ℕ)
    (hg : IntegrableOn g (Ioo a (a + (k : ℝ) * dt))) :
    ∫ ζ in Ioo a (a + (k : ℝ) * dt), g ζ =
      ∑ j ∈ Finset.range k,
        ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt), g ζ := by
  let t : ℕ → ℝ := fun n ↦ a + (n : ℝ) * dt
  have hmono : Monotone t := fun m n hmn ↦
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hdt.le) a
  have ht0 : t 0 = a := by simp [t]
  have htk : t k = a + (k : ℝ) * dt := rfl
  have hg_int : IntervalIntegrable g volume (t 0) (t k) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hmono (Nat.zero_le k))).mpr
      (by simpa [ht0, htk] using hg)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := t) (n := k)
    fun j hj ↦ hg_int.mono_set (uIcc_subset_uIcc
      (mem_uIcc_of_le (hmono (Nat.zero_le j)) (hmono hj.le))
      (mem_uIcc_of_le (hmono (Nat.zero_le (j + 1))) (hmono hj)))
  have hint_eq : ∫ x in t 0..t k, g x = ∫ ζ in Ioo a (a + (k : ℝ) * dt), g ζ := by
    rw [ht0, htk, intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity)),
      integral_Ioc_eq_integral_Ioo]
  rw [← hint_eq, ← hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [intervalIntegral.integral_of_le (hmono (Nat.le_succ j)), integral_Ioc_eq_integral_Ioo]

/-- **Piecewise-linear cell error representation**: for $\alpha < 1$, $\Delta\eta > 0$,
and $f : \mathbb{R} \to \mathbb{R}$ continuously differentiable on $[a, t_{k + 1}]$,
$({}^C D_{a^+}^\alpha f)(t_{k + 1}) - (\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} f)_{k + 1} =
\frac{1}{\Gamma(1-\alpha)} \sum_{j=0}^k \int_{(t_j, t_{j+1})} (t_{k+1} - \zeta)^{-\alpha}
\left(f'(\zeta) - \frac{f(t_{j+1}) - f(t_j)}{\Delta\eta}\right) \mathrm{d}\zeta$. -/
theorem caputoDeriv_sub_caputoL1_eq_sum {α a dt : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 1 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt))) :
    caputoDeriv α a f (a + ((k + 1 : ℕ) : ℝ) * dt) - caputoL1 α a dt f k =
      (Real.Gamma (1 - α))⁻¹ * ∑ j ∈ Finset.range (k + 1),
        ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
          (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
            (deriv f ζ - (f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt)) / dt) := by
  set tk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * dt
  have hlt : a < tk1 := by
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    dsimp [tk1]; linarith [mul_pos hk1 hdt]
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne')]
  have hfull_int : IntegrableOn (fun ζ ↦ (tk1 - ζ) ^ (-α) * deriv f ζ) (Ioo a tk1) := by
    have hcont : ContinuousOn (derivWithin f (Icc a tk1)) (Icc a tk1) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hrl := ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (by linarith : 0 < 1 - α) hcont
    rw [riemannLiouvilleIntegrable_iff] at hrl
    refine (hrl.smul (Real.Gamma (1 - α))).congr' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id (s := Ioo a tk1))
        fun ζ hζ ↦ Or.inl (sub_pos.mpr hζ.2).ne').mul ?_
      exact (hcont.mono Ioo_subset_Icc_self).congr fun ζ hζ ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds hζ.1 hζ.2)).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      have hd : derivWithin f (Icc a tk1) ζ = deriv f ζ :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hζ.1 hζ.2)
      simp only [Pi.smul_apply, smul_eq_mul, show (1 - α) - 1 = -α by ring, hd]
      field_simp [hG1.ne']
  have hcap : caputoDeriv α a f tk1 =
      (Real.Gamma (1 - α))⁻¹ * ∑ j ∈ Finset.range (k + 1),
        ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
          (tk1 - ζ) ^ (-α) * deriv f ζ := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def,
      ← setIntegral_Ioo_split_grid hdt (k + 1) hfull_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ ?_
    simp only [smul_eq_mul, show (1 - α) - 1 = -α by ring]; ring
  have hl1 : caputoL1 α a dt f k =
      (Real.Gamma (1 - α))⁻¹ * ∑ j ∈ Finset.range (k + 1),
        ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
          (tk1 - ζ) ^ (-α) *
            ((f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt)) / dt) := by
    rw [caputoL1_def, caputoL1Seq_def, caputoL1DiffSum_def, smul_eq_mul, Finset.mul_sum]
    have hrev :
        ∑ p ∈ Finset.range (k + 1),
          (dt ^ (-α) / Real.Gamma (2 - α)) * (caputoL1Weight α p •
            (f (a + ((k + 1 - p : ℕ) : ℝ) * dt) - f (a + ((k - p : ℕ) : ℝ) * dt))) =
        ∑ j ∈ Finset.range (k + 1),
          (dt ^ (-α) / Real.Gamma (2 - α)) * (caputoL1Weight α (k - j) *
            (f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt))) := by
      rw [← Finset.sum_range_reflect (fun p ↦ (dt ^ (-α) / Real.Gamma (2 - α)) *
        (caputoL1Weight α p •
          (f (a + ((k + 1 - p : ℕ) : ℝ) * dt) - f (a + ((k - p : ℕ) : ℝ) * dt)))) (k + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 1 - 1 - j = k - j by omega, show k + 1 - (k - j) = j + 1 by omega,
        show k - (k - j) = j by omega, smul_eq_mul]
    rw [hrev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [integral_mul_const, integral_Ioo_rpow_eq_caputoL1Weight hα1 hdt hj_le, hG2]
    have hrpow : dt ^ (-α) = dt ^ (1 - α) / dt := by
      rw [show (1 : ℝ) - α = (-α) + 1 by ring, Real.rpow_add hdt, Real.rpow_one]
      field_simp [hdt.ne']
    rw [hrpow]
    have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    field_simp [hdt.ne', h1α, hG1.ne']
  rw [hcap, hl1, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hi1 := integrableOn_cell_kernel_deriv hα1 hdt hf hj_le
  have hi2 := integrableOn_cell_kernel_const (a := a) (dt := dt) (α := α) (k := k)
    hα1 hdt hj_le ((f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt)) / dt)
  rw [← integral_sub hi1 hi2]
  exact setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ by ring

/-- Exactness of the $L1$ scheme on affine functions: for $\alpha < 1$, $\Delta\eta > 0$,
and $f(x) = m x + b$, `caputoL1 α a dt f k = caputoDeriv α a f (a + (k + 1) * dt)`. -/
theorem caputoL1_affine_eq_caputoDeriv {α a dt m b : ℝ} {k : ℕ}
    (hα1 : α < 1) (hdt : 0 < dt) :
    caputoL1 α a dt (fun x ↦ m * x + b) k =
      caputoDeriv α a (fun x ↦ m * x + b) (a + ((k + 1 : ℕ) : ℝ) * dt) := by
  have hf : ContDiffOn ℝ 1 (fun x : ℝ ↦ m * x + b) (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)) :=
    (by fun_prop : ContDiff ℝ 1 (fun x : ℝ ↦ m * x + b)).contDiffOn
  have herr := caputoDeriv_sub_caputoL1_eq_sum hα1 hdt hf
  have hzero : ∑ j ∈ Finset.range (k + 1),
      ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
        (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
          (deriv (fun x : ℝ ↦ m * x + b) ζ -
            ((m * (a + ((j + 1 : ℕ) : ℝ) * dt) + b) - (m * (a + (j : ℝ) * dt) + b)) / dt) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcongr : ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
        (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
          (deriv (fun x : ℝ ↦ m * x + b) ζ -
            ((m * (a + ((j + 1 : ℕ) : ℝ) * dt) + b) - (m * (a + (j : ℝ) * dt) + b)) / dt) =
        ∫ _ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ ?_
      have hd : HasDerivAt (fun x : ℝ ↦ m * x + b) m ζ := by
        simpa using ((hasDerivAt_id' ζ).const_mul m).add_const b
      have hsl : ((m * (a + ((j + 1 : ℕ) : ℝ) * dt) + b) - (m * (a + (j : ℝ) * dt) + b)) / dt =
          m := by push_cast; field_simp [hdt.ne']; ring
      rw [hd.deriv, hsl, sub_self, mul_zero]
    rw [hcongr, integral_zero]
  rw [hzero, mul_zero] at herr
  exact (sub_eq_zero.mp herr).symm

/-! ### 4. Lin–Xu $O(\Delta\eta^{2 - \alpha})$ Truncation Error Bounds -/

private noncomputable def cellError (f : ℝ → ℝ) (t₀ t₁ ζ : ℝ) : ℝ :=
  f ζ - (f t₀ + (f t₁ - f t₀) / (t₁ - t₀) * (ζ - t₀))

private lemma cellError_deriv {f : ℝ → ℝ} {a b t₀ t₁ ζ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (ht₀ : a ≤ t₀) (ht₁ : t₁ ≤ b) (hζ : ζ ∈ Ioo t₀ t₁) :
    HasDerivAt (cellError f t₀ t₁)
      (deriv f ζ - (f t₁ - f t₀) / (t₁ - t₀)) ζ := by
  have hmem : ζ ∈ Ioo a b := ⟨ht₀.trans_lt hζ.1, hζ.2.trans_le ht₁⟩
  have hf_diff : DifferentiableAt ℝ f ζ :=
    ((hf ζ (Ioo_subset_Icc_self hmem)).differentiableWithinAt one_ne_zero).differentiableAt
      (Icc_mem_nhds hmem.1 hmem.2)
  have hd_lin : HasDerivAt (fun x : ℝ ↦ f t₀ + (f t₁ - f t₀) / (t₁ - t₀) * (x - t₀))
      ((f t₁ - f t₀) / (t₁ - t₀)) ζ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (f t₁ - f t₀) / (t₁ - t₀) * (x - t₀))
        ((f t₁ - f t₀) / (t₁ - t₀) * 1) ζ :=
      ((hasDerivAt_id' ζ).sub_const t₀).const_mul _
    exact ((hasDerivAt_const ζ (f t₀)).add h1).congr_deriv (by ring)
  exact hf_diff.hasDerivAt.sub hd_lin

private lemma abs_cellError_le {f : ℝ → ℝ} {a b t₀ t₁ M₂ : ℝ}
    (ht : t₀ < t₁) (ht₀ : a ≤ t₀) (ht₁ : t₁ ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hM₂ : ∀ ζ ∈ Ioo a b, |deriv (deriv f) ζ| ≤ M₂) :
    ∀ ζ ∈ Icc t₀ t₁, |cellError f t₀ t₁ ζ| ≤ (M₂ / 2) * ((ζ - t₀) * (t₁ - ζ)) := by
  have hf_oo : ContDiffOn ℝ (1 + 1 : ℕ∞ω) f (Ioo a b) := hf.mono Ioo_subset_Icc_self
  have hf_oo_diff : DifferentiableOn ℝ (deriv f) (Ioo a b) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hf_oo).2.2.differentiableOn one_ne_zero
  intro ζ hζ
  rcases eq_or_lt_of_le hζ.1 with rfl | hζ0
  · simp [cellError]
  rcases eq_or_lt_of_le hζ.2 with rfl | hζ1
  · simp [cellError, div_mul_cancel₀ _ (sub_pos.mpr ht).ne']
  set e := cellError f t₀ t₁
  set C : ℝ := e ζ / ((ζ - t₀) * (t₁ - ζ))
  let g : ℝ → ℝ := fun x ↦ e x - C * ((x - t₀) * (t₁ - x))
  have hg_cont : ContinuousOn g (Icc t₀ t₁) := by
    have hfc : ContinuousOn f (Icc t₀ t₁) := hf.continuousOn.mono (Icc_subset_Icc ht₀ ht₁)
    exact (hfc.sub (by fun_prop)).sub (by fun_prop)
  have he_deriv : ∀ x ∈ Ioo t₀ t₁,
      HasDerivAt e (deriv f x - (f t₁ - f t₀) / (t₁ - t₀)) x :=
    fun x hx ↦ cellError_deriv hf.of_succ ht₀ ht₁ hx
  have hg_deriv : ∀ x ∈ Ioo t₀ t₁,
      HasDerivAt g (deriv f x - (f t₁ - f t₀) / (t₁ - t₀) - C * (t₀ + t₁ - 2 * x)) x := by
    intro x hx
    have hq : HasDerivAt (fun y : ℝ ↦ C * ((y - t₀) * (t₁ - y))) (C * (t₀ + t₁ - 2 * x)) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ (y - t₀) * (t₁ - y))
          (1 * (t₁ - x) + (x - t₀) * (-1)) x :=
        ((hasDerivAt_id' x).sub_const t₀).mul ((hasDerivAt_id' x).const_sub t₁)
      exact (hp.const_mul C).congr_deriv (by ring)
    exact (he_deriv x hx).sub hq
  have hg_t₀ : g t₀ = 0 := by simp [g, e, cellError]
  have hg_t₁ : g t₁ = 0 := by simp [g, e, cellError, div_mul_cancel₀ _ (sub_pos.mpr ht).ne']
  have hg_ζ : g ζ = 0 := by
    have hden : (ζ - t₀) * (t₁ - ζ) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr hζ0).ne' (sub_pos.mpr hζ1).ne'
    simp [g, C, div_mul_cancel₀ _ hden]
  obtain ⟨ξ₁, hξ₁, hdg₁⟩ := exists_hasDerivAt_eq_zero hζ0
    (hg_cont.mono (Icc_subset_Icc_right hζ1.le)) (hg_t₀.trans hg_ζ.symm)
    fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans hζ1⟩
  obtain ⟨ξ₂, hξ₂, hdg₂⟩ := exists_hasDerivAt_eq_zero hζ1
    (hg_cont.mono (Icc_subset_Icc_left hζ0.le)) (hg_ζ.trans hg_t₁.symm)
    fun x hx ↦ hg_deriv x ⟨hζ0.trans hx.1, hx.2⟩
  have hξ_lt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  let dg : ℝ → ℝ := fun x ↦ deriv f x - (f t₁ - f t₀) / (t₁ - t₀) - C * (t₀ + t₁ - 2 * x)
  have hdg_cont : ContinuousOn dg (Icc ξ₁ ξ₂) := by
    have hd_sub : Icc ξ₁ ξ₂ ⊆ Ioo a b := Icc_subset_Ioo (ht₀.trans_lt hξ₁.1) (hξ₂.2.trans_le ht₁)
    exact ((hf_oo_diff.continuousOn.mono hd_sub).sub continuousOn_const).sub (by fun_prop)
  have hdg_deriv : ∀ x ∈ Ioo ξ₁ ξ₂, HasDerivAt dg (deriv (deriv f) x + 2 * C) x := by
    intro x hx
    have hx_oo : x ∈ Ioo a b :=
      ⟨ht₀.trans_lt (hξ₁.1.trans hx.1), (hx.2.trans hξ₂.2).trans_le ht₁⟩
    have hdf : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
      ((hf_oo_diff x hx_oo).differentiableAt (isOpen_Ioo.mem_nhds hx_oo)).hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ ↦ (f t₁ - f t₀) / (t₁ - t₀) + C * (t₀ + t₁ - 2 * y))
        (-2 * C) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ C * (t₀ + t₁ - 2 * y)) (C * (-2)) x :=
        (((hasDerivAt_id' x).const_mul 2).const_sub (t₀ + t₁)).congr_deriv (by ring) |>.const_mul C
      exact ((hasDerivAt_const x _).add h1).congr_deriv (by ring)
    have heq : dg = fun y ↦ deriv f y - ((f t₁ - f t₀) / (t₁ - t₀) + C * (t₀ + t₁ - 2 * y)) := by
      ext y; ring
    rw [heq]
    exact (hdf.sub hlin).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hd2g⟩ := exists_hasDerivAt_eq_zero hξ_lt hdg_cont (hdg₁.trans hdg₂.symm)
    hdg_deriv
  have hξ_oo : ξ ∈ Ioo a b :=
    ⟨ht₀.trans_lt (hξ₁.1.trans hξ.1), (hξ.2.trans hξ₂.2).trans_le ht₁⟩
  have hC_eq : C = -deriv (deriv f) ξ / 2 := by linarith
  have hC_abs : |C| ≤ M₂ / 2 := by
    rw [hC_eq, abs_div, abs_neg, abs_two]
    exact div_le_div_of_nonneg_right (hM₂ ξ hξ_oo) (by norm_num)
  have hprod_nn : 0 ≤ (ζ - t₀) * (t₁ - ζ) :=
    mul_nonneg (sub_nonneg.mpr hζ0.le) (sub_nonneg.mpr hζ1.le)
  have he_eq : e ζ = C * ((ζ - t₀) * (t₁ - ζ)) := by
    have hden : (ζ - t₀) * (t₁ - ζ) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr hζ0).ne' (sub_pos.mpr hζ1).ne'
    dsimp [C]; rw [div_mul_cancel₀ _ hden]
  calc
    |e ζ| = |C| * ((ζ - t₀) * (t₁ - ζ)) := by rw [he_eq, abs_mul, abs_of_nonneg hprod_nn]
    _ ≤ (M₂ / 2) * ((ζ - t₀) * (t₁ - ζ)) := mul_le_mul_of_nonneg_right hC_abs hprod_nn

private lemma abs_cellError_le_eighth {f : ℝ → ℝ} {a b t₀ t₁ M₂ : ℝ}
    (ht : t₀ < t₁) (ht₀ : a ≤ t₀) (ht₁ : t₁ ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hM₂ : ∀ ζ ∈ Ioo a b, |deriv (deriv f) ζ| ≤ M₂) :
    ∀ ζ ∈ Icc t₀ t₁, |cellError f t₀ t₁ ζ| ≤ (M₂ / 8) * (t₁ - t₀) ^ 2 := by
  intro ζ hζ
  have hM₂_nn : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hM₂ ((a + b) / 2)
      ⟨by linarith [ht₀.trans_lt (ht.trans_le ht₁)], by linarith [ht₀.trans_lt (ht.trans_le ht₁)]⟩)
  have hquad := abs_cellError_le ht ht₀ ht₁ hf hM₂ ζ hζ
  have hsq : (ζ - t₀) * (t₁ - ζ) ≤ (t₁ - t₀) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((ζ - t₀) - (t₁ - ζ))]
  calc
    |cellError f t₀ t₁ ζ| ≤ (M₂ / 2) * ((ζ - t₀) * (t₁ - ζ)) := hquad
    _ ≤ (M₂ / 2) * ((t₁ - t₀) ^ 2 / 4) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (M₂ / 8) * (t₁ - t₀) ^ 2 := by ring

private lemma abs_cellError_deriv_le {f : ℝ → ℝ} {a b t₀ t₁ M₂ : ℝ}
    (ht : t₀ < t₁) (ht₀ : a ≤ t₀) (ht₁ : t₁ ≤ b)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hM₂ : ∀ ζ ∈ Ioo a b, |deriv (deriv f) ζ| ≤ M₂) :
    ∀ ζ ∈ Ioo t₀ t₁, |deriv f ζ - (f t₁ - f t₀) / (t₁ - t₀)| ≤ M₂ * (t₁ - t₀) := by
  have hf_oo : ContDiffOn ℝ (1 + 1 : ℕ∞ω) f (Ioo a b) := hf.mono Ioo_subset_Icc_self
  have hf_oo_diff : DifferentiableOn ℝ (deriv f) (Ioo a b) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hf_oo).2.2.differentiableOn one_ne_zero
  have hf_cont : ContinuousOn f (Icc t₀ t₁) := hf.continuousOn.mono (Icc_subset_Icc ht₀ ht₁)
  have hf_deriv : ∀ x ∈ Ioo t₀ t₁, HasDerivAt f (deriv f x) x := by
    intro x hx
    have hx_oo : x ∈ Ioo a b := ⟨ht₀.trans_lt hx.1, hx.2.trans_le ht₁⟩
    exact ((hf.of_succ x (Ioo_subset_Icc_self hx_oo)).differentiableWithinAt
      one_ne_zero).differentiableAt (Icc_mem_nhds hx_oo.1 hx_oo.2) |>.hasDerivAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht hf_cont hf_deriv
  intro ζ hζ
  rw [← hslope]
  have hsub_oo : uIcc ξ ζ ⊆ Ioo a b := fun x hx ↦ by
    have hx' : x ∈ Icc (min ξ ζ) (max ξ ζ) := by simpa only [uIcc] using hx
    exact ⟨(ht₀.trans_lt (lt_min hξ.1 hζ.1)).trans_le hx'.1,
      hx'.2.trans_lt ((max_lt hξ.2 hζ.2).trans_le ht₁)⟩
  have hdiff_u : ∀ x ∈ uIcc ξ ζ, DifferentiableAt ℝ (deriv f) x := fun x hx ↦
    (hf_oo_diff x (hsub_oo hx)).differentiableAt (isOpen_Ioo.mem_nhds (hsub_oo hx))
  have hbound : ∀ x ∈ uIcc ξ ζ, ‖deriv (deriv f) x‖ ≤ M₂ := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hM₂ x (hsub_oo hx)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv f) hdiff_u hbound
    (convex_uIcc ξ ζ) right_mem_uIcc left_mem_uIcc
  simp only [Real.norm_eq_abs] at hmv
  rw [abs_sub_comm] at hmv
  have hdist : |ξ - ζ| ≤ t₁ - t₀ := abs_sub_le_iff.mpr
    ⟨by linarith [hξ.2, hζ.1], by linarith [hζ.2, hξ.1]⟩
  have hM₂_nn : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hM₂ ξ ⟨ht₀.trans_lt hξ.1, hξ.2.trans_le ht₁⟩)
  exact hmv.trans (mul_le_mul_of_nonneg_left hdist hM₂_nn)

private lemma cellError_interval_ibp {α tk1 t₀ t₁ b₀ b₁ : ℝ} {f : ℝ → ℝ}
    (hbt : b₀ < b₁) (hb_sub : Icc b₀ b₁ ⊆ Icc t₀ t₁) (htk : b₁ < tk1)
    (hf_deriv : ∀ ζ ∈ Ioo t₀ t₁, HasDerivAt (cellError f t₀ t₁)
      (deriv f ζ - (f t₁ - f t₀) / (t₁ - t₀)) ζ)
    (hf_cont : ContinuousOn (cellError f t₀ t₁) (Icc b₀ b₁))
    (hv' : IntervalIntegrable (fun ζ ↦ deriv f ζ - (f t₁ - f t₀) / (t₁ - t₀)) volume b₀ b₁) :
    ∫ ζ in b₀..b₁, (tk1 - ζ) ^ (-α) * (deriv f ζ - (f t₁ - f t₀) / (t₁ - t₀)) =
      (tk1 - b₁) ^ (-α) * cellError f t₀ t₁ b₁ -
        (tk1 - b₀) ^ (-α) * cellError f t₀ t₁ b₀ -
        ∫ ζ in b₀..b₁, α * (tk1 - ζ) ^ (-α - 1) * cellError f t₀ t₁ ζ := by
  let u : ℝ → ℝ := fun ζ ↦ (tk1 - ζ) ^ (-α)
  let u' : ℝ → ℝ := fun ζ ↦ α * (tk1 - ζ) ^ (-α - 1)
  have hu : ∀ ζ ∈ [[b₀, b₁]], HasDerivAt u (u' ζ) ζ := by
    intro ζ hζ
    rw [uIcc_of_le hbt.le] at hζ
    have hpos : 0 < tk1 - ζ := by linarith [hζ.2, htk]
    have hd := ((hasDerivAt_id' ζ).const_sub tk1).rpow_const (p := -α) (Or.inl hpos.ne')
    exact hd.congr_deriv (by dsimp [u']; ring)
  have hu' : IntervalIntegrable u' volume b₀ b₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hbt.le]
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun ζ hζ ↦ Or.inl ?_)
    exact (by linarith [hζ.2, htk] : 0 < tk1 - ζ).ne'
  have hvv' : ∀ ζ ∈ Ioo (min b₀ b₁) (max b₀ b₁),
      HasDerivAt (cellError f t₀ t₁) (deriv f ζ - (f t₁ - f t₀) / (t₁ - t₀)) ζ := by
    intro ζ hζ
    rw [min_eq_left hbt.le, max_eq_right hbt.le] at hζ
    have h0 : t₀ < ζ := (hb_sub ⟨le_rfl, hbt.le⟩).1.trans_lt hζ.1
    have h1 : ζ < t₁ := hζ.2.trans_le (hb_sub ⟨hbt.le, le_rfl⟩).2
    exact hf_deriv ζ ⟨h0, h1⟩
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun ζ hζ ↦ (hu ζ hζ).continuousAt.continuousWithinAt) (by rwa [uIcc_of_le hbt.le])
    (fun ζ hζ ↦ hu ζ (mem_Icc_of_Ioo hζ)) hvv' hu' hv'

private lemma cell_v'_intervalIntegrable {a dt : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ 1 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    (t₀ t₁ : ℝ) {b₀ b₁ : ℝ} (hbt : b₀ < b₁) (ha_b₀ : a ≤ b₀)
    (hb₁_tk : b₁ ≤ a + ((k + 1 : ℕ) : ℝ) * dt) :
    IntervalIntegrable (fun ζ ↦ deriv f ζ - (f t₁ - f t₀) / dt) volume b₀ b₁ := by
  set tk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * dt
  have hfull_lt : a < tk1 := (ha_b₀.trans_lt hbt).trans_le hb₁_tk
  have hd_within : IntervalIntegrable (fun ζ ↦ derivWithin f (Icc a tk1) ζ - (f t₁ - f t₀) / dt)
      volume b₀ b₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hbt.le]
    have hdw : ContinuousOn (derivWithin f (Icc a tk1)) (Icc a tk1) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hfull_lt) le_rfl
    exact (hdw.mono (Icc_subset_Icc ha_b₀ hb₁_tk)).sub continuousOn_const
  refine hd_within.congr_ae ?_
  rw [EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hbt.le]
  filter_upwards [ae_iff.mpr (by simp : volume {ζ : ℝ | ¬ζ ≠ b₁} = 0)] with ζ hζ_ne hζ
  have hζ_oo : ζ ∈ Ioo a tk1 := ⟨ha_b₀.trans_lt hζ.1, (lt_of_le_of_ne hζ.2 hζ_ne).trans_le hb₁_tk⟩
  simp only [derivWithin_of_mem_nhds (Icc_mem_nhds hζ_oo.1 hζ_oo.2)]

private lemma history_cells_sum_le {α a dt M₂ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    (hM₂ : ∀ ζ ∈ Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt), |deriv (deriv f) ζ| ≤ M₂) :
    ∑ j ∈ Finset.range k,
      |∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
        (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
          (deriv f ζ - (f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt)) / dt)| ≤
      (M₂ / 8) * dt ^ (2 - α) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hM₂_nn : 0 ≤ M₂ :=
      (abs_nonneg _).trans (hM₂ (a + dt / 2) ⟨by linarith, by push_cast; linarith⟩)
    simp only [Finset.range_zero, Finset.sum_empty]; positivity
  set tk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * dt
  set tk : ℝ := a + (k : ℝ) * dt
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ (a + dt / 2) ⟨by linarith, by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith⟩)
  have hcell : ∀ j ∈ Finset.range k,
      |∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
        (tk1 - ζ) ^ (-α) *
          (deriv f ζ - (f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt)) / dt)| ≤
        (M₂ / 8) * dt ^ 2 *
          ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
            α * (tk1 - ζ) ^ (-α - 1) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    set tj : ℝ := a + (j : ℝ) * dt
    set tj1 : ℝ := a + ((j + 1 : ℕ) : ℝ) * dt
    have htj_lt : tj < tj1 := by dsimp [tj, tj1]; push_cast; linarith
    have htj1_tk1 : tj1 < tk1 := by
      have hj1 : ((j + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hjk
      dsimp [tj1, tk1]; nlinarith
    have ha_tj : a ≤ tj := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hdt.le)
    have hdt_tj : tj1 - tj = dt := by dsimp [tj, tj1]; push_cast; ring
    have hv_cont : ContinuousOn (cellError f tj tj1) (Icc tj tj1) :=
      (hf.continuousOn.mono (cell_Icc_subset hdt.le hjk.le)).sub (by fun_prop)
    have hv' := cell_v'_intervalIntegrable hf.of_succ tj tj1 htj_lt ha_tj htj1_tk1.le
    have hibp := cellError_interval_ibp (α := α) htj_lt le_rfl htj1_tk1
      (fun ζ hζ ↦ cellError_deriv hf.of_succ ha_tj htj1_tk1.le hζ) hv_cont
      (by simpa [hdt_tj] using hv')
    have hv_tj : cellError f tj tj1 tj = 0 := by simp [cellError]
    have hv_tj1 : cellError f tj tj1 tj1 = 0 := by
      simp [cellError, hdt_tj, div_mul_cancel₀ _ hdt.ne']
    have hibp_simp : ∫ ζ in tj..tj1, (tk1 - ζ) ^ (-α) * (deriv f ζ - (f tj1 - f tj) / dt) =
        -∫ ζ in tj..tj1, α * (tk1 - ζ) ^ (-α - 1) * cellError f tj tj1 ζ := by
      rw [hdt_tj, hv_tj, hv_tj1] at hibp; linarith
    have hibp_oo :
        ∫ ζ in Ioo tj tj1, (tk1 - ζ) ^ (-α) * (deriv f ζ - (f tj1 - f tj) / dt) =
          -∫ ζ in Ioo tj tj1, α * (tk1 - ζ) ^ (-α - 1) * cellError f tj tj1 ζ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htj_lt.le,
        hibp_simp, intervalIntegral.integral_of_le htj_lt.le, integral_Ioc_eq_integral_Ioo]
    rw [hibp_oo, abs_neg]
    have hint_rhs : IntegrableOn (fun ζ ↦ α * (tk1 - ζ) ^ (-α - 1) * ((M₂ / 8) * dt ^ 2))
        (Ioo tj tj1) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      exact (continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun ζ hζ ↦
          Or.inl (by linarith [hζ.2, htj1_tk1] : 0 < tk1 - ζ).ne')).mul continuousOn_const
    have hint_lhs : IntegrableOn (fun ζ ↦ α * (tk1 - ζ) ^ (-α - 1) * cellError f tj tj1 ζ)
        (Ioo tj tj1) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      exact (continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun ζ hζ ↦
          Or.inl (by linarith [hζ.2, htj1_tk1] : 0 < tk1 - ζ).ne')).mul hv_cont
    have habs_int :
        |∫ ζ in Ioo tj tj1, α * (tk1 - ζ) ^ (-α - 1) * cellError f tj tj1 ζ| ≤
          ∫ ζ in Ioo tj tj1, α * (tk1 - ζ) ^ (-α - 1) * ((M₂ / 8) * dt ^ 2) := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_lhs.norm
        hint_rhs measurableSet_Ioo fun ζ hζ ↦ ?_)
      have hpos : 0 < tk1 - ζ := by linarith [hζ.2, htj1_tk1]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα0,
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα0.le (Real.rpow_pos_of_pos hpos _).le)
      have herr := abs_cellError_le_eighth htj_lt ha_tj htj1_tk1.le hf hM₂ ζ
        (Ioo_subset_Icc_self hζ)
      rwa [show tj1 - tj = dt by dsimp [tj, tj1]; push_cast; ring] at herr
    refine habs_int.trans_eq ?_
    rw [integral_mul_const, mul_comm _ ((M₂ / 8) * dt ^ 2)]
  have hker_int : IntegrableOn (fun ζ ↦ α * (tk1 - ζ) ^ (-α - 1)) (Ioo a tk) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    refine continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun ζ hζ ↦ Or.inl ?_)
    dsimp [tk, tk1] at hζ ⊢; push_cast at hζ ⊢; linarith [hζ.2]
  have hint_ker : ∫ ζ in Ioo a tk, α * (tk1 - ζ) ^ (-α - 1) =
      dt ^ (-α) - (((k + 1 : ℕ) : ℝ) * dt) ^ (-α) := by
    have ha_tk : a ≤ tk := by dsimp [tk]; exact le_add_of_nonneg_right (by positivity)
    have htk_lt_tk1 : tk < tk1 := by dsimp [tk, tk1]; push_cast; linarith
    have h0_not_mem : (0 : ℝ) ∉ [[tk1 - tk, tk1 - a]] := by
      rw [uIcc_of_le (by linarith : tk1 - tk ≤ tk1 - a)]
      exact fun h0 ↦ by linarith [h0.1, sub_pos.mpr htk_lt_tk1]
    have hrpow_eval : ∫ u in (tk1 - tk)..(tk1 - a), u ^ (-α - 1) =
        ((tk1 - a) ^ (-α) - (tk1 - tk) ^ (-α)) / (-α) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩), show (-α - 1) + 1 = -α by ring]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_tk,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α - 1)) tk1, hrpow_eval,
      show tk1 - tk = dt by dsimp [tk1, tk]; push_cast; ring,
      show tk1 - a = ((k + 1 : ℕ) : ℝ) * dt by dsimp [tk1]; ring]
    field_simp [hα0.ne']; ring
  have hker_le : ∫ ζ in Ioo a tk, α * (tk1 - ζ) ^ (-α - 1) ≤ dt ^ (-α) := by
    rw [hint_ker]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * dt) (-α)]
  calc
    ∑ j ∈ Finset.range k,
      |∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
        (tk1 - ζ) ^ (-α) *
          (deriv f ζ - (f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt)) / dt)|
        ≤ (M₂ / 8) * dt ^ 2 *
            ∑ j ∈ Finset.range k,
              ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
                α * (tk1 - ζ) ^ (-α - 1) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hcell
    _ = (M₂ / 8) * dt ^ 2 * ∫ ζ in Ioo a tk, α * (tk1 - ζ) ^ (-α - 1) := by
          rw [← setIntegral_Ioo_split_grid hdt k hker_int]
    _ ≤ (M₂ / 8) * dt ^ 2 * dt ^ (-α) := mul_le_mul_of_nonneg_left hker_le (by positivity)
    _ = (M₂ / 8) * dt ^ (2 - α) := by
          rw [mul_assoc, ← Real.rpow_natCast dt 2, ← Real.rpow_add hdt,
            show ((2 : ℕ) : ℝ) + (-α) = 2 - α by ring]

private lemma terminal_cell_elem_le {α a dt M₂ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    (hM₂ : ∀ ζ ∈ Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt), |deriv (deriv f) ζ| ≤ M₂) :
    |∫ ζ in Ioo (a + (k : ℝ) * dt) (a + ((k + 1 : ℕ) : ℝ) * dt),
      (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
        (deriv f ζ - (f (a + ((k + 1 : ℕ) : ℝ) * dt) - f (a + (k : ℝ) * dt)) / dt)| ≤
      M₂ / (1 - α) * dt ^ (2 - α) := by
  set tk : ℝ := a + (k : ℝ) * dt
  set tk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * dt
  have htk_lt : tk < tk1 := by dsimp [tk, tk1]; push_cast; linarith
  have hint_lhs : IntegrableOn
      (fun ζ ↦ (tk1 - ζ) ^ (-α) * (deriv f ζ - (f tk1 - f tk) / dt)) (Ioo tk tk1) := by
    have hi1 := integrableOn_cell_kernel_deriv hα1 hdt hf.of_succ le_rfl
    have hi2 := integrableOn_cell_kernel_const (a := a) (dt := dt) (α := α) (k := k)
      hα1 hdt le_rfl ((f tk1 - f tk) / dt)
    exact (hi1.sub hi2).congr_fun (fun ζ _ ↦ by dsimp [tk, tk1]; ring) measurableSet_Ioo
  have hint_rhs : IntegrableOn (fun ζ ↦ (tk1 - ζ) ^ (-α) * (M₂ * dt)) (Ioo tk tk1) :=
    integrableOn_cell_kernel_const (a := a) (dt := dt) (α := α) (k := k) hα1 hdt le_rfl (M₂ * dt)
  have hbound :
      |∫ ζ in Ioo tk tk1, (tk1 - ζ) ^ (-α) * (deriv f ζ - (f tk1 - f tk) / dt)| ≤
        ∫ ζ in Ioo tk tk1, (tk1 - ζ) ^ (-α) * (M₂ * dt) := by
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_lhs.norm
      hint_rhs measurableSet_Ioo fun ζ hζ ↦ ?_)
    have hpos : 0 < tk1 - ζ := sub_pos.mpr hζ.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hpos _).le
    have herr := abs_cellError_deriv_le htk_lt
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hdt.le)) le_rfl hf hM₂ ζ hζ
    rwa [show tk1 - tk = dt by dsimp [tk, tk1]; push_cast; ring] at herr
  have hker : ∫ ζ in Ioo tk tk1, (tk1 - ζ) ^ (-α) * (M₂ * dt) =
      M₂ / (1 - α) * dt ^ (2 - α) := by
    rw [integral_mul_const, integral_Ioo_rpow_eq_caputoL1Weight hα1 hdt le_rfl,
      Nat.sub_self, caputoL1Weight_zero hα1, mul_one]
    have hrpow : dt ^ (1 - α) * dt = dt ^ (2 - α) := by
      calc dt ^ (1 - α) * dt = dt ^ (1 - α) * dt ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = dt ^ (2 - α) := by rw [← Real.rpow_add hdt]; congr 1; ring
    calc dt ^ (1 - α) / (1 - α) * (M₂ * dt) = (M₂ / (1 - α)) * (dt ^ (1 - α) * dt) := by ring
      _ = M₂ / (1 - α) * dt ^ (2 - α) := by rw [hrpow]
  exact hbound.trans_eq hker

private lemma terminal_cell_ibp_integral_bound {α dt M₂ tk tk1 : ℝ}
    (hα1 : α < 1) (hdt : 0 < dt) (htk_eq : tk1 - tk = dt)
    (h1α : (1 : ℝ) - α ≠ 0) (h2α : (2 : ℝ) - α ≠ 0) :
    ∫ ζ in Ioo tk tk1, (α * M₂ / 2) * ((ζ - tk) * (tk1 - ζ) ^ (-α)) =
      (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) := by
  have htk_lt : tk < tk1 := by linarith
  have hshift : ∫ ζ in Ioo tk tk1, (ζ - tk) * (tk1 - ζ) ^ (-α) =
      ∫ u in Ioo 0 dt, (dt - u) * u ^ (-α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le htk_lt.le, ← intervalIntegral.integral_of_le hdt.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (dt - u) * u ^ (-α)) tk1 (a := tk) (b := tk1)
    rw [htk_eq, sub_self] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun ζ _ ↦ by
      rw [show dt - (tk1 - ζ) = ζ - tk by rw [← htk_eq]; ring]
  have hsub_u : ∫ u in Ioo 0 dt, (dt - u) * u ^ (-α) =
      dt * (∫ u in Ioo 0 dt, u ^ (-α)) - ∫ u in Ioo 0 dt, u ^ (1 - α) := by
    have hi1 : IntegrableOn (fun u : ℝ ↦ dt * u ^ (-α)) (Ioo 0 dt) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hdt.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul dt
    have hi2 : IntegrableOn (fun u : ℝ ↦ u ^ (1 - α)) (Ioo 0 dt) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hdt.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hcongr : ∫ u in Ioo 0 dt, (dt - u) * u ^ (-α) =
        ∫ u in Ioo 0 dt, (dt * u ^ (-α) - u ^ (1 - α)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [sub_mul]; congr 1
      calc u * u ^ (-α) = u ^ (1 : ℝ) * u ^ (-α) := by rw [Real.rpow_one]
        _ = u ^ (1 - α) := by rw [← Real.rpow_add hu.1, show (1 : ℝ) + (-α) = 1 - α by ring]
    rw [hcongr, integral_sub hi1 hi2, integral_const_mul]
  have hint1 : ∫ u in Ioo 0 dt, u ^ (-α) = dt ^ (1 - α) / (1 - α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hdt.le,
      integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
      Real.zero_rpow h1α, sub_zero]
  have hint2 : ∫ u in Ioo 0 dt, u ^ (1 - α) = dt ^ (2 - α) / (2 - α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hdt.le,
      integral_rpow (Or.inl (by linarith)), show 1 - α + 1 = 2 - α by ring,
      Real.zero_rpow h2α, sub_zero]
  have hrpow : dt * dt ^ (1 - α) = dt ^ (2 - α) := by
    calc dt * dt ^ (1 - α) = dt ^ (1 : ℝ) * dt ^ (1 - α) := by rw [Real.rpow_one]
      _ = dt ^ (2 - α) := by rw [← Real.rpow_add hdt]; congr 1; ring
  rw [integral_const_mul, hshift, hsub_u, hint1, hint2]
  calc (α * M₂ / 2) * (dt * (dt ^ (1 - α) / (1 - α)) - dt ^ (2 - α) / (2 - α))
      = (α * M₂ / 2) * (dt ^ (2 - α) / (1 - α) - dt ^ (2 - α) / (2 - α)) := by
        rw [mul_div_assoc', hrpow]
    _ = (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) := by field_simp [h1α, h2α]; ring

private lemma terminal_cell_ibp_step_le {α a dt M₂ ε : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    (hM₂ : ∀ ζ ∈ Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt), |deriv (deriv f) ζ| ≤ M₂)
    (hε : ε ∈ Ioo 0 dt) :
    |∫ ζ in (a + (k : ℝ) * dt)..(a + ((k + 1 : ℕ) : ℝ) * dt - ε),
      (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
        (deriv f ζ - (f (a + ((k + 1 : ℕ) : ℝ) * dt) - f (a + (k : ℝ) * dt)) / dt)| ≤
      (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) + (M₂ / 2) * dt * ε ^ (1 - α) := by
  set tk : ℝ := a + (k : ℝ) * dt
  set tk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * dt
  have htk_lt : tk < tk1 := by dsimp [tk, tk1]; push_cast; linarith
  have ha_tk : a ≤ tk := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hdt.le)
  have htk_eq : tk1 - tk = dt := by dsimp [tk, tk1]; push_cast; ring
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ (a + dt / 2) ⟨by linarith, by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith⟩)
  have hε0 : 0 < ε := hε.1
  have hε_lt : tk < tk1 - ε := by linarith [hε.2, htk_eq]
  have hv_cont : ContinuousOn (cellError f tk tk1) (Icc tk (tk1 - ε)) :=
    (hf.continuousOn.mono (Icc_subset_Icc ha_tk (by linarith))).sub (by fun_prop)
  have hv' := cell_v'_intervalIntegrable hf.of_succ tk tk1 hε_lt ha_tk (by linarith)
  have hibp := cellError_interval_ibp (α := α) hε_lt (Icc_subset_Icc le_rfl (by linarith))
    (by linarith : tk1 - ε < tk1) (fun ζ hζ ↦ cellError_deriv hf.of_succ ha_tk le_rfl hζ)
    hv_cont (by simpa [htk_eq] using hv')
  have hv_tk : cellError f tk tk1 tk = 0 := by simp [cellError]
  have hibp' : ∫ ζ in tk..(tk1 - ε),
        (tk1 - ζ) ^ (-α) * (deriv f ζ - (f tk1 - f tk) / dt) =
      ε ^ (-α) * cellError f tk tk1 (tk1 - ε) -
        ∫ ζ in tk..(tk1 - ε), α * (tk1 - ζ) ^ (-α - 1) * cellError f tk tk1 ζ := by
    simpa [htk_eq, show tk1 - (tk1 - ε) = ε by ring, hv_tk] using hibp
  have hv_err := abs_cellError_le htk_lt ha_tk le_rfl hf hM₂ (tk1 - ε) ⟨hε_lt.le, by linarith⟩
  have hbdry : |ε ^ (-α) * cellError f tk tk1 (tk1 - ε)| ≤ (M₂ / 2) * dt * ε ^ (1 - α) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε0 _)]
    have h1 : |cellError f tk tk1 (tk1 - ε)| ≤ (M₂ / 2) * (dt * ε) := by
      refine hv_err.trans ?_
      rw [show (tk1 - ε - tk) * (tk1 - (tk1 - ε)) = (dt - ε) * ε by rw [← htk_eq]; ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hε0, hε.2]) (by positivity)
    calc ε ^ (-α) * |cellError f tk tk1 (tk1 - ε)|
        ≤ ε ^ (-α) * ((M₂ / 2) * (dt * ε)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hε0 _).le
      _ = (M₂ / 2) * dt * (ε ^ (-α) * ε) := by ring
      _ = (M₂ / 2) * dt * ε ^ (1 - α) := by
          congr 1; calc ε ^ (-α) * ε = ε ^ (-α) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ε ^ (1 - α) := by rw [← Real.rpow_add hε0, show -α + 1 = 1 - α by ring]
  have hint_part :
      |∫ ζ in tk..(tk1 - ε), α * (tk1 - ζ) ^ (-α - 1) * cellError f tk tk1 ζ| ≤
        (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) := by
    rw [intervalIntegral.integral_of_le hε_lt.le, integral_Ioc_eq_integral_Ioo]
    have hmaj : IntegrableOn (fun ζ ↦ (α * M₂ / 2) * ((ζ - tk) * (tk1 - ζ) ^ (-α)))
        (Ioo tk tk1) := by
      have hlin : ContinuousOn (fun ζ : ℝ ↦ α * M₂ / 2 * (ζ - tk)) (Icc tk tk1) := by fun_prop
      have hk := integrableOn_cell_kernel_const (a := a) (dt := dt) (α := α) (k := k)
        hα1 hdt le_rfl (1 : ℝ)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hlin
      refine (hk.const_mul C).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        have hker : ContinuousOn (fun ζ : ℝ ↦ (tk1 - ζ) ^ (-α)) (Ioo tk tk1) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun ζ hζ ↦ Or.inl (sub_pos.mpr hζ.2).ne'
        exact ContinuousOn.congr (ContinuousOn.mul (hlin.mono Ioo_subset_Icc_self) hker)
          fun ζ _ ↦ by dsimp only [Pi.mul_apply]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
        have hpos : 0 < tk1 - ζ := sub_pos.mpr hζ.2
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _), mul_one]
        have hC' : |α * M₂ / 2 * (ζ - tk)| ≤ C := by
          have hb := hC ζ (Ioo_subset_Icc_self hζ); rwa [Real.norm_eq_abs] at hb
        calc |α * M₂ / 2| * (|ζ - tk| * (tk1 - ζ) ^ (-α))
            = |α * M₂ / 2 * (ζ - tk)| * (tk1 - ζ) ^ (-α) := by rw [abs_mul, mul_assoc]
          _ ≤ C * (tk1 - ζ) ^ (-α) :=
              mul_le_mul_of_nonneg_right hC' (Real.rpow_pos_of_pos hpos (-α)).le
    have hlhs_int : IntegrableOn (fun ζ ↦ α * (tk1 - ζ) ^ (-α - 1) * cellError f tk tk1 ζ)
        (Ioo tk (tk1 - ε)) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      exact (continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun ζ hζ ↦
          Or.inl (by linarith [hζ.2, hε0] : 0 < tk1 - ζ).ne')).mul hv_cont
    have h1 : |∫ ζ in Ioo tk (tk1 - ε), α * (tk1 - ζ) ^ (-α - 1) * cellError f tk tk1 ζ| ≤
        ∫ ζ in Ioo tk (tk1 - ε), (α * M₂ / 2) * ((ζ - tk) * (tk1 - ζ) ^ (-α)) := by
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hlhs_int.norm (hmaj.mono_set (Ioo_subset_Ioo_right (by linarith)))
          measurableSet_Ioo fun ζ hζ ↦ ?_)
      have hpos : 0 < tk1 - ζ := by linarith [hζ.2]
      have herr_ζ := abs_cellError_le htk_lt ha_tk le_rfl hf hM₂ ζ ⟨hζ.1.le, by linarith [hζ.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα0,
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      have hpow_eq : (tk1 - ζ) ^ (-α - 1) * (tk1 - ζ) = (tk1 - ζ) ^ (-α) := by
        calc (tk1 - ζ) ^ (-α - 1) * (tk1 - ζ)
            = (tk1 - ζ) ^ (-α - 1) * (tk1 - ζ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (tk1 - ζ) ^ (-α) := by rw [← Real.rpow_add hpos, show (-α - 1) + 1 = -α by ring]
      calc α * (tk1 - ζ) ^ (-α - 1) * |cellError f tk tk1 ζ|
          ≤ α * (tk1 - ζ) ^ (-α - 1) * ((M₂ / 2) * ((ζ - tk) * (tk1 - ζ))) :=
            mul_le_mul_of_nonneg_left herr_ζ (by positivity)
        _ = (α * M₂ / 2) * ((ζ - tk) * ((tk1 - ζ) ^ (-α - 1) * (tk1 - ζ))) := by ring
        _ = (α * M₂ / 2) * ((ζ - tk) * (tk1 - ζ) ^ (-α)) := by rw [hpow_eq]
    have h2 : ∫ ζ in Ioo tk (tk1 - ε), (α * M₂ / 2) * ((ζ - tk) * (tk1 - ζ) ^ (-α)) ≤
        ∫ ζ in Ioo tk tk1, (α * M₂ / 2) * ((ζ - tk) * (tk1 - ζ) ^ (-α)) := by
      refine setIntegral_mono_set hmaj (ae_restrict_mem measurableSet_Ioo |>.mono fun ζ hζ ↦ ?_)
        (Eventually.of_forall (Ioo_subset_Ioo_right (by linarith)))
      have hpos : 0 < tk1 - ζ := sub_pos.mpr hζ.2
      have hnn : 0 ≤ ζ - tk := sub_nonneg.mpr hζ.1.le
      positivity
    exact h1.trans (h2.trans_eq (terminal_cell_ibp_integral_bound hα1 hdt htk_eq
      (sub_ne_zero.mpr hα1.ne') (by linarith)))
  calc |∫ ζ in tk..(tk1 - ε), (tk1 - ζ) ^ (-α) * (deriv f ζ - (f tk1 - f tk) / dt)|
      = |ε ^ (-α) * cellError f tk tk1 (tk1 - ε) -
          ∫ ζ in tk..(tk1 - ε), α * (tk1 - ζ) ^ (-α - 1) * cellError f tk tk1 ζ| := by rw [hibp']
    _ ≤ |ε ^ (-α) * cellError f tk tk1 (tk1 - ε)| +
          |∫ ζ in tk..(tk1 - ε), α * (tk1 - ζ) ^ (-α - 1) * cellError f tk tk1 ζ| := abs_sub _ _
    _ ≤ (M₂ / 2) * dt * ε ^ (1 - α) + (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) :=
          add_le_add hbdry hint_part
    _ = (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) + (M₂ / 2) * dt * ε ^ (1 - α) := by
          ring

private lemma terminal_cell_ibp_le {α a dt M₂ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    (hM₂ : ∀ ζ ∈ Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt), |deriv (deriv f) ζ| ≤ M₂) :
    |∫ ζ in Ioo (a + (k : ℝ) * dt) (a + ((k + 1 : ℕ) : ℝ) * dt),
      (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
        (deriv f ζ - (f (a + ((k + 1 : ℕ) : ℝ) * dt) - f (a + (k : ℝ) * dt)) / dt)| ≤
      (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) := by
  set tk : ℝ := a + (k : ℝ) * dt
  set tk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * dt
  have htk_lt : tk < tk1 := by dsimp [tk, tk1]; push_cast; linarith
  have htk_eq : tk1 - tk = dt := by dsimp [tk, tk1]; push_cast; ring
  let g : ℝ → ℝ := fun ζ ↦ (tk1 - ζ) ^ (-α) * (deriv f ζ - (f tk1 - f tk) / dt)
  have hg_int : IntegrableOn g (Ioo tk tk1) := by
    have hi1 := integrableOn_cell_kernel_deriv hα1 hdt hf.of_succ le_rfl
    have hi2 := integrableOn_cell_kernel_const (a := a) (dt := dt) (α := α) (k := k)
      hα1 hdt le_rfl ((f tk1 - f tk) / dt)
    exact (hi1.sub hi2).congr_fun (fun ζ _ ↦ by dsimp [g, tk, tk1]; ring) measurableSet_Ioo
  have hI_tendsto : Tendsto (fun ε : ℝ ↦ ∫ ζ in tk..(tk1 - ε), g ζ) (𝓝[>] 0)
      (𝓝 (∫ ζ in Ioo tk tk1, g ζ)) := by
    have hI_full : IntervalIntegrable g volume tk tk1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le htk_lt.le).mpr hg_int
    have hcont : ContinuousOn (fun b : ℝ ↦ ∫ ζ in tk..b, g ζ) (Icc tk tk1) := by
      simpa [uIcc_of_le htk_lt.le] using
        intervalIntegral.continuousOn_primitive_interval' (a := tk) hI_full left_mem_uIcc
    have ht_lim : Tendsto (fun ε : ℝ ↦ tk1 - ε) (𝓝[>] 0) (𝓝[Icc tk tk1] tk1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun ε : ℝ ↦ tk1 - ε) 0 :=
          continuousAt_const.sub continuousAt_id
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hdt] with ε hε
        exact ⟨by linarith [hε.2, htk_eq], by linarith [hε.1]⟩
    have hlim := (hcont.continuousWithinAt ⟨htk_lt.le, le_rfl⟩).tendsto.comp ht_lim
    rwa [intervalIntegral.integral_of_le htk_lt.le, integral_Ioc_eq_integral_Ioo] at hlim
  have hbound_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |∫ ζ in tk..(tk1 - ε), g ζ| ≤ (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) +
        (M₂ / 2) * dt * ε ^ (1 - α) := by
    filter_upwards [Ioo_mem_nhdsGT hdt] with ε hε
    exact terminal_cell_ibp_step_le hα0 hα1 hdt hf hM₂ hε
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) + (M₂ / 2) * dt * ε ^ (1 - α))
      (𝓝[>] 0) (𝓝 ((α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α))) := by
    have hpow : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ 1 - α)).tendsto 0
      rw [Real.zero_rpow (sub_ne_zero.mpr hα1.ne')] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  exact le_of_tendsto_of_tendsto hI_tendsto.abs hlim_rhs hbound_ev

/-- **Lin–Xu $\mathcal{O}(\Delta\eta^{2 - \alpha})$ truncation error bound** (elementary terminal
estimate plus history integration by parts): for $\alpha \in (0, 1)$, $\Delta\eta > 0$,
$f : \mathbb{R} \to \mathbb{R}$ twice continuously differentiable on $[a, t_{k + 1}]$ with
$|f''(\zeta)| \le M_2$ on $(a, t_{k + 1})$,
$|({}^C D_{a^+}^\alpha f)(t_{k + 1}) - (\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} f)_{k + 1}|
\le \left(\frac{1}{\Gamma(2 - \alpha)} + \frac{1}{8\Gamma(1 - \alpha)}\right)
M_2\,\Delta\eta^{2 - \alpha}$. -/
theorem abs_caputoDeriv_sub_caputoL1_le {α a dt M₂ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    (hM₂ : ∀ ζ ∈ Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt), |deriv (deriv f) ζ| ≤ M₂) :
    |caputoDeriv α a f (a + ((k + 1 : ℕ) : ℝ) * dt) - caputoL1 α a dt f k| ≤
      ((Real.Gamma (2 - α))⁻¹ + (8 * Real.Gamma (1 - α))⁻¹) * M₂ * dt ^ (2 - α) := by
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne')]
  rw [caputoDeriv_sub_caputoL1_eq_sum hα1 hdt hf.of_succ, abs_mul,
    abs_of_pos (inv_pos.mpr hG1), Finset.sum_range_succ]
  set S : ℝ := ∑ j ∈ Finset.range k,
    ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
      (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
        (deriv f ζ - (f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt)) / dt)
  set T : ℝ := ∫ ζ in Ioo (a + (k : ℝ) * dt) (a + ((k + 1 : ℕ) : ℝ) * dt),
    (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
      (deriv f ζ - (f (a + ((k + 1 : ℕ) : ℝ) * dt) - f (a + (k : ℝ) * dt)) / dt)
  have hS : |S| ≤ (M₂ / 8) * dt ^ (2 - α) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (history_cells_sum_le hα0 hα1 hdt hf hM₂)
  have hT : |T| ≤ M₂ / (1 - α) * dt ^ (2 - α) := terminal_cell_elem_le hα1 hdt hf hM₂
  have hcomb :
      (Real.Gamma (1 - α))⁻¹ * ((M₂ / 8) * dt ^ (2 - α) + M₂ / (1 - α) * dt ^ (2 - α)) =
        ((Real.Gamma (2 - α))⁻¹ + (8 * Real.Gamma (1 - α))⁻¹) * M₂ * dt ^ (2 - α) := by
    rw [hG2]; have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    field_simp [hG1.ne', h1α]; ring
  exact (mul_le_mul_of_nonneg_left ((abs_add_le S T).trans (add_le_add hS hT))
    (inv_pos.mpr hG1).le).trans_eq hcomb

/-- Global `ContDiff ℝ 2` corollary of `MeasureTheory.abs_caputoDeriv_sub_caputoL1_le`. -/
theorem abs_caputoDeriv_sub_caputoL1_le_of_contDiff {α a dt M₂ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiff ℝ 2 f)
    (hM₂ : ∀ ζ ∈ Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt), |deriv (deriv f) ζ| ≤ M₂) :
    |caputoDeriv α a f (a + ((k + 1 : ℕ) : ℝ) * dt) - caputoL1 α a dt f k| ≤
      ((Real.Gamma (2 - α))⁻¹ + (8 * Real.Gamma (1 - α))⁻¹) * M₂ * dt ^ (2 - α) :=
  abs_caputoDeriv_sub_caputoL1_le hα0 hα1 hdt hf.contDiffOn hM₂

/-- **Sharp integration-by-parts Lin–Xu truncation error bound**: using integration by parts on
both the terminal cell and the history cells yields
$|({}^C D_{a^+}^\alpha f)(t_{k + 1}) - (\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} f)_{k + 1}|
\le \frac{1}{\Gamma(2 - \alpha)}\left(\frac{\alpha}{2(2 - \alpha)} + \frac{1 - \alpha}{8}\right)
M_2\,\Delta\eta^{2 - \alpha}$. -/
theorem abs_caputoDeriv_sub_caputoL1_le_sharp {α a dt M₂ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    (hM₂ : ∀ ζ ∈ Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt), |deriv (deriv f) ζ| ≤ M₂) :
    |caputoDeriv α a f (a + ((k + 1 : ℕ) : ℝ) * dt) - caputoL1 α a dt f k| ≤
      (Real.Gamma (2 - α))⁻¹ * (α / (2 * (2 - α)) + (1 - α) / 8) * M₂ * dt ^ (2 - α) := by
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne')]
  rw [caputoDeriv_sub_caputoL1_eq_sum hα1 hdt hf.of_succ, abs_mul,
    abs_of_pos (inv_pos.mpr hG1), Finset.sum_range_succ]
  set S : ℝ := ∑ j ∈ Finset.range k,
    ∫ ζ in Ioo (a + (j : ℝ) * dt) (a + ((j + 1 : ℕ) : ℝ) * dt),
      (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
        (deriv f ζ - (f (a + ((j + 1 : ℕ) : ℝ) * dt) - f (a + (j : ℝ) * dt)) / dt)
  set T : ℝ := ∫ ζ in Ioo (a + (k : ℝ) * dt) (a + ((k + 1 : ℕ) : ℝ) * dt),
    (a + ((k + 1 : ℕ) : ℝ) * dt - ζ) ^ (-α) *
      (deriv f ζ - (f (a + ((k + 1 : ℕ) : ℝ) * dt) - f (a + (k : ℝ) * dt)) / dt)
  have hS : |S| ≤ (M₂ / 8) * dt ^ (2 - α) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (history_cells_sum_le hα0 hα1 hdt hf hM₂)
  have hT : |T| ≤ (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α) :=
    terminal_cell_ibp_le hα0 hα1 hdt hf hM₂
  have hcomb :
      (Real.Gamma (1 - α))⁻¹ *
        ((M₂ / 8) * dt ^ (2 - α) + (α * M₂) / (2 * (1 - α) * (2 - α)) * dt ^ (2 - α)) =
        (Real.Gamma (2 - α))⁻¹ * (α / (2 * (2 - α)) + (1 - α) / 8) * M₂ * dt ^ (2 - α) := by
    rw [hG2]; have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have h2α : (2 : ℝ) - α ≠ 0 := by linarith
    field_simp [hG1.ne', h1α, h2α]; ring
  exact (mul_le_mul_of_nonneg_left ((abs_add_le S T).trans (add_le_add hS hT))
    (inv_pos.mpr hG1).le).trans_eq hcomb

/-- **Classic uniform Lin–Xu truncation error bound**:
$|({}^C D_{a^+}^\alpha f)(t_{k + 1}) - (\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} f)_{k + 1}|
\le \frac{M_2}{\Gamma(2 - \alpha)} \Delta\eta^{2 - \alpha}$. -/
theorem abs_caputoDeriv_sub_caputoL1_le_linXu {α a dt M₂ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (hf : ContDiffOn ℝ 2 f (Icc a (a + ((k + 1 : ℕ) : ℝ) * dt)))
    (hM₂ : ∀ ζ ∈ Ioo a (a + ((k + 1 : ℕ) : ℝ) * dt), |deriv (deriv f) ζ| ≤ M₂) :
    |caputoDeriv α a f (a + ((k + 1 : ℕ) : ℝ) * dt) - caputoL1 α a dt f k| ≤
      (Real.Gamma (2 - α))⁻¹ * M₂ * dt ^ (2 - α) := by
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ (a + dt / 2) ⟨by linarith, by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith⟩)
  have hsharp := abs_caputoDeriv_sub_caputoL1_le_sharp hα0 hα1 hdt hf hM₂
  have hconst : α / (2 * (2 - α)) + (1 - α) / 8 ≤ 1 := by
    have h2α : 0 < 2 - α := by linarith
    rw [div_add_div _ _ (by positivity) (by norm_num), div_le_one (by positivity)]; nlinarith
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpow_nn : 0 ≤ dt ^ (2 - α) := Real.rpow_nonneg hdt.le _
  refine hsharp.trans ?_
  calc (Real.Gamma (2 - α))⁻¹ * (α / (2 * (2 - α)) + (1 - α) / 8) * M₂ * dt ^ (2 - α)
      ≤ (Real.Gamma (2 - α))⁻¹ * 1 * M₂ * dt ^ (2 - α) := by gcongr
    _ = (Real.Gamma (2 - α))⁻¹ * M₂ * dt ^ (2 - α) := by ring

/-! ### 5. Quadratic Truncation Witness -/

/-- Exact Caputo derivative of $t \mapsto t^2$ anchored at $0$: for $\alpha < 1$ and
$\Delta\eta > 0$,
$({}^C D_{0^+}^\alpha (t \mapsto t^2))(\Delta\eta) =
\frac{2}{\Gamma(3 - \alpha)} \Delta\eta^{2 - \alpha}$. -/
theorem caputoDeriv_sq_zero {α dt : ℝ} (hα1 : α < 1) (hdt : 0 < dt) :
    caputoDeriv α 0 (fun t : ℝ ↦ t ^ 2) dt = 2 / Real.Gamma (3 - α) * dt ^ (2 - α) := by
  have hpow := caputoDeriv_sub_rpow (α := α) (β := 2) (a := 0) (x := dt) hα1 (by norm_num) hdt
  have hcongr : (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) = fun t : ℝ ↦ t ^ 2 := by ext t; simp
  rw [hcongr] at hpow
  simpa [show (2 : ℝ) + 1 = 3 by ring, show (2 : ℝ) + 1 - α = 3 - α by ring,
    Real.Gamma_nat_eq_factorial 2] using hpow

/-- Exact discrete $L1$ evaluation of $t \mapsto t^2$ anchored at $0$ at step $k = 0$:
$(\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} (t \mapsto t^2))_1 =
\frac{1}{\Gamma(2 - \alpha)} \Delta\eta^{2 - \alpha}$. -/
theorem caputoL1_sq_zero {α dt : ℝ} (hα1 : α < 1) (hdt : 0 < dt) :
    caputoL1 α 0 dt (fun t : ℝ ↦ t ^ 2) 0 = (Real.Gamma (2 - α))⁻¹ * dt ^ (2 - α) := by
  rw [caputoL1_def, caputoL1Seq_def, caputoL1DiffSum_zero hα1]
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, smul_eq_mul]
  rw [← Real.rpow_natCast dt 2]
  calc dt ^ (-α) / Real.Gamma (2 - α) * dt ^ ((2 : ℕ) : ℝ)
      = (Real.Gamma (2 - α))⁻¹ * (dt ^ (-α) * dt ^ (2 : ℝ)) := by norm_num; ring
    _ = (Real.Gamma (2 - α))⁻¹ * dt ^ (2 - α) := by rw [← Real.rpow_add hdt]; congr 2; ring

/-- **Quadratic truncation witness**: for $\alpha < 1$ and $\Delta\eta > 0$,
$({}^C D_{0^+}^\alpha (t \mapsto t^2))(\Delta\eta) -
(\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} (t \mapsto t^2))_1 =
\frac{\alpha}{(2 - \alpha)\Gamma(2 - \alpha)} \Delta\eta^{2 - \alpha}$. -/
theorem caputoDeriv_sub_caputoL1_sq_zero {α dt : ℝ} (hα1 : α < 1) (hdt : 0 < dt) :
    caputoDeriv α 0 (fun t : ℝ ↦ t ^ 2) dt - caputoL1 α 0 dt (fun t : ℝ ↦ t ^ 2) 0 =
      α / ((2 - α) * Real.Gamma (2 - α)) * dt ^ (2 - α) := by
  rw [caputoDeriv_sq_zero hα1 hdt, caputoL1_sq_zero hα1 hdt]
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have h2α : (2 : ℝ) - α ≠ 0 := by linarith
  rw [hG3]; field_simp [hG2.ne', h2α]; ring

/-- Strict positivity of the quadratic truncation error at step $k = 0$: for $\alpha \in (0, 1)$
and $\Delta\eta > 0$,
$0 < ({}^C D_{0^+}^\alpha (t \mapsto t^2))(\Delta\eta) -
(\mathcal{D}_{\mathrm{L1}}^{\alpha, \Delta\eta} (t \mapsto t^2))_1$. -/
theorem caputoDeriv_sub_caputoL1_sq_zero_pos {α dt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt) :
    0 < caputoDeriv α 0 (fun t : ℝ ↦ t ^ 2) dt - caputoL1 α 0 dt (fun t : ℝ ↦ t ^ 2) 0 := by
  rw [caputoDeriv_sub_caputoL1_sq_zero hα1 hdt]
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h2α : 0 < 2 - α := by linarith
  have hpow : 0 < dt ^ (2 - α) := Real.rpow_pos_of_pos hdt _
  positivity

end MeasureTheory
