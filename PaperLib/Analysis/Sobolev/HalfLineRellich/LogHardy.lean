module

public import PaperLib.Analysis.Sobolev.HalfLineRellich.Hardy
public import PaperLib.Analysis.SpecialFunctions.IteratedLog

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Logarithmic Hardy Equalities on Bounded Intervals

This module develops the iterated-logarithm reciprocal weights
$w_k(\eta, r) = \bigl(\prod_{j=1}^k \log^{(j)}(\eta / r)\bigr)^{-1}$, their partial sums
$S_N(\eta, r)$ and square sums $Q_N(\eta, r)$, the Riccati-type differential identity
$S_N'(\eta, r) = (S_N(\eta, r)^2 + Q_N(\eta, r)) / (2 r)$ on $(0, R)$ when
$\eta \ge \exp^{(N)}(0)\,R$, and the exact weighted logarithmic Hardy remainder equality and
inequality for $C^1$ compactly supported functions and test functions on $(0, R)$.

## Main definitions

- `PaperLib.MeasureTheory.iteratedLogRecipProd`, `PaperLib.MeasureTheory.iteratedLogRecipSum`,
  `PaperLib.MeasureTheory.iteratedLogRecipSqSum`, `PaperLib.MeasureTheory.iteratedLogHardyFactor`.

## Main results

- `PaperLib.MeasureTheory.exists_pos_Ioo_subset_of_tsupport_subset_Ioo`,
  `PaperLib.MeasureTheory.hasDerivAt_iteratedLogRecipProd`,
  `PaperLib.MeasureTheory.hasDerivAt_iteratedLogRecipSum`.
- `PaperLib.MeasureTheory.weighted_iteratedLog_hardy_equality_Ioo`,
  `PaperLib.MeasureTheory.weighted_iteratedLog_hardy_Ioo`,
  `PaperLib.MeasureTheory.weighted_iteratedLog_hardy_equality_testFunction`,
  `PaperLib.MeasureTheory.weighted_iteratedLog_hardy_testFunction`.

## References

- M. del Pino, J. Dolbeault, S. Filippas, and A. Tertikas, *A logarithmic Hardy inequality*,
  J. Funct. Anal. **259** (2010), 2045--2072, DOI: 10.1016/j.jfa.2010.06.005.
- A. Tertikas and N. B. Zographopoulos, *Best constants in the Hardy--Rellich inequalities and
  related improvements*, Adv. Math. **209** (2007), 407--459, DOI: 10.1016/j.aim.2006.05.011.
- F. G. Avkhadiev, *Hardy--Rellich inequalities in domains of the Euclidean space*,
  J. Math. Anal. Appl. **442** (2016), 469--484, DOI: 10.1016/j.jmaa.2016.05.004.
- M. Ruzhansky and D. Suragan, *Hardy Inequalities on Homogeneous Groups*, Progress in
  Mathematics, vol. 327, Birkhäuser/Springer, Cham, 2019, DOI: 10.1007/978-3-030-02895-4.
* Fritz Gesztesy, Michael M. H. Pang, Jonathan Stanfill, *Logarithmic Refinements of a Power
  Weighted Hardy--Rellich-Type Inequality*, arXiv:2407.05212 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter _root_.MeasureTheory Set Topology
open scoped ContDiff ComplexConjugate Distributions

namespace PaperLib.MeasureTheory

section Definitions

/-- Reciprocal of the $k$-fold iterated-logarithm product evaluated at $\eta / r$:
`iteratedLogRecipProd k η r = (Real.iteratedLogProduct k (η / r))⁻¹`. -/
noncomputable def iteratedLogRecipProd (k : ℕ) (η r : ℝ) : ℝ :=
  (Real.iteratedLogProduct k (η / r))⁻¹

/-- Definitional expansion of `iteratedLogRecipProd`. -/
theorem iteratedLogRecipProd_def (k : ℕ) (η r : ℝ) :
    iteratedLogRecipProd k η r = (Real.iteratedLogProduct k (η / r))⁻¹ := by rfl

/-- Order-zero reciprocal iterated-logarithm product: `iteratedLogRecipProd 0 η r = 1`. -/
@[simp, grind =]
theorem iteratedLogRecipProd_zero (η r : ℝ) : iteratedLogRecipProd 0 η r = 1 := by
  rw [iteratedLogRecipProd_def, Real.iteratedLogProduct_zero, inv_one]

/-- Order-one reciprocal iterated-logarithm product:
`iteratedLogRecipProd 1 η r = (Real.log (η / r))⁻¹`. -/
@[simp, grind =]
theorem iteratedLogRecipProd_one (η r : ℝ) :
    iteratedLogRecipProd 1 η r = (Real.log (η / r))⁻¹ := by
  rw [iteratedLogRecipProd_def, Real.iteratedLogProduct_one]

/-- Recursive factorization `iteratedLogRecipProd (k + 1) η r =
iteratedLogRecipProd k η r * (Real.iteratedLog (k + 1) (η / r))⁻¹`. -/
@[grind =]
theorem iteratedLogRecipProd_succ (k : ℕ) (η r : ℝ) :
    iteratedLogRecipProd (k + 1) η r =
      iteratedLogRecipProd k η r * (Real.iteratedLog (k + 1) (η / r))⁻¹ := by
  rw [iteratedLogRecipProd_def, iteratedLogRecipProd_def, Real.iteratedLogProduct_succ, mul_inv]

/-- Product-of-reciprocals representation of `iteratedLogRecipProd`. -/
theorem iteratedLogRecipProd_eq_finset_prod (k : ℕ) (η r : ℝ) :
    iteratedLogRecipProd k η r =
      ∏ j ∈ Finset.Icc 1 k, (Real.iteratedLog j (η / r))⁻¹ := by
  rw [iteratedLogRecipProd_def, Real.iteratedLogProduct_def, Finset.prod_inv_distrib]

private lemma iteratedExp_lt_div_of_mem_Ioo {k N : ℕ} {R η r : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (hr : r ∈ Ioo 0 R) (hk : 1 ≤ k) (hkN : k ≤ N) :
    Real.iteratedExp k 0 < η / r := by
  have hpos_exp : 0 < Real.iteratedExp k 0 := Real.iteratedExp_pos hk 0
  have hle_exp : Real.iteratedExp k 0 ≤ Real.iteratedExp N 0 := Real.iteratedExp_le_of_le hkN 0
  have hlt_mul : Real.iteratedExp k 0 * r < Real.iteratedExp k 0 * R :=
    mul_lt_mul_of_pos_left hr.2 hpos_exp
  have hle_mul : Real.iteratedExp k 0 * R ≤ η :=
    (mul_le_mul_of_nonneg_right hle_exp hR.le).trans hη
  exact (lt_div_iff₀ hr.1).mpr (hlt_mul.trans_le hle_mul)

/-- Positivity of `iteratedLogRecipProd k η r` whenever `0 < R`,
`Real.iteratedExp N 0 * R ≤ η`, `r ∈ Ioo 0 R`, and `k ≤ N`. -/
theorem iteratedLogRecipProd_pos {k N : ℕ} {R η r : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (hr : r ∈ Ioo 0 R) (hkN : k ≤ N) :
    0 < iteratedLogRecipProd k η r := by
  cases k with
  | zero =>
    rw [iteratedLogRecipProd_zero]
    exact zero_lt_one
  | succ m =>
    rw [iteratedLogRecipProd_def, inv_pos]
    exact Real.iteratedLogProduct_pos (m + 1)
      (iteratedExp_lt_div_of_mem_Ioo hR hη hr (Nat.succ_pos m) hkN)

/-- Partial sum of reciprocal iterated-logarithm products:
`iteratedLogRecipSum N η r = ∑ k ∈ Finset.Icc 1 N, iteratedLogRecipProd k η r`. -/
noncomputable def iteratedLogRecipSum (N : ℕ) (η r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, iteratedLogRecipProd k η r

/-- Definitional expansion of `iteratedLogRecipSum`. -/
theorem iteratedLogRecipSum_def (N : ℕ) (η r : ℝ) :
    iteratedLogRecipSum N η r = ∑ k ∈ Finset.Icc 1 N, iteratedLogRecipProd k η r := by rfl

/-- Base case `iteratedLogRecipSum 0 η r = 0`. -/
@[simp, grind =]
theorem iteratedLogRecipSum_zero (η r : ℝ) : iteratedLogRecipSum 0 η r = 0 := by
  simp [iteratedLogRecipSum_def]

/-- Recursive step `iteratedLogRecipSum (N + 1) η r =
iteratedLogRecipSum N η r + iteratedLogRecipProd (N + 1) η r`. -/
@[grind =]
theorem iteratedLogRecipSum_succ (N : ℕ) (η r : ℝ) :
    iteratedLogRecipSum (N + 1) η r =
      iteratedLogRecipSum N η r + iteratedLogRecipProd (N + 1) η r := by
  rw [iteratedLogRecipSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos N), iteratedLogRecipSum_def]

/-- Nonnegativity of `iteratedLogRecipSum N η r` whenever `0 < R`,
`Real.iteratedExp N 0 * R ≤ η`, and `r ∈ Ioo 0 R`. -/
theorem iteratedLogRecipSum_nonneg {N : ℕ} {R η r : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (hr : r ∈ Ioo 0 R) :
    0 ≤ iteratedLogRecipSum N η r := by
  rw [iteratedLogRecipSum_def]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact (iteratedLogRecipProd_pos hR hη hr hk.2).le

/-- Sum of squares of reciprocal iterated-logarithm products:
`iteratedLogRecipSqSum N η r = ∑ k ∈ Finset.Icc 1 N, iteratedLogRecipProd k η r ^ 2`. -/
noncomputable def iteratedLogRecipSqSum (N : ℕ) (η r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, iteratedLogRecipProd k η r ^ 2

/-- Definitional expansion of `iteratedLogRecipSqSum`. -/
theorem iteratedLogRecipSqSum_def (N : ℕ) (η r : ℝ) :
    iteratedLogRecipSqSum N η r = ∑ k ∈ Finset.Icc 1 N, iteratedLogRecipProd k η r ^ 2 := by rfl

/-- Base case `iteratedLogRecipSqSum 0 η r = 0`. -/
@[simp, grind =]
theorem iteratedLogRecipSqSum_zero (η r : ℝ) : iteratedLogRecipSqSum 0 η r = 0 := by
  simp [iteratedLogRecipSqSum_def]

/-- Recursive step `iteratedLogRecipSqSum (N + 1) η r =
iteratedLogRecipSqSum N η r + iteratedLogRecipProd (N + 1) η r ^ 2`. -/
@[grind =]
theorem iteratedLogRecipSqSum_succ (N : ℕ) (η r : ℝ) :
    iteratedLogRecipSqSum (N + 1) η r =
      iteratedLogRecipSqSum N η r + iteratedLogRecipProd (N + 1) η r ^ 2 := by
  rw [iteratedLogRecipSqSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos N),
    iteratedLogRecipSqSum_def]

/-- Unconditional nonnegativity `0 ≤ iteratedLogRecipSqSum N η r`. -/
theorem iteratedLogRecipSqSum_nonneg (N : ℕ) (η r : ℝ) :
    0 ≤ iteratedLogRecipSqSum N η r := by
  rw [iteratedLogRecipSqSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expansion of `iteratedLogRecipSqSum` as
$\sum_{k=1}^N \prod_{j=1}^k (\log^{(j)}(\eta / r))^{-2}$. -/
theorem iteratedLogRecipSqSum_eq_sum_prod (N : ℕ) (η r : ℝ) :
    iteratedLogRecipSqSum N η r =
      ∑ k ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k, (Real.iteratedLog j (η / r))⁻¹ ^ 2 := by
  rw [iteratedLogRecipSqSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedLogRecipProd_eq_finset_prod, Finset.prod_pow]

/-- First-order logarithmic Hardy factorization operator on $(0, R)$:
$T_{N,\alpha,\eta} f(r) = r^{\alpha / 2} f'(r) +
\frac{\alpha - 1 + S_N(\eta, r)}{2} r^{(\alpha - 2) / 2} f(r)$. -/
noncomputable def iteratedLogHardyFactor {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (α η : ℝ)
    (f : ℝ → 𝕜) (r : ℝ) : 𝕜 :=
  (r ^ (α / 2)) • deriv f r +
    (((α - 1 + iteratedLogRecipSum N η r) / 2) * r ^ ((α - 2) / 2)) • f r

/-- Definitional expansion of `iteratedLogHardyFactor` as a function. -/
theorem iteratedLogHardyFactor_def {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (α η : ℝ)
    (f : ℝ → 𝕜) :
    iteratedLogHardyFactor N α η f = fun r ↦
      (r ^ (α / 2)) • deriv f r +
        (((α - 1 + iteratedLogRecipSum N η r) / 2) * r ^ ((α - 2) / 2)) • f r := by rfl

/-- Pointwise evaluation of `iteratedLogHardyFactor`. -/
@[simp]
theorem iteratedLogHardyFactor_apply {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (α η : ℝ)
    (f : ℝ → 𝕜) (r : ℝ) :
    iteratedLogHardyFactor N α η f r =
      (r ^ (α / 2)) • deriv f r +
        (((α - 1 + iteratedLogRecipSum N η r) / 2) * r ^ ((α - 2) / 2)) • f r := by rfl

end Definitions

section CalculusAndSupport

/-- Any map `f : ℝ → E` with compact support contained in `(0, R)` (for `0 < R`) has
topological support contained in a strictly smaller compactly embedded open subinterval
`(a, b) ⊆ (0, R)`. -/
theorem exists_pos_Ioo_subset_of_tsupport_subset_Ioo {E : Type*} [Zero E] {R : ℝ} (hR : 0 < R)
    {f : ℝ → E} (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioo (0 : ℝ) R) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < R ∧ tsupport f ⊆ Ioo a b := by
  rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
  · refine ⟨R / 3, 2 * R / 3, by linarith, by linarith, by linarith, ?_⟩
    simp [hemp]
  · obtain ⟨m, hm_mem, hm_le⟩ := hsupp.exists_isLeast hne
    obtain ⟨M, hM_mem, hM_ge⟩ := hsupp.exists_isGreatest hne
    have hm_mem' : m ∈ Ioo (0 : ℝ) R := ht hm_mem
    have hM_mem' : M ∈ Ioo (0 : ℝ) R := ht hM_mem
    have hmM : m ≤ M := hm_le hM_mem
    refine ⟨m / 2, (M + R) / 2, half_pos hm_mem'.1,
      by linarith [hm_mem'.1, hM_mem'.2], by linarith [hM_mem'.2], fun r hr ↦ ?_⟩
    exact ⟨by linarith [hm_le hr, hm_mem'.1], by linarith [hM_ge hr, hM_mem'.2]⟩

private lemma setIntegral_Ioo_eq_intervalIntegral_of_outside_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R)
    (hzero : ∀ r, r ∉ Ioo a b → ψ r = 0) :
    ∫ r in Ioo (0 : ℝ) R, ψ r = ∫ r in a..b, ψ r := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (fun r (hr : r ∈ Ioc a b) ↦ ⟨lt_trans ha hr.1, lt_of_le_of_lt hr.2 hbR⟩)
    fun r (hr : r ∈ Ioo 0 R \ Ioc a b) ↦ hzero r fun hmem ↦ hr.2 ⟨hmem.1, hmem.2.le⟩

private lemma integrableOn_Ioo_of_continuousOn_Icc_of_outside_Ioo {E : Type*} [NormedAddCommGroup E]
    {ψ : ℝ → E} {a b R : ℝ} (hcont : ContinuousOn ψ (Icc a b))
    (hψ0 : ∀ r, r ∉ Ioo a b → ψ r = 0) :
    IntegrableOn ψ (Ioo (0 : ℝ) R) :=
  ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioo fun r (hr : r ∈ Ioo 0 R \ Ioc a b) ↦
      hψ0 r fun hmem ↦ hr.2 ⟨hmem.1, hmem.2.le⟩

private lemma setIntegral_Ioo_eq_zero_of_hasDerivAt_of_outside_Ioo {Φ ψ : ℝ → ℝ} {a b R : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbR : b < R) (hΦa : Φ a = 0) (hΦb : Φ b = 0)
    (hψ0 : ∀ r, r ∉ Ioo a b → ψ r = 0) (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ r ∈ Icc a b, HasDerivAt Φ (ψ r) r) :
    ∫ r in Ioo (0 : ℝ) R, ψ r = 0 := by
  rw [setIntegral_Ioo_eq_intervalIntegral_of_outside_Ioo ha hab hbR hψ0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ hderiv r ⟨hr.1.le, hr.2.le⟩)
      (hcont.intervalIntegrable_of_Icc hab),
    hΦb, hΦa, sub_self]

private lemma continuousOn_rpow_Icc_of_pos {a b : ℝ} (ha : 0 < a) (γ : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ γ) (Icc a b) :=
  ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc a b) ↦
    Or.inl (lt_of_lt_of_le ha hr.1).ne'

/-- Derivative of `iteratedLogRecipProd k η` at any `r ∈ (0, R)` when
`Real.iteratedExp N 0 * R ≤ η` and `k ≤ N`:
$\frac{d}{dr} w_k(\eta, r) = \frac{w_k(\eta, r) S_k(\eta, r)}{r}$. -/
theorem hasDerivAt_iteratedLogRecipProd {k N : ℕ} {R η r : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (hr : r ∈ Ioo 0 R) (hkN : k ≤ N) :
    HasDerivAt (iteratedLogRecipProd k η)
      (iteratedLogRecipProd k η r * iteratedLogRecipSum k η r / r) r := by
  induction k with
  | zero =>
    have hfun : iteratedLogRecipProd 0 η = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ iteratedLogRecipProd_zero η _
    rw [hfun]
    simpa using hasDerivAt_const r (1 : ℝ)
  | succ m ih =>
    have hmN : m ≤ N := Nat.le_of_succ_le hkN
    have ihm := ih hmN
    have h1N : 1 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos m) hkN)
    have hη_pos : 0 < η :=
      lt_of_lt_of_le (mul_pos (Real.iteratedExp_pos h1N 0) hR) hη
    have hdiv_gt : Real.iteratedExp (m + 1) 0 < η / r :=
      iteratedExp_lt_div_of_mem_Ioo hR hη hr (Nat.succ_pos m) hkN
    have hdiv_m_gt : Real.iteratedExp m 0 < η / r :=
      (Real.iteratedExp_lt_iteratedExp_succ m 0).trans hdiv_gt
    have hlog_pos : 0 < Real.iteratedLog (m + 1) (η / r) :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hdiv_gt
    have hd_log := Real.hasDerivAt_iteratedLog m hdiv_m_gt
    rw [Real.prod_range_inv_iteratedLog_eq] at hd_log
    have hd_arg : HasDerivAt (fun t : ℝ ↦ η / t) (-(η / r ^ 2)) r := by
      simpa [mul_zero, zero_sub, mul_one, neg_div] using
        (hasDerivAt_const r η).fun_div (hasDerivAt_id r) hr.1.ne'
    have hd_comp : HasDerivAt (fun t : ℝ ↦ Real.iteratedLog (m + 1) (η / t))
        ((η / r * Real.iteratedLogProduct m (η / r))⁻¹ * -(η / r ^ 2)) r :=
      hd_log.comp r hd_arg
    have hd_inv_log : HasDerivAt (fun t ↦ (Real.iteratedLog (m + 1) (η / t))⁻¹)
        (iteratedLogRecipProd m η r / (r * Real.iteratedLog (m + 1) (η / r) ^ 2)) r := by
      convert hd_comp.fun_inv hlog_pos.ne' using 1
      have hη_ne : η ≠ 0 := hη_pos.ne'
      have hr_ne : r ≠ 0 := hr.1.ne'
      have hlog_ne : Real.iteratedLog (m + 1) (η / r) ≠ 0 := hlog_pos.ne'
      rw [iteratedLogRecipProd_def]
      field_simp [hη_ne, hr_ne, hlog_ne]
    have hprod_fn : iteratedLogRecipProd (m + 1) η =
        fun t ↦ iteratedLogRecipProd m η t * (Real.iteratedLog (m + 1) (η / t))⁻¹ :=
      funext fun t ↦ iteratedLogRecipProd_succ m η t
    rw [hprod_fn]
    convert ihm.fun_mul hd_inv_log using 1
    rw [← hprod_fn, iteratedLogRecipProd_succ, iteratedLogRecipSum_succ, iteratedLogRecipProd_succ]
    have hlog_ne : Real.iteratedLog (m + 1) (η / r) ≠ 0 := hlog_pos.ne'
    have hr_ne : r ≠ 0 := hr.1.ne'
    field_simp [hlog_ne, hr_ne]

private lemma sum_Icc_mul_sum_Icc_eq (w : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, w k * (∑ j ∈ Finset.Icc 1 k, w j) =
      ((∑ k ∈ Finset.Icc 1 N, w k) ^ 2 + ∑ k ∈ Finset.Icc 1 N, w k ^ 2) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep (f : ℕ → ℝ) :
        ∑ k ∈ Finset.Icc 1 (N + 1), f k = (∑ k ∈ Finset.Icc 1 N, f k) + f (N + 1) :=
      Finset.sum_Icc_succ_top (Nat.succ_pos N) f
    rw [hstep, ih, hstep, hstep]
    ring

/-- Riccati-type derivative identity for `iteratedLogRecipSum N η` at any `r ∈ (0, R)` when
`Real.iteratedExp N 0 * R ≤ η`:
$S_N'(\eta, r) = \frac{S_N(\eta, r)^2 + Q_N(\eta, r)}{2 r}$. -/
theorem hasDerivAt_iteratedLogRecipSum {N : ℕ} {R η r : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (iteratedLogRecipSum N η)
      ((iteratedLogRecipSum N η r ^ 2 + iteratedLogRecipSqSum N η r) / (2 * r)) r := by
  have hfun : iteratedLogRecipSum N η =
      fun t ↦ ∑ k ∈ Finset.Icc 1 N, iteratedLogRecipProd k η t :=
    funext fun t ↦ iteratedLogRecipSum_def N η t
  rw [hfun]
  have hd_sum := HasDerivAt.fun_sum fun k (hk : k ∈ Finset.Icc 1 N) ↦
    hasDerivAt_iteratedLogRecipProd hR hη hr (Finset.mem_Icc.mp hk).2
  convert hd_sum using 1
  have halg := sum_Icc_mul_sum_Icc_eq (fun k ↦ iteratedLogRecipProd k η r) N
  simp only [iteratedLogRecipSum_def, iteratedLogRecipSqSum_def, ← Finset.sum_div]
  rw [halg]
  ring

/-- Continuity of `iteratedLogRecipProd k η` on `(0, R)` when `0 < R`,
`Real.iteratedExp N 0 * R ≤ η`, and `k ≤ N`. -/
theorem continuousOn_iteratedLogRecipProd {k N : ℕ} {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (hkN : k ≤ N) :
    ContinuousOn (iteratedLogRecipProd k η) (Ioo 0 R) :=
  fun _ hr ↦ (hasDerivAt_iteratedLogRecipProd hR hη hr hkN).continuousAt.continuousWithinAt

/-- Continuity of `iteratedLogRecipSum N η` on `(0, R)` when `0 < R` and
`Real.iteratedExp N 0 * R ≤ η`. -/
theorem continuousOn_iteratedLogRecipSum {N : ℕ} {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) :
    ContinuousOn (iteratedLogRecipSum N η) (Ioo 0 R) :=
  fun _ hr ↦ (hasDerivAt_iteratedLogRecipSum hR hη hr).continuousAt.continuousWithinAt

private lemma continuousOn_sum_Icc {n : ℕ} {g : ℕ → ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ k ∈ Finset.Icc 1 n, ContinuousOn (g k) s) :
    ContinuousOn (fun r ↦ ∑ k ∈ Finset.Icc 1 n, g k r) s := by
  induction n with
  | zero => simpa using continuousOn_const
  | succ n ih =>
    have hfun : (fun r ↦ ∑ k ∈ Finset.Icc 1 (n + 1), g k r) =
        fun r ↦ (∑ k ∈ Finset.Icc 1 n, g k r) + g (n + 1) r :=
      funext fun r ↦ Finset.sum_Icc_succ_top (Nat.succ_pos n) (g · r)
    rw [hfun]
    refine (ih fun k hk ↦ hg k (Finset.Icc_subset_Icc_right (Nat.le_succ n) hk)).add ?_
    exact hg (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

/-- Continuity of `iteratedLogRecipSqSum N η` on `(0, R)` when `0 < R` and
`Real.iteratedExp N 0 * R ≤ η`. -/
theorem continuousOn_iteratedLogRecipSqSum {N : ℕ} {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) :
    ContinuousOn (iteratedLogRecipSqSum N η) (Ioo 0 R) := by
  have hfun : iteratedLogRecipSqSum N η =
      fun r ↦ ∑ k ∈ Finset.Icc 1 N, iteratedLogRecipProd k η r ^ 2 :=
    funext fun r ↦ iteratedLogRecipSqSum_def N η r
  rw [hfun]
  exact continuousOn_sum_Icc fun k hk ↦
    (continuousOn_iteratedLogRecipProd hR hη (Finset.mem_Icc.mp hk).2).pow 2

end CalculusAndSupport

section LogHardyInequalities

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Weighted logarithmic Hardy remainder equality on $(0, R)$: for $R > 0$, $\alpha \in \mathbb{R}$,
$N \in \mathbb{N}$, $\eta \ge \exp^{(N)}(0)\,R$, and any $C^1$ function
$f \colon \mathbb{R} \to \mathbb{K}$ with compact support contained in $(0, R)$, all four integrands
are integrable on $(0, R)$ and
$\int_0^R \|T_{N,\alpha,\eta} f(r)\|^2\,d r =
\int_0^R r^{\alpha}\|f'(r)\|^2\,d r -
\frac{(1 - \alpha)^2}{4}\int_0^R r^{\alpha - 2}\|f(r)\|^2\,d r -
\frac{1}{4}\int_0^R r^{\alpha - 2} Q_N(\eta, r)\|f(r)\|^2\,d r$. -/
theorem weighted_iteratedLog_hardy_equality_Ioo (N : ℕ) (α : ℝ) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) {f : ℝ → 𝕜} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioo (0 : ℝ) R) :
    IntegrableOn (fun r ↦ ‖iteratedLogHardyFactor N α η f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ α * ‖deriv f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ (α - 2) * ‖f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) (Ioo 0 R) ∧
    ∫ r in Ioo (0 : ℝ) R, ‖iteratedLogHardyFactor N α η f r‖ ^ 2 =
      (∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2) -
        ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) -
        (1 / 4) *
          (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) := by
  obtain ⟨a, b, ha, hab, hbR, hts⟩ := exists_pos_Ioo_subset_of_tsupport_subset_Ioo hR hsupp ht
  have hIcc : Icc a b ⊆ Ioo 0 R :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha hr.1, lt_of_le_of_lt hr.2 hbR⟩
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 :=
    fun r hr ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hts hm)
  have hdf0 : ∀ r, r ∉ Ioo a b → deriv f r = 0 := fun r hr ↦ by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hr (hts hm)).deriv_eq
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hc_S : ContinuousOn (iteratedLogRecipSum N η) (Icc a b) :=
    (continuousOn_iteratedLogRecipSum hR hη).mono hIcc
  have hc_Q : ContinuousOn (iteratedLogRecipSqSum N η) (Icc a b) :=
    (continuousOn_iteratedLogRecipSqSum hR hη).mono hIcc
  have hc_T : ContinuousOn (fun r ↦ ‖iteratedLogHardyFactor N α η f r‖ ^ 2) (Icc a b) := by
    have hc_fac : ContinuousOn (iteratedLogHardyFactor N α η f) (Icc a b) := by
      have hfn : iteratedLogHardyFactor N α η f = fun r ↦
          (r ^ (α / 2)) • deriv f r +
            (((α - 1 + iteratedLogRecipSum N η r) / 2) * r ^ ((α - 2) / 2)) • f r :=
        iteratedLogHardyFactor_def N α η f
      rw [hfn]
      exact ((continuousOn_rpow_Icc_of_pos ha (α / 2)).smul hcont_df.continuousOn).add
        ((((continuousOn_const.add hc_S).div_const 2).mul
          (continuousOn_rpow_Icc_of_pos ha ((α - 2) / 2))).smul hcont_f.continuousOn)
    exact hc_fac.norm.pow 2
  have hc_df : ContinuousOn (fun r ↦ r ^ α * ‖deriv f r‖ ^ 2) (Icc a b) :=
    (continuousOn_rpow_Icc_of_pos ha α).mul (hcont_df.norm.pow 2).continuousOn
  have hc_f : ContinuousOn (fun r ↦ r ^ (α - 2) * ‖f r‖ ^ 2) (Icc a b) :=
    (continuousOn_rpow_Icc_of_pos ha (α - 2)).mul (hcont_f.norm.pow 2).continuousOn
  have hc_Qf :
      ContinuousOn (fun r ↦ r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) (Icc a b) :=
    ((continuousOn_rpow_Icc_of_pos ha (α - 2)).mul hc_Q).mul (hcont_f.norm.pow 2).continuousOn
  have hi_T : IntegrableOn (fun r ↦ ‖iteratedLogHardyFactor N α η f r‖ ^ 2) (Ioo 0 R) :=
    integrableOn_Ioo_of_continuousOn_Icc_of_outside_Ioo hc_T fun r hr ↦ by
      simp [iteratedLogHardyFactor_apply, hf0 r hr, hdf0 r hr]
  have hi_df : IntegrableOn (fun r ↦ r ^ α * ‖deriv f r‖ ^ 2) (Ioo 0 R) :=
    integrableOn_Ioo_of_continuousOn_Icc_of_outside_Ioo hc_df fun r hr ↦ by simp [hdf0 r hr]
  have hi_f : IntegrableOn (fun r ↦ r ^ (α - 2) * ‖f r‖ ^ 2) (Ioo 0 R) :=
    integrableOn_Ioo_of_continuousOn_Icc_of_outside_Ioo hc_f fun r hr ↦ by simp [hf0 r hr]
  have hi_Qf :
      IntegrableOn (fun r ↦ r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) (Ioo 0 R) :=
    integrableOn_Ioo_of_continuousOn_Icc_of_outside_Ioo hc_Qf fun r hr ↦ by simp [hf0 r hr]
  refine ⟨hi_T, hi_df, hi_f, hi_Qf, ?_⟩
  let Φ : ℝ → ℝ := fun r ↦ ((α - 1 + iteratedLogRecipSum N η r) / 2) * r ^ (α - 1) * ‖f r‖ ^ 2
  let ψ : ℝ → ℝ := fun r ↦
    ‖iteratedLogHardyFactor N α η f r‖ ^ 2 -
      (r ^ α * ‖deriv f r‖ ^ 2 - ((1 - α) ^ 2 / 4) * (r ^ (α - 2) * ‖f r‖ ^ 2) -
        (1 / 4) * (r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2))
  have hc_ψ : ContinuousOn ψ (Icc a b) :=
    hc_T.sub ((hc_df.sub (continuousOn_const.mul hc_f)).sub (continuousOn_const.mul hc_Qf))
  have hderiv : ∀ r ∈ Icc a b, HasDerivAt Φ (ψ r) r := by
    intro r hr
    have hr_Ioo : r ∈ Ioo 0 R := hIcc hr
    have hr_pos : 0 < r := hr_Ioo.1
    have hd_S := hasDerivAt_iteratedLogRecipSum hR hη hr_Ioo
    have hd_c : HasDerivAt (fun t ↦ (α - 1 + iteratedLogRecipSum N η t) / 2)
        ((iteratedLogRecipSum N η r ^ 2 + iteratedLogRecipSqSum N η r) / (2 * r) / 2) r :=
      (hd_S.const_add (α - 1)).div_const 2
    have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (α - 1)) ((α - 1) * r ^ (α - 2)) r := by
      convert Real.hasDerivAt_rpow_const (x := r) (p := α - 1) (Or.inl hr_pos.ne') using 1
      rw [show α - 1 - 1 = α - 2 by ring]
    have hd_norm : HasDerivAt (fun t ↦ ‖f t‖ ^ 2)
        (2 * RCLike.re (conj (f r) * deriv f r)) r :=
      hasDerivAt_norm_sq_rclike ((hf.differentiable one_ne_zero r).hasDerivAt)
    have hd_Φ := (hd_c.fun_mul hd_pow).fun_mul hd_norm
    have hpow_aa : (r ^ (α / 2)) ^ 2 = r ^ α := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]
      norm_num
    have hpow_am : r ^ (α / 2) * r ^ ((α - 2) / 2) = r ^ (α - 1) := by
      rw [← Real.rpow_add hr_pos]
      congr 1; ring
    have hpow_mm : (r ^ ((α - 2) / 2)) ^ 2 = r ^ (α - 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]
      congr 1; ring
    have hpow_div : r ^ (α - 1) / r = r ^ (α - 2) := by
      calc
        r ^ (α - 1) / r = r ^ (α - 1) / r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (α - 1 - 1) := (Real.rpow_sub hr_pos (α - 1) 1).symm
        _ = r ^ (α - 2) := by congr 1; ring
    have hexp : ‖iteratedLogHardyFactor N α η f r‖ ^ 2 =
        r ^ α * ‖deriv f r‖ ^ 2 +
          (α - 1 + iteratedLogRecipSum N η r) * r ^ (α - 1) *
            RCLike.re (conj (f r) * deriv f r) +
          ((α - 1 + iteratedLogRecipSum N η r) / 2) ^ 2 * r ^ (α - 2) * ‖f r‖ ^ 2 := by
      rw [iteratedLogHardyFactor_apply]
      simp only [RCLike.norm_sq_eq_def, map_add, RCLike.smul_re, RCLike.smul_im, RCLike.mul_re,
        RCLike.conj_re, RCLike.conj_im]
      rw [← hpow_aa, ← hpow_am, ← hpow_mm]
      ring
    convert hd_Φ using 1
    dsimp only [ψ]
    rw [hexp]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hdiv_mul : (iteratedLogRecipSum N η r ^ 2 + iteratedLogRecipSqSum N η r) / (2 * r) / 2 *
        r ^ (α - 1) =
        (iteratedLogRecipSum N η r ^ 2 + iteratedLogRecipSqSum N η r) / 4 * r ^ (α - 2) := by
      rw [← hpow_div]
      field_simp [hr_ne]
      ring
    rw [hdiv_mul]
    ring
  have hftc := setIntegral_Ioo_eq_zero_of_hasDerivAt_of_outside_Ioo (Φ := Φ) (ψ := ψ)
    ha hab.le hbR
    (by simp [Φ, hf0 a (by simp)])
    (by simp [Φ, hf0 b (by simp)])
    (fun r hr ↦ by simp [ψ, iteratedLogHardyFactor_apply, hf0 r hr, hdf0 r hr])
    hc_ψ
    hderiv
  have hs1 := integral_sub hi_df (hi_f.const_mul ((1 - α) ^ 2 / 4))
  have hs2 := integral_sub (hi_df.sub (hi_f.const_mul ((1 - α) ^ 2 / 4)))
    (hi_Qf.const_mul (1 / 4))
  have hs3 := integral_sub hi_T
    ((hi_df.sub (hi_f.const_mul ((1 - α) ^ 2 / 4))).sub (hi_Qf.const_mul (1 / 4)))
  dsimp only [Pi.sub_apply] at hs1 hs2 hs3
  rw [integral_const_mul] at hs1
  rw [hs1, integral_const_mul] at hs2
  rw [hs2] at hs3
  change ∫ r in Ioo 0 R, ψ r = _ at hs3
  rw [hftc] at hs3
  linarith

/-- Weighted logarithmic Hardy inequality on $(0, R)$: for $R > 0$, $\alpha \in \mathbb{R}$,
$N \in \mathbb{N}$, $\eta \ge \exp^{(N)}(0)\,R$, and any $C^1$ function
$f \colon \mathbb{R} \to \mathbb{K}$ with compact support contained in $(0, R)$,
$\frac{(1 - \alpha)^2}{4}\int_0^R r^{\alpha - 2}\|f(r)\|^2\,d r +
\frac{1}{4}\int_0^R r^{\alpha - 2} Q_N(\eta, r)\|f(r)\|^2\,d r \le
\int_0^R r^{\alpha}\|f'(r)\|^2\,d r$. -/
theorem weighted_iteratedLog_hardy_Ioo (N : ℕ) (α : ℝ) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) {f : ℝ → 𝕜} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioo (0 : ℝ) R) :
    ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) +
      (1 / 4) *
        (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) ≤
      ∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2 := by
  have heq := (weighted_iteratedLog_hardy_equality_Ioo N α hR hη hf hsupp ht).2.2.2.2
  have hnonneg : 0 ≤ ∫ r in Ioo (0 : ℝ) R, ‖iteratedLogHardyFactor N α η f r‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  linarith

/-- Test-function specialization of `weighted_iteratedLog_hardy_equality_Ioo` on
`𝓓(⟨Ioo 0 R, isOpen_Ioo⟩, 𝕜)`. -/
theorem weighted_iteratedLog_hardy_equality_testFunction (N : ℕ) (α : ℝ) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (f : 𝓓(⟨Ioo (0 : ℝ) R, isOpen_Ioo⟩, 𝕜)) :
    IntegrableOn (fun r ↦ ‖iteratedLogHardyFactor N α η f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ α * ‖deriv f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ (α - 2) * ‖f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) (Ioo 0 R) ∧
    ∫ r in Ioo (0 : ℝ) R, ‖iteratedLogHardyFactor N α η f r‖ ^ 2 =
      (∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2) -
        ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) -
        (1 / 4) *
          (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) :=
  weighted_iteratedLog_hardy_equality_Ioo N α hR hη (f.contDiff.of_le (by simp))
    f.hasCompactSupport f.tsupport_subset

/-- Test-function specialization of `weighted_iteratedLog_hardy_Ioo` on
`𝓓(⟨Ioo 0 R, isOpen_Ioo⟩, 𝕜)`. -/
theorem weighted_iteratedLog_hardy_testFunction (N : ℕ) (α : ℝ) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (f : 𝓓(⟨Ioo (0 : ℝ) R, isOpen_Ioo⟩, 𝕜)) :
    ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) +
      (1 / 4) *
        (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) ≤
      ∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2 :=
  weighted_iteratedLog_hardy_Ioo N α hR hη (f.contDiff.of_le (by simp))
    f.hasCompactSupport f.tsupport_subset

end LogHardyInequalities

section Witnesses

/-- Non-vacuity witness for `weighted_iteratedLog_hardy_Ioo`: for every $N \ge 1$,
$\alpha \in \mathbb{R}$ (including the critical case $\alpha = 1$), $R > 0$, and
$\eta \ge \exp^{(N)}(0)\,R$, there exists a smooth compactly supported function on $(0, R)$ for
which the logarithmic remainder integral is strictly positive and satisfies the inequality. -/
private theorem exists_strict_pos_weighted_iteratedLog_hardy_Ioo {N : ℕ} (hN : 1 ≤ N) (α : ℝ)
    {R η : ℝ} (hR : 0 < R) (hη : Real.iteratedExp N 0 * R ≤ η) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo (0 : ℝ) R ∧
      0 < (1 / 4 : ℝ) *
        (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) ∧
      ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) +
        (1 / 4) *
          (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖f r‖ ^ 2) ≤
        ∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2 := by
  let b : ContDiffBump (R / 2) := ⟨R / 8, R / 4, by linarith, by linarith⟩
  have hb_smooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb_supp : tsupport (b : ℝ → ℝ) ⊆ Ioo (0 : ℝ) R := by
    rw [b.tsupport_eq]
    intro r hr
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    have hbounds := abs_le.mp hr
    dsimp only [b] at hbounds
    exact ⟨by linarith, by linarith⟩
  have hb_c1 : ContDiff ℝ 1 (b : ℝ → ℝ) := hb_smooth.of_le (by simp)
  have heq := weighted_iteratedLog_hardy_equality_Ioo N α hR hη hb_c1 b.hasCompactSupport hb_supp
  have hineq := weighted_iteratedLog_hardy_Ioo N α hR hη hb_c1 b.hasCompactSupport hb_supp
  refine ⟨b, hb_smooth, b.hasCompactSupport, hb_supp, ?_, hineq⟩
  refine mul_pos (by norm_num) ?_
  let ψ : ℝ → ℝ := fun r ↦ r ^ (α - 2) * iteratedLogRecipSqSum N η r * ‖(b : ℝ → ℝ) r‖ ^ 2
  have hae : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ ψ r :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.out.1.le _) (iteratedLogRecipSqSum_nonneg N η r))
        (sq_nonneg _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae hae heq.2.2.2.1).mpr ?_
  have hmid : R / 2 ∈ Ioo (0 : ℝ) R := ⟨by linarith, by linarith⟩
  have hQ_cont : ContinuousAt (iteratedLogRecipSqSum N η) (R / 2) :=
    (continuousOn_iteratedLogRecipSqSum hR hη).continuousAt (isOpen_Ioo.mem_nhds hmid)
  have hψ_cont : ContinuousAt ψ (R / 2) :=
    ((Real.continuousAt_rpow_const (R / 2) (α - 2) (Or.inl hmid.1.ne')).mul hQ_cont).mul
      (hb_smooth.continuous.norm.pow 2).continuousAt
  have hQ_pos : 0 < iteratedLogRecipSqSum N η (R / 2) := by
    have h1_pos : 0 < iteratedLogRecipProd 1 η (R / 2) ^ 2 :=
      pow_pos (iteratedLogRecipProd_pos hR hη hmid hN) 2
    have h1_le : iteratedLogRecipProd 1 η (R / 2) ^ 2 ≤ iteratedLogRecipSqSum N η (R / 2) := by
      rw [iteratedLogRecipSqSum_def]
      exact Finset.single_le_sum (f := fun k ↦ iteratedLogRecipProd k η (R / 2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    exact lt_of_lt_of_le h1_pos h1_le
  have hb_mid : (b : ℝ → ℝ) (R / 2) = 1 :=
    b.one_of_mem_closedBall (by dsimp only [b]; simp; linarith)
  have hψ_pos : 0 < ψ (R / 2) := by
    dsimp only [ψ]
    rw [hb_mid, norm_one, one_pow, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos hmid.1 _) hQ_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hψ_cont.eventually (Ioi_mem_nhds hψ_pos))
  set δ' := min δ (R / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
  have hsub : Metric.ball (R / 2) δ' ⊆ Function.support ψ ∩ Ioo (0 : ℝ) R := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    refine ⟨ne_of_gt (hball (lt_of_lt_of_le hr (min_le_left _ _))), ?_⟩
    have hbounds := abs_lt.mp (lt_of_lt_of_le hr (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (R / 2) hδ'_pos) (measure_mono hsub)

/-- Negative threshold boundary witness for `iteratedLogRecipProd`: for any $N \ge 1$ and $R > 0$,
at the boundary radius $r = R$ with threshold parameter $\eta = \exp^{(N)}(0)\,R$,
`iteratedLogRecipProd N (Real.iteratedExp N 0 * R) R = 0` (so positivity fails on $[0, R]$);
moreover, when $\eta < \exp^{(2)}(0)\,R$ (e.g. $R = 2$ and $\eta = e$), `iteratedLogRecipProd 2 η r`
becomes strictly negative at an interior point $r \in (0, R)$. -/
private theorem iteratedLogRecipProd_threshold_witness :
    (∀ {N : ℕ} {R : ℝ}, 1 ≤ N → 0 < R →
      iteratedLogRecipProd N (Real.iteratedExp N 0 * R) R = 0) ∧
    (∃ R η r : ℝ, 0 < R ∧ η < Real.iteratedExp 2 0 * R ∧ r ∈ Ioo (0 : ℝ) R ∧
      iteratedLogRecipProd 2 η r < 0) := by
  constructor
  · intro N R hN hR
    have hdiv : Real.iteratedExp N 0 * R / R = Real.iteratedExp N 0 :=
      mul_div_cancel_right₀ _ hR.ne'
    have hlog0 : Real.iteratedLog N (Real.iteratedExp N 0) = 0 :=
      Real.iteratedLog_iteratedExp N 0
    have hprod0 : Real.iteratedLogProduct N (Real.iteratedExp N 0) = 0 := by
      rw [Real.iteratedLogProduct_def]
      exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) hlog0
    rw [iteratedLogRecipProd_def, hdiv, hprod0, inv_zero]
  · refine ⟨2, Real.exp 1, Real.exp (1 / 2), zero_lt_two, ?_, ?_, ?_⟩
    · have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [Real.iteratedExp_succ_zero, Real.iteratedExp_one]
      linarith
    · refine ⟨Real.exp_pos _, ?_⟩
      have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      have hrecip : Real.exp (1 / 2) = (Real.exp (-1 / 2))⁻¹ := by
        rw [← Real.exp_neg]
        norm_num
      rw [hrecip]
      simpa using inv_strictAnti₀ (by norm_num) hhalf
    · have hdiv : Real.exp 1 / Real.exp (1 / 2) = Real.exp (1 / 2) := by
        rw [← Real.exp_sub]
        norm_num
      rw [iteratedLogRecipProd_def, hdiv, inv_lt_zero]
      exact Real.iteratedLogProduct_neg_witness

end Witnesses

end PaperLib.MeasureTheory
