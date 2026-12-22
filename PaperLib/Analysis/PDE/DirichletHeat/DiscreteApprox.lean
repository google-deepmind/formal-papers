module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# One-Dimensional Step Functions, Finite Differences, and Dirichlet Sine Basis

Reusable Layer 3 analytical infrastructure on $(0, 1)$ for finite-difference approximation and
Fourier-sine completeness:

1. Piecewise-constant step functions `TauCeti.PDE.unitStepFun` on $[0, 1)$, exact $L^1$/$L^2$
   integrals, quantitative Lipschitz/Riemann-sum error, and Riemann-sum convergence.
2. Discrete gradient `TauCeti.PDE.discreteGrad` and centered discrete Laplacian
   `TauCeti.PDE.discreteLaplacian` on $\{x / n\}$, mean-value representations, boundary limits,
   and uniform convergence to $G''$.
3. $C^2$ Dirichlet test functions `TauCeti.PDE.IsDirichletTestFun`, Dirichlet sine modes
   `TauCeti.PDE.dirichletSineMode`, canonical 1D sine `HilbertBasis`
   `TauCeti.PDE.unitIntervalSineHilbertBasis`, and $L^1$/$L^2$ completeness.

## Main declarations

* `TauCeti.PDE.unitStepFun`, `TauCeti.PDE.unitStepFun_def`, `TauCeti.PDE.unitStepFun_apply`,
  `TauCeti.PDE.unitStepFun_eq_of_mem_Ico`, `TauCeti.PDE.memLp_unitStepFun`,
  `TauCeti.PDE.intervalIntegral_unitStepFun`, `TauCeti.PDE.intervalIntegral_unitStepFun_sq`,
  `TauCeti.PDE.intervalIntegral_mul_unitStepFun_sub_riemannSum_le`,
  `TauCeti.PDE.intervalIntegral_mul_unitStepFun_sub_riemannSum_le_of_contDiff`,
  `TauCeti.PDE.tendsto_riemannSum_range_zero_one`,
  `TauCeti.PDE.tendsto_riemannSum_Icc_zero_one`,
  `TauCeti.PDE.tendsto_riemannSum_mul_of_uniform`
* `TauCeti.PDE.discreteGrad`, `TauCeti.PDE.discreteGrad_def`, `TauCeti.PDE.discreteGrad_apply`,
  `TauCeti.PDE.discreteLaplacian`, `TauCeti.PDE.discreteLaplacian_def`,
  `TauCeti.PDE.discreteLaplacian_apply`, `TauCeti.PDE.abs_discreteGrad_le_of_contDiff`,
  `TauCeti.PDE.exists_abs_discreteGrad_le_of_contDiff`,
  `TauCeti.PDE.tendsto_discreteGrad_zero`, `TauCeti.PDE.tendsto_discreteGrad_one`,
  `TauCeti.PDE.tendsto_discreteGrad_last`, `TauCeti.PDE.tendsto_discreteGrad_penultimate`,
  `TauCeti.PDE.exists_abs_discreteLaplacian_le_of_contDiff`,
  `TauCeti.PDE.uniform_discreteLaplacian_sub_deriv2`
* `TauCeti.PDE.IsDirichletTestFun`, `TauCeti.PDE.dirichletSineMode`,
  `TauCeti.PDE.isDirichletTestFun_dirichletSineMode`, `TauCeti.PDE.deriv_dirichletSineMode`,
  `TauCeti.PDE.deriv_deriv_dirichletSineMode`, `TauCeti.PDE.unitIntervalSineHilbertBasis`,
  `TauCeti.PDE.coeFn_unitIntervalSineHilbertBasis`,
  `TauCeti.PDE.unitIntervalSineHilbertBasis_repr_eq_intervalIntegral`,
  `TauCeti.PDE.ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero`,
  `TauCeti.PDE.ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero_of_integrableOn`
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Piecewise-constant step functions and Riemann sums on $[0, 1]$ -/

section UnitStepAndRiemann

/-- The piecewise-constant step function on $[0, 1)$ taking the value `a x` on each subinterval
$[x / n, (x + 1) / n)$ for $0 \le x < n$, and vanishing outside $[0, 1)$. -/
def unitStepFun (a : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Ico (0 : ℝ) 1 then a ⌊(n : ℝ) * u⌋₊ else 0

/-- Definitional expansion of `TauCeti.PDE.unitStepFun`. -/
theorem unitStepFun_def (a : ℕ → ℝ) (n : ℕ) :
    unitStepFun a n = fun u ↦ if u ∈ Ico (0 : ℝ) 1 then a ⌊(n : ℝ) * u⌋₊ else 0 := rfl

/-- Pointwise evaluation formula for `TauCeti.PDE.unitStepFun`. -/
@[simp, grind =]
theorem unitStepFun_apply (a : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    unitStepFun a n u = if u ∈ Ico (0 : ℝ) 1 then a ⌊(n : ℝ) * u⌋₊ else 0 := rfl

/-- On each mesh subinterval $[x / n, (x + 1) / n)$ with $x < n$, `TauCeti.PDE.unitStepFun a n`
takes the constant value `a x`. -/
theorem unitStepFun_eq_of_mem_Ico (a : ℕ → ℝ) {n x : ℕ} (hx : x < n) {u : ℝ}
    (hu : u ∈ Ico ((x : ℝ) / n) (((x + 1 : ℕ) : ℝ) / n)) :
    unitStepFun a n u = a x := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hu0 : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg x) hn.le) hu.1
  have hu1 : u < 1 :=
    lt_of_lt_of_le hu.2 ((div_le_one hn).2 (by exact_mod_cast Nat.succ_le_of_lt hx))
  have hfl : ⌊(n : ℝ) * u⌋₊ = x := by
    rw [Nat.floor_eq_iff (mul_nonneg hn.le hu0)]
    exact ⟨(div_le_iff₀' hn).1 hu.1,
      by simpa [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀' hn).1 hu.2⟩
  rw [unitStepFun_apply, ite_eq_left ⟨hu0, hu1⟩, hfl]

/-- Outside $[0, 1)$, `TauCeti.PDE.unitStepFun` vanishes identically. -/
theorem unitStepFun_of_not_mem_Ico (a : ℕ → ℝ) (n : ℕ) {u : ℝ} (hu : u ∉ Ico (0 : ℝ) 1) :
    unitStepFun a n u = 0 := by rw [unitStepFun_apply, ite_eq_right hu]

/-- Squaring `TauCeti.PDE.unitStepFun a n` equals `unitStepFun (fun x ↦ (a x) ^ 2) n`. -/
theorem unitStepFun_sq (a : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    (unitStepFun a n u) ^ 2 = unitStepFun (fun x ↦ (a x) ^ 2) n u := by
  by_cases hu : u ∈ Ico (0 : ℝ) 1 <;> simp [unitStepFun_apply, hu]

private lemma measurable_natFloor : Measurable (Nat.floor : ℝ → ℕ) :=
  measurable_to_countable' fun k ↦ by
    rcases k with _ | k
    · rw [show (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Iio 1 by ext u; simp]; exact measurableSet_Iio
    · rw [show (Nat.floor : ℝ → ℕ) ⁻¹' {k + 1} = Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) by
        ext u; simp only [mem_preimage, mem_singleton_iff, mem_Ico]
        refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · have hu : 0 ≤ u := by
            by_contra hlt; push Not at hlt; simp [Nat.floor_of_nonpos hlt.le] at h
          have := (Nat.floor_eq_iff hu).1 h; push_cast at this ⊢; exact ⟨by linarith, by linarith⟩
        · rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h1)]
          push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩]
      exact measurableSet_Ico

private lemma isFiniteMeasure_Ioo_zero_one :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma intervalIntegral_zero_one_eq_Ioo (f : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..1, f u = ∫ u in Ioo (0 : ℝ) 1, f u := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma memLp_two_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self) M
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact hM u (Ioo_subset_Icc_self hu))

/-- Every step function `TauCeti.PDE.unitStepFun a n` belongs to $L^2((0, 1))$. -/
theorem memLp_unitStepFun (a : ℕ → ℝ) (n : ℕ) :
    MemLp (unitStepFun a n) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one
  have hm : Measurable (unitStepFun a n) :=
    ((Measurable.of_discrete (f := a)).comp
      (measurable_natFloor.comp (measurable_const.mul measurable_id))).ite
      measurableSet_Ico measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable (∑ x ∈ Finset.range (n + 1), |a x|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, unitStepFun_apply, ite_eq_left ⟨hu.1.le, hu.2⟩]
  have hlt : ⌊(n : ℝ) * u⌋₊ < n + 1 := by
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) hu.1.le)]
    have := mul_le_of_le_one_right (Nat.cast_nonneg n) hu.2.le; push_cast; linarith
  exact Finset.single_le_sum (f := fun x ↦ |a x|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hlt)

private lemma intervalIntegrable_unitStepFun (a : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (unitStepFun a n) volume 0 1 := by
  have := isFiniteMeasure_Ioo_zero_one
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (memLp_unitStepFun a n).integrable one_le_two

private lemma floor_div_mem_Icc_and_sub_lt {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (⌊(n : ℝ) * u⌋₊ : ℝ) / n ∈ Icc (0 : ℝ) 1 ∧
      0 ≤ u - (⌊(n : ℝ) * u⌋₊ : ℝ) / n ∧ u - (⌊(n : ℝ) * u⌋₊ : ℝ) / n < (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hfl_le : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ (n : ℝ) * u := Nat.floor_le (mul_nonneg hn_pos.le hu.1.le)
  have hfl_gt : (n : ℝ) * u - 1 < (⌊(n : ℝ) * u⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * u)]
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
    (div_le_one hn_pos).2 (hfl_le.trans (mul_le_of_le_one_right hn_pos.le hu.2.le))⟩,
    sub_nonneg.2 ((div_le_iff₀' hn_pos).2 hfl_le), ?_⟩
  rw [sub_lt_iff_lt_add, ← one_div, ← add_div, lt_div_iff₀' hn_pos]; linarith

/-- The integral of `TauCeti.PDE.unitStepFun a n` over $[0, 1]$ equals the discrete average
$n^{-1} \sum_{x=0}^{n-1} a(x)$ for every $n \ge 1$. -/
theorem intervalIntegral_unitStepFun (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in (0 : ℝ)..1, unitStepFun a n u = (n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, a x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hle : ∀ x : ℕ, (x : ℝ) / n ≤ ((x + 1 : ℕ) : ℝ) / n := fun x ↦ by
    gcongr; exact_mod_cast Nat.le_succ x
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := unitStepFun a n) (a := fun k : ℕ ↦ (k : ℝ) / n) (n := n) fun x hx ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hle x)]
      exact (integrableOn_const (C := a x)
        (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).congr_fun
        (fun u hu ↦ (unitStepFun_eq_of_mem_Ico a hx ⟨hu.1.le, hu.2⟩).symm) measurableSet_Ioo
  rw [Nat.cast_zero, zero_div, div_self hn_pos.ne'] at hsum
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hlen : ((x + 1 : ℕ) : ℝ) / n - (x : ℝ) / n = (n : ℝ)⁻¹ := by
    push_cast; field_simp [hn_pos.ne']; ring
  rw [intervalIntegral.integral_of_le (hle x), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      unitStepFun_eq_of_mem_Ico a (Finset.mem_range.1 hx) ⟨hu.1.le, hu.2⟩,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hle x)), hlen]

/-- The $L^2$ integral of `TauCeti.PDE.unitStepFun a n` over $[0, 1]$ equals the discrete mean
square $n^{-1} \sum_{x=0}^{n-1} a(x)^2$ for every $n \ge 1$. -/
theorem intervalIntegral_unitStepFun_sq (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in (0 : ℝ)..1, (unitStepFun a n u) ^ 2 = (n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, (a x) ^ 2 := by
  simp_rw [unitStepFun_sq]; exact intervalIntegral_unitStepFun (fun x ↦ (a x) ^ 2) hn

/-- Quantitative error bound comparing $\int_0^1 G(u)\, \mathrm{step}_n(a)(u)\,du$ with the
left-endpoint Riemann sum $n^{-1} \sum_{x=0}^{n-1} G(x/n)\,a(x)$ for an $M$-Lipschitz $G$ on
$[0, 1]$. -/
theorem intervalIntegral_mul_unitStepFun_sub_riemannSum_le {G : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hG : ContinuousOn G (Icc (0 : ℝ) 1))
    (hLip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |G u - G v| ≤ M * |u - v|)
    (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |(∫ u in (0 : ℝ)..1, G u * unitStepFun a n u) -
        (n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, G ((x : ℝ) / n) * a x| ≤
      (M / n) * Real.sqrt ((n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, (a x) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hint1 : IntervalIntegrable (fun u ↦ G u * unitStepFun a n u) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((memLp_two_Ioo_of_continuousOn hG).integrable_mul (memLp_unitStepFun a n))
  have hint2 := intervalIntegrable_unitStepFun (fun x ↦ G ((x : ℝ) / n) * a x) n
  rw [← intervalIntegral_unitStepFun (fun x ↦ G ((x : ℝ) / n) * a x) hn,
    ← intervalIntegral.integral_sub hint1 hint2]
  have hbound : |∫ u in (0 : ℝ)..1,
      (G u * unitStepFun a n u - unitStepFun (fun x ↦ G ((x : ℝ) / n) * a x) n u)| ≤
      ∫ u in (0 : ℝ)..1, (M / n) * unitStepFun (fun x ↦ |a x|) n u := by
    rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (hint1.sub hint2)).abs
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
        (intervalIntegrable_unitStepFun (fun x ↦ |a x|) n)).const_mul (M / n))
      measurableSet_Ioo fun u hu ↦ ?_)
    have hmem : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    simp only [unitStepFun_apply, hmem, ↓reduceIte]; rw [← sub_mul, abs_mul]
    obtain ⟨hv_mem, hsub_nn, hsub_lt⟩ := floor_div_mem_Icc_and_sub_lt hn hu
    exact mul_le_mul_of_nonneg_right ((hLip u (Ioo_subset_Icc_self hu) _ hv_mem).trans (by
      rw [abs_of_nonneg hsub_nn, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hsub_lt.le hM))
      (abs_nonneg _)
  refine hbound.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_unitStepFun (fun x ↦ |a x|) hn]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (div_nonneg hM hn_pos.le)
  have hcs : (∑ x ∈ Finset.range n, |a x|) ^ 2 ≤ (n : ℝ) * ∑ x ∈ Finset.range n, (a x) ^ 2 := by
    simpa [Finset.card_range, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun x ↦ |a x|)
  rw [mul_pow, inv_pow]
  calc ((n : ℝ) ^ 2)⁻¹ * (∑ x ∈ Finset.range n, |a x|) ^ 2
      ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ x ∈ Finset.range n, (a x) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, (a x) ^ 2 := by field_simp [hn_pos.ne']

/-- Version of `TauCeti.PDE.intervalIntegral_mul_unitStepFun_sub_riemannSum_le` for $C^1$ test
functions with $|G'| \le M$ on $[0, 1]$. -/
theorem intervalIntegral_mul_unitStepFun_sub_riemannSum_le_of_contDiff {G : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hG : ContDiff ℝ 1 G) (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, |deriv G u| ≤ M)
    (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |(∫ u in (0 : ℝ)..1, G u * unitStepFun a n u) -
        (n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, G ((x : ℝ) / n) * a x| ≤
      (M / n) * Real.sqrt ((n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, (a x) ^ 2) :=
  intervalIntegral_mul_unitStepFun_sub_riemannSum_le hM hG.continuous.continuousOn
    (fun _ hu _ hv ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := G) (f' := deriv G) (s := Icc (0 : ℝ) 1) (C := M)
        (fun x _ ↦ (hG.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
        (fun x hx ↦ by simpa [Real.norm_eq_abs] using hderiv x hx) (convex_Icc 0 1) hv hu) a hn

/-- Left-endpoint Riemann sums of a continuous function on $[0, 1]$ converge to its integral over
$[0, 1]$. -/
theorem tendsto_riemannSum_range_zero_one {G : ℝ → ℝ} (hG : ContinuousOn G (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, G ((x : ℝ) / n))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, G u)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hG) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hinv_lt : (n : ℝ)⁻¹ < δ := by
    have hlt : 1 / δ < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    rwa [one_div, inv_lt_comm₀ hδ hn_pos] at hlt
  rw [Real.dist_eq, ← intervalIntegral_unitStepFun (fun x ↦ G ((x : ℝ) / n)) hn1,
    ← intervalIntegral.integral_sub (intervalIntegrable_unitStepFun _ n)
      (hG.intervalIntegrable_of_Icc zero_le_one), intervalIntegral_zero_one_eq_Ioo]
  have hint_sub : IntegrableOn (fun u ↦ unitStepFun (fun x ↦ G ((x : ℝ) / n)) n u - G u)
      (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((intervalIntegrable_unitStepFun _ n).sub (hG.intervalIntegrable_of_Icc zero_le_one)))
  have hle : |∫ u in Ioo (0 : ℝ) 1, (unitStepFun (fun x ↦ G ((x : ℝ) / n)) n u - G u)| ≤
      ∫ _ in Ioo (0 : ℝ) 1, ε / 2 := by
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hint_sub.abs
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun u hu ↦ ?_)
    rw [unitStepFun_apply, ite_eq_left ⟨hu.1.le, hu.2⟩]
    obtain ⟨hv_mem, hsub_nn, hsub_lt⟩ := floor_div_mem_Icc_and_sub_lt hn1 hu
    exact (hδG _ hv_mem u (Ioo_subset_Icc_self hu) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nn]; exact hsub_lt.trans hinv_lt)).le
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_mul] at hle
  linarith

/-- Right-endpoint Riemann sums of a continuous function on $[0, 1]$ converge to its integral over
$[0, 1]$. -/
theorem tendsto_riemannSum_Icc_zero_one {G : ℝ → ℝ} (hG : ContinuousOn G (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 n, G ((x : ℝ) / n))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, G u)) := by
  have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (G 1 - G 0)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (G 1 - G 0)
  refine (show Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ x ∈ Finset.range n, G ((x : ℝ) / n) + (n : ℝ)⁻¹ * (G 1 - G 0))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, G u)) by
    simpa using (tendsto_riemannSum_range_zero_one hG).add hdiff).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have h2 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    div_self hn_pos.ne', Nat.cast_zero, zero_div]; ring

/-- Weighted right-endpoint Riemann sums with a uniformly converging factor array
$a_n(x) \to f(x/n)$ converge to $\int_0^1 G(u)\,f(u)\,du$. -/
theorem tendsto_riemannSum_mul_of_uniform {G f : ℝ → ℝ} {a : ℕ → ℕ → ℝ}
    (hG : ContinuousOn G (Icc (0 : ℝ) 1)) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (ha : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ Finset.Icc 1 n, |a n x - f ((x : ℝ) / n)| < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 n, G ((x : ℝ) / n) * a n x)
      atTop (𝓝 (∫ u in (0 : ℝ)..1, G u * f u)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  set C : ℝ := max M 0 + 1; have hC_pos : 0 < C := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (tendsto_riemannSum_Icc_zero_one (hG.mul hf))
    (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (ha (ε / (2 * C)) (by positivity))
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h1 := hN₁ n (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hn)
  have h2 := hN₂ n (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hn)
  have hdiff : |(n : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 n, G ((x : ℝ) / n) * a n x -
      (n : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 n, G ((x : ℝ) / n) * f ((x : ℝ) / n)| < ε / 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hn_pos)]
    have hterm : ∀ x ∈ Finset.Icc 1 n,
        |G ((x : ℝ) / n) * a n x - G ((x : ℝ) / n) * f ((x : ℝ) / n)| < ε / 2 := fun x hx ↦ by
      rw [← mul_sub, abs_mul]
      have hGx : |G ((x : ℝ) / n)| ≤ C := by
        have := hM ((x : ℝ) / n) ⟨div_nonneg (Nat.cast_nonneg x) hn_pos.le,
          (div_le_one hn_pos).2 (by exact_mod_cast (Finset.mem_Icc.1 hx).2)⟩
        rw [Real.norm_eq_abs] at this; linarith [le_max_left M 0]
      calc |G ((x : ℝ) / n)| * |a n x - f ((x : ℝ) / n)|
          ≤ C * |a n x - f ((x : ℝ) / n)| := mul_le_mul_of_nonneg_right hGx (abs_nonneg _)
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left (h2 x hx) hC_pos
        _ = ε / 2 := by field_simp [hC_pos.ne']
    calc (n : ℝ)⁻¹ * |∑ x ∈ Finset.Icc 1 n,
            (G ((x : ℝ) / n) * a n x - G ((x : ℝ) / n) * f ((x : ℝ) / n))|
        ≤ (n : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 n,
            |G ((x : ℝ) / n) * a n x - G ((x : ℝ) / n) * f ((x : ℝ) / n)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hn_pos.le)
      _ < (n : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc 1 n, (ε / 2) :=
          mul_lt_mul_of_pos_left
            (Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn1⟩⟩ hterm)
            (inv_pos.2 hn_pos)
      _ = ε / 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  rw [Real.dist_eq] at h1 ⊢; dsimp only [Pi.mul_apply] at h1
  linarith [abs_sub_le ((n : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 n, G ((x : ℝ) / n) * a n x)
    ((n : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 n, G ((x : ℝ) / n) * f ((x : ℝ) / n))
    (∫ u in (0 : ℝ)..1, G u * f u)]

end UnitStepAndRiemann

/-! ### Discrete gradient and discrete Laplacian on $[0, 1]$ -/

section DiscreteOperators

/-- First-order forward finite-difference gradient on the uniform mesh $\{x / n\}$. -/
def discreteGrad (G : ℝ → ℝ) (n : ℕ) (x : ℕ) : ℝ :=
  (n : ℝ) * (G (((x : ℝ) + 1) / n) - G ((x : ℝ) / n))

/-- Definitional expansion of `TauCeti.PDE.discreteGrad`. -/
theorem discreteGrad_def (G : ℝ → ℝ) (n : ℕ) :
    discreteGrad G n = fun (x : ℕ) ↦ (n : ℝ) * (G (((x : ℝ) + 1) / n) - G ((x : ℝ) / n)) := rfl

/-- Pointwise evaluation formula for `TauCeti.PDE.discreteGrad`. -/
@[simp, grind =]
theorem discreteGrad_apply (G : ℝ → ℝ) (n : ℕ) (x : ℕ) :
    discreteGrad G n x = (n : ℝ) * (G (((x : ℝ) + 1) / n) - G ((x : ℝ) / n)) := rfl

/-- Second-order centered discrete Laplacian on the uniform mesh $\{x / n\}$. -/
def discreteLaplacian (G : ℝ → ℝ) (n : ℕ) (x : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (G (((x : ℝ) + 1) / n) + G (((x : ℝ) - 1) / n) - 2 * G ((x : ℝ) / n))

/-- Definitional expansion of `TauCeti.PDE.discreteLaplacian`. -/
theorem discreteLaplacian_def (G : ℝ → ℝ) (n : ℕ) :
    discreteLaplacian G n =
      fun (x : ℕ) ↦ (n : ℝ) ^ 2 *
        (G (((x : ℝ) + 1) / n) + G (((x : ℝ) - 1) / n) - 2 * G ((x : ℝ) / n)) := rfl

/-- Pointwise evaluation formula for `TauCeti.PDE.discreteLaplacian`. -/
@[simp, grind =]
theorem discreteLaplacian_apply (G : ℝ → ℝ) (n : ℕ) (x : ℕ) :
    discreteLaplacian G n x =
      (n : ℝ) ^ 2 * (G (((x : ℝ) + 1) / n) + G (((x : ℝ) - 1) / n) - 2 * G ((x : ℝ) / n)) := rfl

/-- Mean-value representation of `TauCeti.PDE.discreteGrad`: for $G \in C^1$ and $n \ge 1$,
there exists $c \in (x / n, (x + 1) / n)$ with $G'(c) = \nabla_n G(x)$. -/
theorem exists_mem_Ioo_deriv_eq_discreteGrad {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    ∃ c ∈ Ioo ((x : ℝ) / n) (((x : ℝ) + 1) / n), deriv G c = discreteGrad G n x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlt : (x : ℝ) / n < ((x : ℝ) + 1) / n := by
    rw [div_lt_div_iff_of_pos_right hn_pos]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G (deriv G) hlt
    hG.continuous.continuousOn (fun u _ ↦ (hG.differentiable one_ne_zero u).hasDerivAt)
  refine ⟨c, hc, ?_⟩
  rw [hslope, discreteGrad_apply,
    show ((x : ℝ) + 1) / n - (x : ℝ) / n = (n : ℝ)⁻¹ by field_simp [hn_pos.ne']; ring,
    div_inv_eq_mul, mul_comm]

/-- Uniform bound on `TauCeti.PDE.discreteGrad` for $C^1$ functions with $|G'| \le M$ on
$[0, 1]$. -/
theorem abs_discreteGrad_le_of_contDiff {G : ℝ → ℝ} {M : ℝ} (hG : ContDiff ℝ 1 G)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, |deriv G u| ≤ M) {n x : ℕ} (hx : x < n) :
    |discreteGrad G n x| ≤ M := by
  have hn : 1 ≤ n := Nat.one_le_of_lt hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨c, hc, hceq⟩ := exists_mem_Ioo_deriv_eq_discreteGrad hG hn x
  rw [← hceq]
  exact hM c ⟨le_trans (div_nonneg (Nat.cast_nonneg x) hn_pos.le) hc.1.le,
    le_trans hc.2.le ((div_le_one hn_pos).2 (by exact_mod_cast Nat.succ_le_of_lt hx))⟩

/-- Every $C^1$ function has uniformly bounded discrete gradient on $0 \le x < n$. -/
theorem exists_abs_discreteGrad_le_of_contDiff {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    ∃ M ≥ 0, ∀ n x : ℕ, x < n → |discreteGrad G n x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.continuous_deriv_one.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun n x hx ↦ abs_discreteGrad_le_of_contDiff hG ?_ hx⟩
  intro u hu; have := hM u hu; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left M 0)

private lemma tendsto_discreteGrad_of_seq {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (x : ℕ → ℕ) (u₀ : ℝ) (hlim : Tendsto (fun n : ℕ ↦ (x n : ℝ) / n) atTop (𝓝 u₀)) :
    Tendsto (fun n : ℕ ↦ discreteGrad G n (x n)) atTop (𝓝 (deriv G u₀)) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((x n : ℝ) + 1) / n) atTop (𝓝 u₀) := by
    have hadd := hlim.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by simp only [Function.comp_apply]; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 hG.continuous_deriv_one.continuousAt ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 h1 δ hδ
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  obtain ⟨c, hc, hceq⟩ :=
    exists_mem_Ioo_deriv_eq_discreteGrad hG (le_trans (le_max_right _ _) hn) (x n)
  rw [← hceq]; refine hδG ?_
  have hd1 := hN₁ n (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hn)
  have hd2 := hN₂ n (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hn)
  rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢; constructor <;> linarith [hc.1, hc.2]

/-- Boundary limit at $0$: $\nabla_n G(0) \to G'(0)$ as $n \to \infty$ for $G \in C^1$. -/
theorem tendsto_discreteGrad_zero {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    Tendsto (fun n : ℕ ↦ discreteGrad G n 0) atTop (𝓝 (deriv G 0)) :=
  tendsto_discreteGrad_of_seq hG (fun _ ↦ 0) 0 (by simp)

/-- Shifted boundary limit at $0$: $\nabla_n G(1) \to G'(0)$ as $n \to \infty$ for $G \in C^1$. -/
theorem tendsto_discreteGrad_one {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    Tendsto (fun n : ℕ ↦ discreteGrad G n 1) atTop (𝓝 (deriv G 0)) :=
  tendsto_discreteGrad_of_seq hG (fun _ ↦ 1) 0 (by
    simpa [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- Boundary limit at $1$: $\nabla_n G(n - 1) \to G'(1)$ as $n \to \infty$ for $G \in C^1$. -/
theorem tendsto_discreteGrad_last {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    Tendsto (fun n : ℕ ↦ discreteGrad G n (n - 1)) atTop (𝓝 (deriv G 1)) := by
  refine tendsto_discreteGrad_of_seq hG (fun n ↦ n - 1) 1
    ((show Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn_pos.ne']

/-- Shifted boundary limit at $1$: $\nabla_n G(n - 2) \to G'(1)$ as $n \to \infty$ for
$G \in C^1$. -/
theorem tendsto_discreteGrad_penultimate {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    Tendsto (fun n : ℕ ↦ discreteGrad G n (n - 2)) atTop (𝓝 (deriv G 1)) := by
  refine tendsto_discreteGrad_of_seq hG (fun n ↦ n - 2) 1
    ((show Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 * (n : ℝ)⁻¹) atTop (𝓝 1) by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ))).congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [Nat.cast_sub hn, Nat.cast_ofNat]; field_simp [hn_pos.ne']

/-- Exact second-order mean-value representation of `TauCeti.PDE.discreteLaplacian`: for $G \in C^2$
and $n \ge 1$, there exists $c \in ((x - 1)/n, (x + 1)/n)$ with $G''(c) = \Delta_n G(x)$. -/
theorem exists_mem_Ioo_deriv_deriv_eq_discreteLaplacian {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    ∃ c ∈ Ioo (((x : ℝ) - 1) / n) (((x : ℝ) + 1) / n),
      deriv (deriv G) c = discreteLaplacian G n x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set h : ℝ := (n : ℝ)⁻¹; set x₀ : ℝ := (x : ℝ) / n
  let φ : ℝ → ℝ := fun t ↦ G (x₀ + t) + G (x₀ - t) - 2 * G x₀
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hG'1 : Differentiable ℝ (deriv G) := hG.differentiable_deriv_two
  have hφ_deriv : ∀ t, HasDerivAt φ (deriv G (x₀ + t) - deriv G (x₀ - t)) t := fun t ↦ by
    have h1 := (hG1 (x₀ + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x₀)
    have h2 := (hG1 (x₀ - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub x₀)
    simpa [φ, sub_eq_add_neg] using (h1.add h2).sub_const (2 * G x₀)
  have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨t₁, ht₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ
    (fun t ↦ deriv G (x₀ + t) - deriv G (x₀ - t)) (inv_pos.2 hn_pos)
    (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_deriv t)
    (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
    (fun t _ ↦ (hsq_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hsq_deriv t)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv G) (deriv (deriv G))
    (by linarith [ht₁.1] : x₀ - t₁ < x₀ + t₁)
    hG'1.continuous.continuousOn (fun u _ ↦ (hG'1 u).hasDerivAt)
  have hxp : ((x : ℝ) + 1) / n = x₀ + h := by simp only [x₀, h]; ring
  have hxm : ((x : ℝ) - 1) / n = x₀ - h := by simp only [x₀, h]; ring
  refine ⟨c, ⟨by linarith [hc.1, ht₁.2, hxm], by linarith [hc.2, ht₁.2, hxp]⟩, ?_⟩
  rw [show φ 0 = 0 by simp [φ]; ring, zero_pow two_ne_zero, sub_zero, sub_zero] at hratio
  rw [show x₀ + t₁ - (x₀ - t₁) = 2 * t₁ by ring] at hslope
  have ht₁_ne : 2 * t₁ ≠ 0 := by linarith [ht₁.1]
  have hmul : deriv (deriv G) c * (2 * t₁) = deriv G (x₀ + t₁) - deriv G (x₀ - t₁) := by
    rw [hslope, div_mul_cancel₀ _ ht₁_ne]
  rw [← hmul] at hratio
  have hcancel : h ^ 2 * deriv (deriv G) c = φ h := mul_right_cancel₀ ht₁_ne (by linarith)
  rw [discreteLaplacian_apply, hxp, hxm]
  change deriv (deriv G) c = (n : ℝ) ^ 2 * φ h
  rw [← hcancel]; simp only [h]; field_simp [hn_pos.ne']

/-- Uniform bound on `TauCeti.PDE.discreteLaplacian` for $C^2$ functions on interior mesh points
$1 \le x \le n - 1$. -/
theorem exists_abs_discreteLaplacian_le_of_contDiff {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    ∃ M ≥ 0, ∀ n ≥ 2, ∀ x ∈ Finset.Icc 1 (n - 1), |discreteLaplacian G n x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hG.deriv'.continuous_deriv_one.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun n hn x hx ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  obtain ⟨c, hc, hceq⟩ := exists_mem_Ioo_deriv_deriv_eq_discreteLaplacian hG hn1 x
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Finset.mem_Icc.1 hx).1
  have hxn : (x : ℝ) + 1 ≤ n := by
    have := (Finset.mem_Icc.1 hx).2; exact_mod_cast (show x + 1 ≤ n by omega)
  rw [← hceq]
  have := hM c ⟨le_trans (div_nonneg (by linarith) hn_pos.le) hc.1.le,
    le_trans hc.2.le ((div_le_one hn_pos).2 hxn)⟩
  rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left M 0)

/-- Uniform convergence of `TauCeti.PDE.discreteLaplacian G n x` to $G''(x / n)$ on interior mesh
points $1 \le x \le n - 1$ for every $G \in C^2(\mathbb{R})$. -/
theorem uniform_discreteLaplacian_sub_deriv2 {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Finset.Icc 1 (n - 1),
      |discreteLaplacian G n x - deriv (deriv G) ((x : ℝ) / n)| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      hG.deriv'.continuous_deriv_one.continuousOn) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn x hx
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (le_trans (le_max_right N 2) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  obtain ⟨c, hc, hceq⟩ := exists_mem_Ioo_deriv_deriv_eq_discreteLaplacian hG hn1 x
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Finset.mem_Icc.1 hx).1
  have hxn : (x : ℝ) + 1 ≤ n := by
    have := (Finset.mem_Icc.1 hx).2; exact_mod_cast (show x + 1 ≤ n by omega)
  have hinv_lt : (n : ℝ)⁻¹ < δ := by
    have hlt : 1 / δ < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 2) hn)
    rwa [one_div, inv_lt_comm₀ hδ hn_pos] at hlt
  rw [← hceq]
  refine hδG c ⟨le_trans (div_nonneg (by linarith) hn_pos.le) hc.1.le,
    le_trans hc.2.le ((div_le_one hn_pos).2 hxn)⟩
    ((x : ℝ) / n) ⟨div_nonneg (by linarith) hn_pos.le, (div_le_one hn_pos).2 (by linarith)⟩ ?_
  rw [Real.dist_eq, abs_lt]
  have h1 : ((x : ℝ) - 1) / n = (x : ℝ) / n - (n : ℝ)⁻¹ := by ring
  have h2 : ((x : ℝ) + 1) / n = (x : ℝ) / n + (n : ℝ)⁻¹ := by ring
  constructor <;> linarith [hc.1, hc.2]

end DiscreteOperators

/-! ### Dirichlet test functions, sine modes, and Hilbert basis on $(0, 1)$ -/

section DirichletSineBasis

/-- A $C^2$ Dirichlet test function on $[0, 1]$: globally $C^2$ and vanishing at $0$ and $1$. -/
def IsDirichletTestFun (G : ℝ → ℝ) : Prop := ContDiff ℝ 2 G ∧ G 0 = 0 ∧ G 1 = 0

/-- Characterization of `TauCeti.PDE.IsDirichletTestFun`. -/
@[simp, grind =]
theorem isDirichletTestFun_iff (G : ℝ → ℝ) :
    IsDirichletTestFun G ↔ ContDiff ℝ 2 G ∧ G 0 = 0 ∧ G 1 = 0 := Iff.rfl

/-- The $k$-th Dirichlet sine eigenmode $u \mapsto \sin((k + 1)\pi u)$ on $[0, 1]$. -/
def dirichletSineMode (k : ℕ) (u : ℝ) : ℝ := Real.sin (((k : ℝ) + 1) * π * u)

/-- Definitional expansion of `TauCeti.PDE.dirichletSineMode`. -/
theorem dirichletSineMode_def (k : ℕ) :
    dirichletSineMode k = fun u ↦ Real.sin (((k : ℝ) + 1) * π * u) := rfl

/-- Pointwise evaluation formula for `TauCeti.PDE.dirichletSineMode`. -/
@[simp, grind =]
theorem dirichletSineMode_apply (k : ℕ) (u : ℝ) :
    dirichletSineMode k u = Real.sin (((k : ℝ) + 1) * π * u) := rfl

/-- Every Dirichlet sine mode `TauCeti.PDE.dirichletSineMode k` is a Dirichlet test function. -/
theorem isDirichletTestFun_dirichletSineMode (k : ℕ) :
    IsDirichletTestFun (dirichletSineMode k) := by
  refine ⟨by unfold dirichletSineMode; fun_prop, by simp [dirichletSineMode_apply], ?_⟩
  rw [dirichletSineMode_apply, mul_one]; exact_mod_cast Real.sin_nat_mul_pi (k + 1)

/-- The constant function $1$ is not a Dirichlet test function. -/
theorem not_isDirichletTestFun_const_one : ¬ IsDirichletTestFun (fun _ ↦ 1) := by
  simp [isDirichletTestFun_iff]

/-- First derivative of `TauCeti.PDE.dirichletSineMode k`. -/
theorem deriv_dirichletSineMode (k : ℕ) (u : ℝ) :
    deriv (dirichletSineMode k) u = ((k : ℝ) + 1) * π * Real.cos (((k : ℝ) + 1) * π * u) := by
  have hd : HasDerivAt (dirichletSineMode k)
      (Real.cos (((k : ℝ) + 1) * π * u) * (((k : ℝ) + 1) * π)) u :=
    (Real.hasDerivAt_sin _).comp u (by simpa using (hasDerivAt_id u).const_mul (((k : ℝ) + 1) * π))
  rw [hd.deriv]; ring

/-- Second derivative (eigenfunction identity) of `TauCeti.PDE.dirichletSineMode k`. -/
theorem deriv_deriv_dirichletSineMode (k : ℕ) (u : ℝ) :
    deriv (deriv (dirichletSineMode k)) u = -(((k : ℝ) + 1) * π) ^ 2 * dirichletSineMode k u := by
  rw [show deriv (dirichletSineMode k) =
      fun x ↦ ((k : ℝ) + 1) * π * Real.cos (((k : ℝ) + 1) * π * x) from
      funext (deriv_dirichletSineMode k)]
  have hd : HasDerivAt (fun x ↦ ((k : ℝ) + 1) * π * Real.cos (((k : ℝ) + 1) * π * x))
      (((k : ℝ) + 1) * π * (-Real.sin (((k : ℝ) + 1) * π * u) * (((k : ℝ) + 1) * π))) u :=
    ((Real.hasDerivAt_cos _).comp u
      (by simpa using (hasDerivAt_id u).const_mul (((k : ℝ) + 1) * π))).const_mul _
  rw [hd.deriv, dirichletSineMode_apply]; ring

/-- Every normalized Dirichlet sine mode $\sqrt{2} \sin((k + 1)\pi u)$ belongs to $L^2((0, 1))$. -/
theorem memLp_normalizedDirichletSineMode (k : ℕ) :
    MemLp (fun u ↦ Real.sqrt 2 * dirichletSineMode k u) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one
  have hc : Continuous (fun u ↦ Real.sqrt 2 * dirichletSineMode k u) :=
    continuous_const.mul (isDirichletTestFun_dirichletSineMode k).1.continuous
  refine MemLp.of_bound hc.aestronglyMeasurable (Real.sqrt 2) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- The canonical $L^2((0, 1))$-orthonormal Dirichlet sine Hilbert basis
$e_k(u) = \sqrt{2} \sin((k + 1)\pi u)$. -/
def unitIntervalSineHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun k ↦ (memLp_normalizedDirichletSineMode k).toLp
      (fun u ↦ Real.sqrt 2 * dirichletSineMode k u))
    (by
      rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
      have hcongr : ∫ u in Ioo (0 : ℝ) 1,
          inner ℝ ((memLp_normalizedDirichletSineMode m).toLp _ u)
            ((memLp_normalizedDirichletSineMode n).toLp _ u) =
          2 * ∫ u in Ioo (0 : ℝ) 1, dirichletSineMode m u * dirichletSineMode n u := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_normalizedDirichletSineMode m).coeFn_toLp,
          (memLp_normalizedDirichletSineMode n).coeFn_toLp] with u h1 h2
        rw [RCLike.inner_apply, conj_trivial, h1, h2]
        linear_combination (dirichletSineMode m u * dirichletSineMode n u) *
          Real.mul_self_sqrt zero_le_two
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      let g : ℝ → ℝ := fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
      rw [show (fun u : ℝ ↦ dirichletSineMode m u * dirichletSineMode n u) = fun u ↦ g (π * u) by
            ext u; simp only [g, dirichletSineMode_apply]; congr 2 <;> ring,
        intervalIntegral.integral_comp_mul_left g Real.pi_ne_zero, mul_zero, mul_one, smul_eq_mul,
        show ∫ θ in (0 : ℝ)..π, g θ = if m = n then π / 2 else 0 by
          simpa [g, Nat.cast_succ] using TauCeti.integral_sin_succ_mul_sin_succ m n]
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]; field_simp [Real.pi_ne_zero]
      · simp [hmn])
    (by
      rw [Submodule.eq_bot_iff]; intro f hf
      have hf_oc : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
          (hf_oc.integrable one_le_two) fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨m, rfl⟩)
        rw [L2.inner_def] at hin
        have hmul0 : Real.sqrt 2 * ∫ u in Ioo (0 : ℝ) 1, f u * dirichletSineMode m u = 0 := by
          rw [← integral_const_mul]
          refine (integral_congr_ae
            ((memLp_normalizedDirichletSineMode m).coeFn_toLp.mono fun u hu ↦ ?_)).trans hin
          dsimp only; rw [RCLike.inner_apply, conj_trivial, hu]; ring
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          show (fun u : ℝ ↦ f u * Real.sin (((m.succ : ℕ) : ℝ) * π * (u - 0) / (1 - 0))) =
            fun u : ℝ ↦ f u * dirichletSineMode m u by
              ext u; simp [dirichletSineMode_apply, Nat.cast_succ]]
        exact (mul_eq_zero.1 hmul0).resolve_left (Real.sqrt_pos.2 two_pos).ne'
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
      exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm))

/-- Almost-everywhere representative of the $k$-th basis vector of
`TauCeti.PDE.unitIntervalSineHilbertBasis`. -/
theorem coeFn_unitIntervalSineHilbertBasis (k : ℕ) :
    ⇑(unitIntervalSineHilbertBasis k) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun u ↦ Real.sqrt 2 * dirichletSineMode k u := by
  rw [unitIntervalSineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_normalizedDirichletSineMode k).coeFn_toLp

/-- Integral formula for the $k$-th Fourier sine coefficient in
`TauCeti.PDE.unitIntervalSineHilbertBasis`. -/
theorem unitIntervalSineHilbertBasis_repr_eq_intervalIntegral
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (k : ℕ) :
    unitIntervalSineHilbertBasis.repr f k =
      Real.sqrt 2 * ∫ u in (0 : ℝ)..1, dirichletSineMode k u * f u := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_unitIntervalSineHilbertBasis k] with u hu
  rw [RCLike.inner_apply, conj_trivial, hu]; ring

/-- Completeness of `TauCeti.PDE.dirichletSineMode` in $L^2((0, 1))$. -/
theorem ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (h : ∀ k : ℕ, ∫ u in (0 : ℝ)..1, dirichletSineMode k u * f u = 0) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
  have hf_oc : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hf
  have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      (hf_oc.integrable one_le_two) fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [show (fun u : ℝ ↦ f u * Real.sin (((m.succ : ℕ) : ℝ) * π * (u - 0) / (1 - 0))) =
        fun u : ℝ ↦ dirichletSineMode m u * f u by
          ext u; simp [dirichletSineMode_apply, Nat.cast_succ, mul_comm]]
    exact h m
  rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0

private lemma integral_mul_primitive_eq {f h : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ∫ u in (0 : ℝ)..1, h u * (∫ t in (0 : ℝ)..u, f t) =
      ∫ t in (0 : ℝ)..1, (∫ u in t..1, h u) * f t := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦ h p.1 * f p.2
  have hK_int : Integrable K (μ.prod μ) :=
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (hh.intervalIntegrable_of_Icc zero_le_one)).mul_prod hf).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hlhs : ∫ u, (∫ t, K (u, t) ∂μ) ∂μ = ∫ u in (0 : ℝ)..1, h u * (∫ t in (0 : ℝ)..u, f t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [show (fun t ↦ K (u, t)) = (Iio u).indicator (fun t ↦ h u * f t) by
          ext t; simp [K, Set.indicator_apply],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Iio u ∩ Ioo (0 : ℝ) 1 = Ioo 0 u by
        ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu.2⟩⟩,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.1.le]
  have hrhs : ∫ t, (∫ u, K (u, t) ∂μ) ∂μ = ∫ t in (0 : ℝ)..1, (∫ u in t..1, h u) * f t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [show (fun u ↦ K (u, t)) = (Ioi t).indicator (fun u ↦ h u * f t) by
          ext u; simp [K, Set.indicator_apply],
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo t 1 by
        ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht.1.trans h1, h2⟩⟩,
      integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le]
  rw [← hlhs, ← hrhs, ← MeasureTheory.integral_prod K hK_int,
    MeasureTheory.integral_prod_symm K hK_int]

private lemma eq_zero_on_Ioo_of_continuousOn_of_ae_eq_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hae : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0) :
    ∀ u ∈ Ioo (0 : ℝ) 1, g u = 0 := fun u hu ↦ by
  by_contra hne
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1
    (hg.continuousAt (Icc_mem_nhds hu.1 hu.2)) |g u| (abs_pos.2 hne)
  have hpos : 0 < volume (Ioo (0 : ℝ) 1 ∩ Metric.ball u δ) :=
    (isOpen_Ioo.inter Metric.isOpen_ball).measure_pos volume ⟨u, hu, Metric.mem_ball_self hδ⟩
  have hex : ∃ y ∈ Ioo (0 : ℝ) 1 ∩ Metric.ball u δ, g y = 0 := by
    by_contra hall; push Not at hall
    have hae' : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), g y = 0 := hae
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae'
    exact hpos.ne' (measure_mono_null (fun y hy ↦ by
      simp only [mem_ofPred_eq, not_imp]; exact ⟨hy.1, hall y hy⟩) hae')
  obtain ⟨y, ⟨_, hyb⟩, hy0⟩ := hex
  have hlt := hδg hyb; rw [Real.dist_eq, hy0, zero_sub, abs_neg] at hlt; exact lt_irrefl _ hlt

/-- Completeness of `TauCeti.PDE.dirichletSineMode` in $L^1((0, 1))$: any function integrable on
$(0, 1)$ that is orthogonal to every Dirichlet sine mode vanishes almost everywhere on $(0, 1)$. -/
theorem ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume)
    (h : ∀ k : ℕ, ∫ u in (0 : ℝ)..1, dirichletSineMode k u * f u = 0) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
  have hf_i : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hf
  let F₁ : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, f t
  have hF₁_cont : ContinuousOn F₁ (Icc (0 : ℝ) 1) := by
    simpa [F₁, uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' hf_i
      (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  let C : ℝ := ∫ s in (0 : ℝ)..1, F₁ s
  let F₂ : ℝ → ℝ := fun u ↦ (∫ s in (0 : ℝ)..u, F₁ s) - u * C
  have hF₁_i : IntervalIntegrable F₁ volume 0 1 := hF₁_cont.intervalIntegrable_of_Icc zero_le_one
  have hF₂_cont : ContinuousOn F₂ (Icc (0 : ℝ) 1) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hF₁_i
      (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    rw [uIcc_of_le zero_le_one] at hprim; exact hprim.sub (continuousOn_id.mul continuousOn_const)
  have hF₂_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F₂ (F₁ u - C) u := fun u hu ↦
    (intervalIntegral.integral_hasDerivAt_right
      (hF₁_i.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hu)))
      ((hF₁_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hF₁_cont.continuousAt (Icc_mem_nhds hu.1 hu.2))).sub
      (by simpa using (hasDerivAt_id u).mul_const C)
  have hF₂_lp : MemLp F₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_two_Ioo_of_continuousOn hF₂_cont
  have hF₂_orth : ∀ k : ℕ, ∫ u in (0 : ℝ)..1, dirichletSineMode k u * F₂ u = 0 := fun k ↦ by
    set freq : ℝ := ((k : ℝ) + 1) * π; have hfreq : 0 < freq := by positivity
    have hcos_c : Continuous (fun u : ℝ ↦ Real.cos (freq * u)) := by fun_prop
    let v : ℝ → ℝ := fun u ↦ -Real.cos (freq * u) / freq
    have hv_deriv : ∀ u, HasDerivAt v (dirichletSineMode k u) u := fun u ↦
      (((Real.hasDerivAt_cos (freq * u)).comp u
        (by simpa using (hasDerivAt_id u).const_mul freq)).neg.div_const freq).congr_deriv (by
          rw [dirichletSineMode_apply]; simp only [freq]; field_simp [hfreq.ne'])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := F₂) (v := v) (u' := fun u ↦ F₁ u - C) (v' := dirichletSineMode k)
      (by rwa [uIcc_of_le zero_le_one]) (fun u _ ↦ (hv_deriv u).continuousAt.continuousWithinAt)
      (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hF₂_deriv)
      (fun u _ ↦ hv_deriv u) (hF₁_i.sub intervalIntegrable_const)
      ((isDirichletTestFun_dirichletSineMode k).1.continuous.intervalIntegrable 0 1)
    rw [show ∫ u in (0 : ℝ)..1, dirichletSineMode k u * F₂ u =
          ∫ u in (0 : ℝ)..1, F₂ u * dirichletSineMode k u by congr 1 with u; ring,
      hibp, show F₂ 0 = 0 by simp [F₂], show F₂ 1 = 0 by simp [F₂, C],
      zero_mul, zero_mul, sub_self, zero_sub, neg_eq_zero]
    have hcos_prim : ∀ a : ℝ, ∫ u in a..1, Real.cos (freq * u) = -dirichletSineMode k a / freq :=
      fun a ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.sin (freq * x) / freq)
          (fun u _ ↦ (((Real.hasDerivAt_sin (freq * u)).comp u
            (by simpa using (hasDerivAt_id u).const_mul freq)).div_const freq).congr_deriv
            (by field_simp [hfreq.ne'])) (hcos_c.intervalIntegrable a 1),
          show Real.sin (freq * 1) = 0 by
            rw [mul_one]; simp only [freq]; exact_mod_cast Real.sin_nat_mul_pi (k + 1),
          zero_div, zero_sub, dirichletSineMode_apply, neg_div]
    have hF₁_cos : ∫ u in (0 : ℝ)..1, Real.cos (freq * u) * F₁ u = 0 := by
      rw [integral_mul_primitive_eq hf hcos_c.continuousOn]
      simp_rw [hcos_prim, show ∀ t, -dirichletSineMode k t / freq * f t =
        (-freq⁻¹) * (dirichletSineMode k t * f t) by intro t; ring]
      rw [intervalIntegral.integral_const_mul, h k, mul_zero]
    have hsplit : (fun u ↦ (F₁ u - C) * v u) =
        fun u ↦ -freq⁻¹ * (Real.cos (freq * u) * F₁ u) + C / freq * Real.cos (freq * u) := by
      ext u; simp only [v]; ring
    rw [show ∫ u in (0 : ℝ)..1, (F₁ u - C) * v u =
          -freq⁻¹ * (∫ u in (0 : ℝ)..1, Real.cos (freq * u) * F₁ u) +
            C / freq * (∫ u in (0 : ℝ)..1, Real.cos (freq * u)) by
          rw [hsplit, intervalIntegral.integral_add
            ((show IntervalIntegrable (fun u ↦ Real.cos (freq * u) * F₁ u) volume 0 1 from
              (hcos_c.continuousOn.mul hF₁_cont).intervalIntegrable_of_Icc zero_le_one).const_mul _)
            ((hcos_c.intervalIntegrable 0 1).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul],
      hF₁_cos, hcos_prim 0, dirichletSineMode_apply]; simp
  have hF₂_zero := eq_zero_on_Ioo_of_continuousOn_of_ae_eq_zero hF₂_cont
    (ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero hF₂_lp hF₂_orth)
  have hF₁_const : ∀ u ∈ Ioo (0 : ℝ) 1, F₁ u = C := fun u hu ↦ by
    linarith [(hF₂_deriv u hu).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hF₂_zero))]
  have hC0 : C = 0 := by
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ (hF₁_const x hx).symm))
      (by simpa [F₁] using (hF₁_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left hle_nhds)
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrableOn
    fun φ hφ _ hφs ↦ by
    have hsupp : ∀ t ∉ Ioo (0 : ℝ) 1, φ t = 0 := fun t ht ↦ by
      by_contra hne; exact ht (hφs (subset_tsupport φ hne))
    have hφ1 : φ 1 = 0 := hsupp 1 (fun h ↦ lt_irrefl _ h.2)
    rw [show ∫ t, φ t • f t = ∫ t in (0 : ℝ)..1, φ t * f t by
      rw [intervalIntegral_zero_one_eq_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1 with t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht, hsupp]]
    have hFub := integral_mul_primitive_eq hf (hφ.continuous_deriv (by simp)).continuousOn
    have hprim_φ : ∀ t : ℝ, ∫ u in t..1, deriv φ u = -φ t := fun t ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hφ.differentiable (by simp) u).hasDerivAt)
        ((hφ.continuous_deriv (by simp)).intervalIntegrable t 1), hφ1, zero_sub]
    simp_rw [hprim_φ, neg_mul, intervalIntegral.integral_neg] at hFub
    have hlhs0 : ∫ u in (0 : ℝ)..1, deriv φ u * F₁ u = 0 := by
      rw [intervalIntegral_zero_one_eq_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [(hF₁_const u hu).trans hC0, mul_zero]
    linarith
  change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), f x = 0
  rwa [ae_restrict_iff' measurableSet_Ioo]

end DirichletSineBasis

end TauCeti.PDE
