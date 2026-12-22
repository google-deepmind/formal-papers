module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Disk Growth Classes $\mathcal{S}_M$ of Analytic Functions

This module defines the Borwein--Erdélyi--Kós disk growth class $\mathcal{S}_M$ of functions
analytic on the open unit disk $D(0, 1) \subset \mathbb{C}$ satisfying
$\|f(z)\| \le M / (1 - \|z\|)$ for all $z \in D(0, 1)$, together with monotonicity, scaling,
radial dilation invariance, polynomial membership from uniform coefficient bounds, and concrete
bounded and singular witnesses.

## Main declarations

* `Complex.IsDiskGrowth`, `Complex.isDiskGrowth_def`, `Complex.isDiskGrowth_iff`: predicate
  characterizing $\mathcal{S}_M$.
* `Complex.IsDiskGrowth.analyticOnNhd`, `Complex.IsDiskGrowth.norm_le`,
  `Complex.IsDiskGrowth.nonneg`, `Complex.IsDiskGrowth.norm_zero_le`,
  `Complex.IsDiskGrowth.mono`, `Complex.IsDiskGrowth.const_mul`, `Complex.IsDiskGrowth.div_const`,
  `Complex.IsDiskGrowth.comp_mul_of_norm_le_one`: structural and scaling properties of
  $\mathcal{S}_M$.
* `Polynomial.isDiskGrowth_of_coeff_norm_le`: every complex polynomial whose coefficients have
  norm at most $M \ge 0$ lies in $\mathcal{S}_M$.
* `Complex.isDiskGrowth_one`, `Complex.isDiskGrowth_inv_one_sub`: constant and singular-boundary
  witnesses in $\mathcal{S}_1$.

## References

* Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*,
  arXiv:2409.09553 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set

namespace Complex

/-- A function `f : ℂ → ℂ` belongs to the disk growth class `𝒮_M` (`Complex.IsDiskGrowth M f`)
if it is analytic on the open unit disk `Metric.ball 0 1` and satisfies
`‖f z‖ ≤ M / (1 - ‖z‖)` for every `z ∈ Metric.ball 0 1`. -/
def IsDiskGrowth (M : ℝ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f (ball 0 1) ∧ ∀ z ∈ ball 0 1, ‖f z‖ ≤ M / (1 - ‖z‖)

/-- Unfolding equation for `Complex.IsDiskGrowth`. -/
theorem isDiskGrowth_def (M : ℝ) (f : ℂ → ℂ) :
    IsDiskGrowth M f =
      (AnalyticOnNhd ℂ f (ball 0 1) ∧ ∀ z ∈ ball 0 1, ‖f z‖ ≤ M / (1 - ‖z‖)) := rfl

/-- Membership characterization for `Complex.IsDiskGrowth`. -/
@[simp, grind =]
theorem isDiskGrowth_iff {M : ℝ} {f : ℂ → ℂ} :
    IsDiskGrowth M f ↔
      AnalyticOnNhd ℂ f (ball 0 1) ∧ ∀ z ∈ ball 0 1, ‖f z‖ ≤ M / (1 - ‖z‖) := Iff.rfl

namespace IsDiskGrowth

/-- Analyticity on the open unit disk from `Complex.IsDiskGrowth`. -/
theorem analyticOnNhd {M : ℝ} {f : ℂ → ℂ} (hf : IsDiskGrowth M f) :
    AnalyticOnNhd ℂ f (ball 0 1) := hf.1

/-- Pointwise growth bound on the open unit disk from `Complex.IsDiskGrowth`. -/
theorem norm_le {M : ℝ} {f : ℂ → ℂ} (hf : IsDiskGrowth M f) {z : ℂ} (hz : z ∈ ball 0 1) :
    ‖f z‖ ≤ M / (1 - ‖z‖) := hf.2 z hz

/-- Every inhabited disk growth class has nonnegative parameter `0 ≤ M`. -/
theorem nonneg {M : ℝ} {f : ℂ → ℂ} (hf : IsDiskGrowth M f) : 0 ≤ M := by
  have h0 := hf.2 0 (by simp)
  simpa using (norm_nonneg (f 0)).trans h0

/-- At the origin, `‖f 0‖ ≤ M`. -/
theorem norm_zero_le {M : ℝ} {f : ℂ → ℂ} (hf : IsDiskGrowth M f) : ‖f 0‖ ≤ M := by
  simpa using hf.2 0 (by simp)

/-- Monotonicity of `Complex.IsDiskGrowth` in the constant `M`. -/
theorem mono {M M' : ℝ} {f : ℂ → ℂ} (hf : IsDiskGrowth M f) (hMM' : M ≤ M') :
    IsDiskGrowth M' f := by
  refine ⟨hf.1, fun z hz ↦ (hf.2 z hz).trans ?_⟩
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  exact div_le_div_of_nonneg_right hMM' h1z.le

/-- Multiplication by a complex scalar `c` maps `𝒮_M` into `𝒮_{‖c‖ * M}`. -/
theorem const_mul {M : ℝ} {f : ℂ → ℂ} (hf : IsDiskGrowth M f) (c : ℂ) :
    IsDiskGrowth (‖c‖ * M) (fun z ↦ c * f z) := by
  refine ⟨fun z hz ↦ analyticAt_const.mul (hf.1 z hz), fun z hz ↦ ?_⟩
  have hbound := mul_le_mul_of_nonneg_left (hf.2 z hz) (norm_nonneg c)
  simpa [norm_mul, mul_div_assoc'] using hbound

/-- Dividing by a positive real `M > 0` maps `𝒮_M` into `𝒮_1`. -/
theorem div_const {M : ℝ} {f : ℂ → ℂ} (hf : IsDiskGrowth M f) (hM : 0 < M) :
    IsDiskGrowth 1 (fun z ↦ f z / (M : ℂ)) := by
  refine ⟨fun z hz ↦ (hf.1 z hz).div analyticAt_const (Complex.ofReal_ne_zero.mpr hM.ne'),
    fun z hz ↦ ?_⟩
  rw [norm_div, Complex.norm_of_nonneg hM.le, div_le_iff₀ hM]
  have hle := hf.2 z hz
  rwa [one_div, mul_comm, ← div_eq_mul_inv]

/-- Dilating by `r : ℂ` with `‖r‖ ≤ 1` preserves `Complex.IsDiskGrowth M`. -/
theorem comp_mul_of_norm_le_one {M : ℝ} {f : ℂ → ℂ} (hf : IsDiskGrowth M f) {r : ℂ}
    (hr : ‖r‖ ≤ 1) : IsDiskGrowth M (fun z ↦ f (r * z)) := by
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, r * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    calc
      ‖r * z‖ = ‖r‖ * ‖z‖ := norm_mul r z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg z)
      _ < 1 := by simpa using hz
  refine ⟨fun z hz ↦ (hf.1 (r * z) (hmaps z hz)).comp (analyticAt_const.mul analyticAt_id),
    fun z hz ↦ ?_⟩
  have hM : 0 ≤ M := hf.nonneg
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hrz_le : ‖r * z‖ ≤ ‖z‖ := by
    simpa [norm_mul] using mul_le_mul_of_nonneg_right hr (norm_nonneg z)
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  exact (hf.2 (r * z) (hmaps z hz)).trans
    (div_le_div_of_nonneg_left hM h1z (by linarith))

end IsDiskGrowth

/-- Active bounded witness: the constant function `1` lies in `𝒮_1`. -/
theorem isDiskGrowth_one : IsDiskGrowth 1 (fun _ : ℂ ↦ 1) := by
  refine ⟨analyticOnNhd_const, fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  rw [norm_one]
  exact (one_le_div h1z).mpr (by linarith [norm_nonneg z])

/-- Active singular-boundary witness: `z ↦ (1 - z)⁻¹` lies in `𝒮_1` despite having a pole at
`z = 1` on the boundary circle. -/
theorem isDiskGrowth_inv_one_sub : IsDiskGrowth 1 (fun z : ℂ ↦ (1 - z)⁻¹) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hne : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [mem_ball_zero_iff, hz1, norm_one] at hz
      exact lt_irrefl 1 hz
    exact (analyticAt_const.sub analyticAt_id).inv hne
  · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
    have hsub : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
    rw [norm_inv, one_div]
    exact inv_anti₀ h1z hsub

end Complex

namespace Polynomial

/-- Every complex polynomial `p : ℂ[X]` whose coefficients satisfy `‖p.coeff j‖ ≤ M` for all
`j` (with `0 ≤ M`) belongs to `Complex.IsDiskGrowth M (fun z ↦ p.eval z)`. -/
theorem isDiskGrowth_of_coeff_norm_le {p : ℂ[X]} {M : ℝ} (hM : 0 ≤ M)
    (hup : ∀ j, ‖p.coeff j‖ ≤ M) : Complex.IsDiskGrowth M (fun z ↦ p.eval z) := by
  refine ⟨(AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ _), fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  calc
    ‖p.eval z‖ = ‖∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i‖ := by
      rw [eval_eq_sum_range]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * ‖z‖ ^ i := by simp [norm_pow]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), M * ‖z‖ ^ i := by gcongr with i; exact hup i
    _ = M * ∑ i ∈ Finset.range (p.natDegree + 1), ‖z‖ ^ i := by rw [← Finset.mul_sum]
    _ = M * ((‖z‖ ^ (p.natDegree + 1) - 1) / (‖z‖ - 1)) := by rw [geom_sum_eq hz_lt.ne]
    _ = M * ((1 - ‖z‖ ^ (p.natDegree + 1)) / (1 - ‖z‖)) := by
      congr 1; field_simp [h1z.ne', sub_ne_zero.mpr hz_lt.ne]; ring
    _ ≤ M * (1 / (1 - ‖z‖)) := by
      gcongr; linarith [pow_nonneg (norm_nonneg z) (p.natDegree + 1)]
    _ = M / (1 - ‖z‖) := by ring

end Polynomial
