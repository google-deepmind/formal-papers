module

public import PaperLib.Analysis.BoundedVariation.VectorInterval.Basic

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Weak-$*$ Sequential Compactness and Strict Topology in `VectorIntervalBV`

Develops the weak-$*$ and strict topologies on `MeasureTheory.VectorIntervalBV a b E`, proves
strong $L^2((a, b); E)$ convergence of bounded weak-$*$ convergent sequences, establishes weak-$*$
lower semicontinuity of total variation and the BV norm, proves the Banach-space sequential
compactness theorem `exists_subseq_tendstoWeakStarBV_of_bounded` via Helly's selection theorem on
cumulative primitives and vector Riesz–Markov–Kakutani weak-$*$ compactness, and exhibits
concrete non-vacuity and strict-vs-weak-$*$ separation witnesses on $(0, 1)$ and $\mathbb{R}^2$.

## Main declarations

- `MeasureTheory.VectorIntervalBV.TendstoWeakStarBV`,
  `MeasureTheory.VectorIntervalBV.strictDist`,
  `MeasureTheory.VectorIntervalBV.TendstoStrictBV`,
  `MeasureTheory.VectorIntervalBV.tendstoWeakStarBV_of_tendsto_toL1_of_bounded`:
  weak-$*$ and strict convergence notions on `VectorIntervalBV a b E`.
- `MeasureTheory.VectorIntervalBV.tendsto_toLp2_of_tendstoWeakStarBV_of_bounded`:
  strong convergence in $L^2((a, b); E)$ for BV-bounded weak-$*$ convergent sequences.
- `MeasureTheory.VectorIntervalBV.norm_derivMeasure_le_liminf_of_tendstoWeakStarBV`,
  `MeasureTheory.VectorIntervalBV.norm_le_liminf_of_tendstoWeakStarBV`:
  weak-$*$ lower semicontinuity of total variation and the BV norm.
- `MeasureTheory.VectorIntervalBV.exists_subseq_tendstoWeakStarBV_of_bounded`:
  weak-$*$ and strong-$L^2$ sequential compactness of BV-bounded sequences in finite dimensions.
- `MeasureTheory.VectorIntervalBV.exists_jumpIndicator_operatorB_witness_Ioo`,
  `MeasureTheory.VectorIntervalBV.exists_tendstoWeakStarBV_not_tendstoStrictBV_Ioo`:
  non-vacuity and strict-vs-weak-$*$ separation witnesses on $(0, 1) \times \mathbb{R}^2$.

## References

* Philip Trautmann, Daniel Walter, *A fast Primal-Dual-Active-Jump method for minimization in
  $\operatorname{BV}((0,T);\mathbb{R}^d)$*, arXiv:2106.00633 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology Distributions InnerProductSpace

namespace MeasureTheory.VectorIntervalBV

/-! ### 1. Weak-$*$ and strict convergence in `VectorIntervalBV a b E` -/

section Topologies

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak-$*$ convergence in `VectorIntervalBV a b E`: `u k → u₀` in $L^1((a, b); E)$ and
`(u k).derivMeasure ⇀* u₀.derivMeasure` against $C_0((a, b), E)$. -/
def TendstoWeakStarBV (u : ℕ → VectorIntervalBV a b E) (u₀ : VectorIntervalBV a b E) : Prop :=
  Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0) ∧
    VectorMeasure.TendstoWeakStar (fun k ↦ (u k).derivMeasure) u₀.derivMeasure

theorem tendstoWeakStarBV_def (u : ℕ → VectorIntervalBV a b E) (u₀ : VectorIntervalBV a b E) :
    TendstoWeakStarBV u u₀ =
      (Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0) ∧
        VectorMeasure.TendstoWeakStar (fun k ↦ (u k).derivMeasure) u₀.derivMeasure) := by rfl

@[simp, grind =]
theorem tendstoWeakStarBV_iff {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E} :
    TendstoWeakStarBV u u₀ ↔
      Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0) ∧
        VectorMeasure.TendstoWeakStar (fun k ↦ (u k).derivMeasure) u₀.derivMeasure := by rfl

/-- Extract $L^1$-norm convergence from `TendstoWeakStarBV`. -/
theorem TendstoWeakStarBV.tendsto_toL1_norm {u : ℕ → VectorIntervalBV a b E}
    {u₀ : VectorIntervalBV a b E} (h : TendstoWeakStarBV u u₀) :
    Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0) :=
  (tendstoWeakStarBV_iff.mp h).1

/-- Extract $L^1$ convergence from `TendstoWeakStarBV`. -/
theorem TendstoWeakStarBV.tendsto_toL1 {u : ℕ → VectorIntervalBV a b E}
    {u₀ : VectorIntervalBV a b E} (h : TendstoWeakStarBV u u₀) :
    Tendsto (fun k ↦ (u k).toL1) atTop (𝓝 u₀.toL1) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr h.tendsto_toL1_norm

/-- Extract weak-$*$ convergence of distributional derivatives from `TendstoWeakStarBV`. -/
theorem TendstoWeakStarBV.tendstoWeakStar_derivMeasure {u : ℕ → VectorIntervalBV a b E}
    {u₀ : VectorIntervalBV a b E} (h : TendstoWeakStarBV u u₀) :
    VectorMeasure.TendstoWeakStar (fun k ↦ (u k).derivMeasure) u₀.derivMeasure :=
  (tendstoWeakStarBV_iff.mp h).2

/-- Passing along a map tending to `atTop` preserves `TendstoWeakStarBV`. -/
theorem TendstoWeakStarBV.comp {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E}
    (h : TendstoWeakStarBV u u₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoWeakStarBV (u ∘ φ) u₀ :=
  tendstoWeakStarBV_iff.mpr ⟨h.tendsto_toL1_norm.comp hφ, h.tendstoWeakStar_derivMeasure.comp hφ⟩

/-- `TendstoWeakStarBV` implies convergence of integral mean values. -/
theorem TendstoWeakStarBV.tendsto_meanValue {u : ℕ → VectorIntervalBV a b E}
    {u₀ : VectorIntervalBV a b E} (h : TendstoWeakStarBV u u₀) :
    Tendsto (fun k ↦ (u k).meanValue) atTop (𝓝 u₀.meanValue) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_bd : ∀ k : ℕ, ‖(u k).meanValue - u₀.meanValue‖ ≤ |(b - a)⁻¹| * ‖(u k).toL1 - u₀.toL1‖ :=
    fun k ↦ by
      rw [← meanValue_sub, ← toL1_sub]
      exact norm_meanValue_le_toL1 (u k - u₀)
  have h_lim := tendsto_const_nhds.mul h.tendsto_toL1_norm (a := |(b - a)⁻¹|)
  rw [mul_zero] at h_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
    (fun _ ↦ norm_nonneg _) h_bd

section AlgebraicWeakStar

variable [CompleteSpace E]

/-- `TendstoWeakStarBV` is preserved under addition. -/
theorem TendstoWeakStarBV.add {u v : ℕ → VectorIntervalBV a b E}
    {u₀ v₀ : VectorIntervalBV a b E}
    (hu : TendstoWeakStarBV u u₀) (hv : TendstoWeakStarBV v v₀) :
    TendstoWeakStarBV (fun k ↦ u k + v k) (u₀ + v₀) := by
  refine tendstoWeakStarBV_iff.mpr ⟨?_, ?_⟩
  · have h_bd : ∀ k, ‖(u k + v k).toL1 - (u₀ + v₀).toL1‖ ≤
        ‖(u k).toL1 - u₀.toL1‖ + ‖(v k).toL1 - v₀.toL1‖ := fun k ↦ by
      rw [toL1_add, toL1_add, show (u k).toL1 + (v k).toL1 - (u₀.toL1 + v₀.toL1) =
        ((u k).toL1 - u₀.toL1) + ((v k).toL1 - v₀.toL1) by abel]
      exact norm_add_le _ _
    have h_lim := hu.tendsto_toL1_norm.add hv.tendsto_toL1_norm
    rw [add_zero] at h_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
      (fun _ ↦ norm_nonneg _) h_bd
  · rw [VectorMeasure.tendstoWeakStar_iff]
    intro φ
    simp_rw [derivMeasure_add, VectorMeasure.toC0Dual_add, add_apply]
    exact (VectorMeasure.tendstoWeakStar_iff.mp hu.tendstoWeakStar_derivMeasure φ).add
      (VectorMeasure.tendstoWeakStar_iff.mp hv.tendstoWeakStar_derivMeasure φ)

/-- `TendstoWeakStarBV` is preserved under negation. -/
theorem TendstoWeakStarBV.neg {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E}
    (hu : TendstoWeakStarBV u u₀) : TendstoWeakStarBV (fun k ↦ -u k) (-u₀) := by
  refine tendstoWeakStarBV_iff.mpr ⟨?_, ?_⟩
  · have h_eq : ∀ k, ‖(-u k).toL1 - (-u₀).toL1‖ = ‖(u k).toL1 - u₀.toL1‖ := fun k ↦ by
      rw [toL1_neg, toL1_neg, show -(u k).toL1 - -u₀.toL1 = -((u k).toL1 - u₀.toL1) by abel,
        norm_neg]
    simp_rw [h_eq]; exact hu.tendsto_toL1_norm
  · rw [VectorMeasure.tendstoWeakStar_iff]
    intro φ
    simp_rw [derivMeasure_neg, VectorMeasure.toC0Dual_neg, neg_apply]
    exact (VectorMeasure.tendstoWeakStar_iff.mp hu.tendstoWeakStar_derivMeasure φ).neg

/-- `TendstoWeakStarBV` is preserved under subtraction. -/
theorem TendstoWeakStarBV.sub {u v : ℕ → VectorIntervalBV a b E}
    {u₀ v₀ : VectorIntervalBV a b E}
    (hu : TendstoWeakStarBV u u₀) (hv : TendstoWeakStarBV v v₀) :
    TendstoWeakStarBV (fun k ↦ u k - v k) (u₀ - v₀) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- `TendstoWeakStarBV` is preserved under real scalar multiplication. -/
theorem TendstoWeakStarBV.smul {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E}
    (c : ℝ) (hu : TendstoWeakStarBV u u₀) : TendstoWeakStarBV (fun k ↦ c • u k) (c • u₀) := by
  refine tendstoWeakStarBV_iff.mpr ⟨?_, ?_⟩
  · have h_eq : ∀ k, ‖(c • u k).toL1 - (c • u₀).toL1‖ = ‖c‖ * ‖(u k).toL1 - u₀.toL1‖ := fun k ↦ by
      rw [toL1_smul, toL1_smul, ← smul_sub, norm_smul]
    simp_rw [h_eq]
    simpa only [mul_zero] using tendsto_const_nhds.mul hu.tendsto_toL1_norm
  · rw [VectorMeasure.tendstoWeakStar_iff]
    intro φ
    simp_rw [derivMeasure_smul, VectorMeasure.toC0Dual_smul, smul_apply, smul_eq_mul]
    exact tendsto_const_nhds.mul
      (VectorMeasure.tendstoWeakStar_iff.mp hu.tendstoWeakStar_derivMeasure φ)

/-- Convergence in $L^1((a, b); E)$ together with a uniform total-variation bound on `derivMeasure`
implies weak-$*$ BV convergence `TendstoWeakStarBV u u₀`. -/
theorem tendstoWeakStarBV_of_tendsto_toL1_of_bounded {u : ℕ → VectorIntervalBV a b E}
    {u₀ : VectorIntervalBV a b E} {M : ℝ}
    (hL1 : Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0))
    (hbdd : ∀ k, ‖(u k).derivMeasure‖ ≤ M) :
    TendstoWeakStarBV u u₀ := by
  refine tendstoWeakStarBV_iff.mpr ⟨hL1, VectorMeasure.tendstoWeakStar_iff.mpr fun ψ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := max M ‖u₀.derivMeasure‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨φ, hφ_dist⟩ := Metric.denseRange_iff.mp
    (denseRange_testToC0Ioo (a := a) (b := b) (E := E)) ψ (ε / (3 * C)) (by positivity)
  have h_test_lim : Tendsto (fun k ↦ VectorMeasure.toC0Dual (u k).derivMeasure (testToC0Ioo φ))
      atTop (𝓝 (VectorMeasure.toC0Dual u₀.derivMeasure (testToC0Ioo φ))) := by
    have hd_cont : Continuous (deriv (φ : ℝ → E)) := φ.contDiff.continuous_deriv (by simp)
    obtain ⟨Cφ, hCφ⟩ := hd_cont.bounded_above_of_compact_support φ.hasCompactSupport.deriv
    have h_diff_le : ∀ k : ℕ,
        |VectorMeasure.toC0Dual (u k).derivMeasure (testToC0Ioo φ) -
          VectorMeasure.toC0Dual u₀.derivMeasure (testToC0Ioo φ)| ≤
          max Cφ 0 * ‖(u k).toL1 - u₀.toL1‖ := fun k ↦ by
      have h1 := (u k).hasVectorDistributionalDeriv_derivMeasure.integral_eq φ
      have h0 := u₀.hasVectorDistributionalDeriv_derivMeasure.integral_eq φ
      have h_eq : VectorMeasure.toC0Dual (u k).derivMeasure (testToC0Ioo φ) -
            VectorMeasure.toC0Dual u₀.derivMeasure (testToC0Ioo φ) =
          -(∫ t in Ioo a b, ⟪(u k - u₀) t, deriv φ t⟫_ℝ) := by
        have hk : VectorMeasure.toC0Dual (u k).derivMeasure (testToC0Ioo φ) =
            -∫ t in Ioo a b, ⟪u k t, deriv φ t⟫_ℝ := neg_eq_iff_eq_neg.mp h1.symm
        have h₀ : VectorMeasure.toC0Dual u₀.derivMeasure (testToC0Ioo φ) =
            -∫ t in Ioo a b, ⟪u₀ t, deriv φ t⟫_ℝ := neg_eq_iff_eq_neg.mp h0.symm
        rw [hk, h₀, neg_sub_neg, ← neg_sub]
        congr 1
        have h_sub : (fun t ↦ ⟪(u k - u₀) t, deriv φ t⟫_ℝ) =ᵐ[volume.restrict (Ioo a b)]
            fun t ↦ ⟪u k t, deriv φ t⟫_ℝ - ⟪u₀ t, deriv φ t⟫_ℝ :=
          (coeFn_sub (u k) u₀).mono fun t ht ↦ by dsimp only; rw [ht, Pi.sub_apply, inner_sub_left]
        rw [integral_congr_ae h_sub]
        have hi1 : IntegrableOn (fun t ↦ ⟪u k t, deriv φ t⟫_ℝ) (Ioo a b) volume :=
          Integrable.mono' ((u k).integrableOn.norm.const_mul (max Cφ 0))
            ((u k).integrableOn.aestronglyMeasurable.inner hd_cont.aestronglyMeasurable)
            (ae_of_all _ fun t ↦ by
              rw [Real.norm_eq_abs, mul_comm]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((hCφ t).trans (le_max_left _ _)) (norm_nonneg _)))
        have hi0 : IntegrableOn (fun t ↦ ⟪u₀ t, deriv φ t⟫_ℝ) (Ioo a b) volume :=
          Integrable.mono' (u₀.integrableOn.norm.const_mul (max Cφ 0))
            (u₀.integrableOn.aestronglyMeasurable.inner hd_cont.aestronglyMeasurable)
            (ae_of_all _ fun t ↦ by
              rw [Real.norm_eq_abs, mul_comm]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((hCφ t).trans (le_max_left _ _)) (norm_nonneg _)))
        exact (integral_sub hi1 hi0).symm
      rw [h_eq, abs_neg, ← Real.norm_eq_abs, ← toL1_sub, L1.norm_eq_integral_norm,
        ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono ?_
        ((u k - u₀).integrableOn.norm.const_mul (max Cφ 0)) fun t ↦ ?_)
      · exact Integrable.mono' ((u k - u₀).integrableOn.norm.const_mul (max Cφ 0))
          (((u k - u₀).integrableOn.aestronglyMeasurable.inner
            hd_cont.aestronglyMeasurable).norm)
          (ae_of_all _ fun t ↦ by
            rw [norm_norm, Real.norm_eq_abs, mul_comm]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left ((hCφ t).trans (le_max_left _ _)) (norm_nonneg _)))
      · rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hCφ t).trans (le_max_left _ _)) (norm_nonneg _))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_mul := tendsto_const_nhds.mul hL1 (a := max Cφ 0)
    rw [mul_zero] at h_mul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_mul
      (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa only [Real.norm_eq_abs] using h_diff_le k)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_test_lim (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h_err1 : |VectorMeasure.toC0Dual (u k).derivMeasure (ψ - testToC0Ioo φ)| < ε / 3 := by
    calc |VectorMeasure.toC0Dual (u k).derivMeasure (ψ - testToC0Ioo φ)|
        ≤ ‖VectorMeasure.toC0Dual (u k).derivMeasure‖ * ‖ψ - testToC0Ioo φ‖ :=
          (VectorMeasure.toC0Dual (u k).derivMeasure).le_opNorm _
      _ = ‖(u k).derivMeasure‖ * dist ψ (testToC0Ioo φ) := by
          rw [VectorMeasure.norm_toC0Dual, dist_eq_norm]
      _ ≤ M * dist ψ (testToC0Ioo φ) := mul_le_mul_of_nonneg_right (hbdd k) dist_nonneg
      _ < C * (ε / (3 * C)) := by
          rcases eq_or_lt_of_le (le_trans (norm_nonneg _) (hbdd k)) with h0 | hpos
          · have hM0 : M = 0 := by linarith [norm_nonneg (u k).derivMeasure, hbdd k]
            rw [hM0, zero_mul]; positivity
          · exact mul_lt_mul' (by dsimp only [C]; linarith [le_max_left M ‖u₀.derivMeasure‖])
              hφ_dist dist_nonneg hC
      _ = ε / 3 := by field_simp [hC.ne']
  have h_err3 : |VectorMeasure.toC0Dual u₀.derivMeasure (ψ - testToC0Ioo φ)| < ε / 3 := by
    calc |VectorMeasure.toC0Dual u₀.derivMeasure (ψ - testToC0Ioo φ)|
        ≤ ‖VectorMeasure.toC0Dual u₀.derivMeasure‖ * ‖ψ - testToC0Ioo φ‖ :=
          (VectorMeasure.toC0Dual u₀.derivMeasure).le_opNorm _
      _ = ‖u₀.derivMeasure‖ * dist ψ (testToC0Ioo φ) := by
          rw [VectorMeasure.norm_toC0Dual, dist_eq_norm]
      _ ≤ C * dist ψ (testToC0Ioo φ) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C]; linarith [le_max_right M ‖u₀.derivMeasure‖]) dist_nonneg
      _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hφ_dist hC
      _ = ε / 3 := by field_simp [hC.ne']
  have h_err2 : dist (VectorMeasure.toC0Dual (u k).derivMeasure (testToC0Ioo φ))
      (VectorMeasure.toC0Dual u₀.derivMeasure (testToC0Ioo φ)) < ε / 3 := hN k hk
  rw [Real.dist_eq] at h_err2 ⊢
  have h_split : VectorMeasure.toC0Dual (u k).derivMeasure ψ -
        VectorMeasure.toC0Dual u₀.derivMeasure ψ =
      VectorMeasure.toC0Dual (u k).derivMeasure (ψ - testToC0Ioo φ) +
        (VectorMeasure.toC0Dual (u k).derivMeasure (testToC0Ioo φ) -
          VectorMeasure.toC0Dual u₀.derivMeasure (testToC0Ioo φ)) -
        VectorMeasure.toC0Dual u₀.derivMeasure (ψ - testToC0Ioo φ) := by
    simp only [map_sub]; ring
  calc |VectorMeasure.toC0Dual (u k).derivMeasure ψ - VectorMeasure.toC0Dual u₀.derivMeasure ψ|
      ≤ |VectorMeasure.toC0Dual (u k).derivMeasure (ψ - testToC0Ioo φ) +
          (VectorMeasure.toC0Dual (u k).derivMeasure (testToC0Ioo φ) -
            VectorMeasure.toC0Dual u₀.derivMeasure (testToC0Ioo φ))| +
          |VectorMeasure.toC0Dual u₀.derivMeasure (ψ - testToC0Ioo φ)| := by
          rw [h_split]; exact abs_sub _ _
    _ ≤ |VectorMeasure.toC0Dual (u k).derivMeasure (ψ - testToC0Ioo φ)| +
          |VectorMeasure.toC0Dual (u k).derivMeasure (testToC0Ioo φ) -
            VectorMeasure.toC0Dual u₀.derivMeasure (testToC0Ioo φ)| +
          |VectorMeasure.toC0Dual u₀.derivMeasure (ψ - testToC0Ioo φ)| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end AlgebraicWeakStar

/-- Strict metric distance on `VectorIntervalBV a b E`:
`strictDist u v = ‖u.toL1 - v.toL1‖ + |‖u.derivMeasure‖ - ‖v.derivMeasure‖|`. -/
def strictDist (u v : VectorIntervalBV a b E) : ℝ :=
  ‖u.toL1 - v.toL1‖ + |‖u.derivMeasure‖ - ‖v.derivMeasure‖|

theorem strictDist_def (u v : VectorIntervalBV a b E) :
    strictDist u v = ‖u.toL1 - v.toL1‖ + |‖u.derivMeasure‖ - ‖v.derivMeasure‖| := by rfl

@[simp] theorem strictDist_self (u : VectorIntervalBV a b E) : strictDist u u = 0 := by
  simp [strictDist_def]

theorem strictDist_nonneg (u v : VectorIntervalBV a b E) : 0 ≤ strictDist u v :=
  add_nonneg (norm_nonneg _) (abs_nonneg _)

theorem strictDist_comm (u v : VectorIntervalBV a b E) : strictDist u v = strictDist v u := by
  rw [strictDist_def, strictDist_def, norm_sub_rev, abs_sub_comm]

theorem strictDist_triangle (u v w : VectorIntervalBV a b E) :
    strictDist u w ≤ strictDist u v + strictDist v w := by
  rw [strictDist_def, strictDist_def, strictDist_def]
  linarith [norm_sub_le_norm_sub_add_norm_sub u.toL1 v.toL1 w.toL1,
    abs_sub_le ‖u.derivMeasure‖ ‖v.derivMeasure‖ ‖w.derivMeasure‖]

@[simp] theorem strictDist_eq_zero {u v : VectorIntervalBV a b E} :
    strictDist u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ strictDist_self u⟩
  rw [strictDist_def] at h
  have h0 : ‖u.toL1 - v.toL1‖ = 0 := by
    linarith [norm_nonneg (u.toL1 - v.toL1), abs_nonneg (‖u.derivMeasure‖ - ‖v.derivMeasure‖)]
  exact toL1_injective (sub_eq_zero.mp (norm_eq_zero.mp h0))

/-- `strictDist u v ≤ ‖u - v‖`. -/
theorem strictDist_le_norm_sub [CompleteSpace E] (u v : VectorIntervalBV a b E) :
    strictDist u v ≤ ‖u - v‖ := by
  rw [strictDist_def, norm_def, toL1_sub, derivMeasure_sub]
  exact add_le_add le_rfl (abs_norm_sub_norm_le u.derivMeasure v.derivMeasure)

/-- Strict convergence in `VectorIntervalBV a b E`: convergence in $L^1((a, b); E)$ together with
convergence of total variation norms `‖(u k).derivMeasure‖ → ‖u₀.derivMeasure‖`. -/
def TendstoStrictBV (u : ℕ → VectorIntervalBV a b E) (u₀ : VectorIntervalBV a b E) : Prop :=
  Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖(u k).derivMeasure‖) atTop (𝓝 ‖u₀.derivMeasure‖)

theorem tendstoStrictBV_def (u : ℕ → VectorIntervalBV a b E) (u₀ : VectorIntervalBV a b E) :
    TendstoStrictBV u u₀ =
      (Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖(u k).derivMeasure‖) atTop (𝓝 ‖u₀.derivMeasure‖)) := by rfl

@[simp, grind =]
theorem tendstoStrictBV_iff {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E} :
    TendstoStrictBV u u₀ ↔
      Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖(u k).derivMeasure‖) atTop (𝓝 ‖u₀.derivMeasure‖) := by rfl

/-- Characterization of `TendstoStrictBV` by convergence to `0` in `strictDist`. -/
theorem tendstoStrictBV_iff_tendsto_strictDist {u : ℕ → VectorIntervalBV a b E}
    {u₀ : VectorIntervalBV a b E} :
    TendstoStrictBV u u₀ ↔ Tendsto (fun k ↦ strictDist (u k) u₀) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ tendstoStrictBV_iff.mpr ⟨?_, ?_⟩⟩
  · have h2 : Tendsto (fun k ↦ |‖(u k).derivMeasure‖ - ‖u₀.derivMeasure‖|) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (tendstoStrictBV_iff.mp h).2
    simpa only [strictDist_def, add_zero] using (tendstoStrictBV_iff.mp h).1.add h2
  · have h_le : ∀ k, ‖(u k).toL1 - u₀.toL1‖ ≤ strictDist (u k) u₀ := fun k ↦ by
      rw [strictDist_def]; exact le_add_of_nonneg_right (abs_nonneg _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ norm_nonneg _) h_le
  · have h_le : ∀ k, ‖‖(u k).derivMeasure‖ - ‖u₀.derivMeasure‖‖ ≤ strictDist (u k) u₀ :=
      fun k ↦ by rw [strictDist_def, Real.norm_eq_abs]; exact le_add_of_nonneg_left (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ norm_nonneg _) h_le)

/-- Passing along a map tending to `atTop` preserves `TendstoStrictBV`. -/
theorem TendstoStrictBV.comp {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E}
    (h : TendstoStrictBV u u₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoStrictBV (u ∘ φ) u₀ :=
  tendstoStrictBV_iff.mpr
    ⟨(tendstoStrictBV_iff.mp h).1.comp hφ, (tendstoStrictBV_iff.mp h).2.comp hφ⟩

/-- Strict BV convergence implies weak-$*$ BV convergence. -/
theorem TendstoStrictBV.tendstoWeakStarBV [CompleteSpace E] {u : ℕ → VectorIntervalBV a b E}
    {u₀ : VectorIntervalBV a b E} (h : TendstoStrictBV u u₀) : TendstoWeakStarBV u u₀ := by
  obtain ⟨hL1, hTV⟩ := tendstoStrictBV_iff.mp h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTV 1 zero_lt_one
  let M₀ : ℝ≥0 := (Finset.range (N + 1)).sup fun k ↦ ‖(u k).derivMeasure‖₊
  let M : ℝ := max (M₀ : ℝ) (‖u₀.derivMeasure‖ + 1)
  have hbdd : ∀ k : ℕ, ‖(u k).derivMeasure‖ ≤ M := fun k ↦ by
    rcases lt_or_ge k (N + 1) with hk | hk
    · have h_le : ‖(u k).derivMeasure‖₊ ≤ M₀ :=
        Finset.le_sup (f := fun j ↦ ‖(u j).derivMeasure‖₊) (Finset.mem_range.mpr hk)
      exact (NNReal.coe_le_coe.mpr h_le).trans (le_max_left _ _)
    · have h1 := hN k (Nat.le_of_succ_le hk)
      rw [Real.dist_eq, abs_lt] at h1
      exact le_trans (by linarith) (le_max_right _ _)
  exact tendstoWeakStarBV_of_tendsto_toL1_of_bounded hL1 hbdd

/-- Strong norm convergence in `VectorIntervalBV a b E` implies `TendstoStrictBV`. -/
theorem TendstoStrictBV.of_tendsto [CompleteSpace E] {u : ℕ → VectorIntervalBV a b E}
    {u₀ : VectorIntervalBV a b E} (h : Tendsto u atTop (𝓝 u₀)) : TendstoStrictBV u u₀ :=
  tendstoStrictBV_iff_tendsto_strictDist.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_norm_sub_tendsto_zero.mp h) (fun k ↦ strictDist_nonneg (u k) u₀)
      (fun k ↦ strictDist_le_norm_sub (u k) u₀))

end Topologies

/-! ### 2. $L^2$ convergence and weak-$*$ lower semicontinuity -/

section L2AndLSC

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A BV-bounded sequence converging weak-$*$ in `VectorIntervalBV a b E` converges strongly in
$L^2((a, b); E)$ via the $L^1$–$L^\infty$ interpolation bound `‖w‖_{L²}^2 ≤ M_∞ ‖w‖_{L¹}`. -/
theorem tendsto_toLp2_of_tendstoWeakStarBV_of_bounded [CompleteSpace E] (hab : a < b)
    {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E} {M : ℝ}
    (h : TendstoWeakStarBV u u₀) (hbdd : ∀ k, ‖u k‖ ≤ M) :
    Tendsto (fun k ↦ toLp2 hab (u k)) atTop (𝓝 (toLp2 hab u₀)) := by
  let M_inf : ℝ := max 1 (b - a)⁻¹ * (max M 0 + ‖u₀‖) + 1
  have hM_inf : 0 < M_inf := by positivity
  have h_ae : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖(u k - u₀) t‖ ≤ M_inf := fun k ↦ by
    filter_upwards [ae_norm_le_poincare hab (u k - u₀)] with t ht
    have h_norm : ‖(u k - u₀).derivMeasure‖ + ‖(u k - u₀).meanValue‖ ≤ M_inf := by
      calc ‖(u k - u₀).derivMeasure‖ + ‖(u k - u₀).meanValue‖
          ≤ max 1 (b - a)⁻¹ * ‖u k - u₀‖ := norm_derivMeasure_add_norm_meanValue_le hab (u k - u₀)
        _ ≤ max 1 (b - a)⁻¹ * (‖u k‖ + ‖u₀‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (le_max_of_le_left zero_le_one)
        _ ≤ max 1 (b - a)⁻¹ * (max M 0 + ‖u₀‖) := by
            gcongr; exact (hbdd k).trans (le_max_left M 0)
        _ ≤ M_inf := le_add_of_nonneg_right zero_le_one
    exact ht.trans h_norm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h.tendsto_toL1_norm (ε ^ 2 / M_inf) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h_l1 : ‖(u k).toL1 - u₀.toL1‖ < ε ^ 2 / M_inf := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN k hk
  have h_sq : dist (toLp2 hab (u k)) (toLp2 hab u₀) ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖toLp2 hab (u k - u₀)‖ ^ 2
        ≤ M_inf * ‖(u k - u₀).toL1‖ := norm_toLp2_sq_le_of_ae_bound hab (u k - u₀) (h_ae k)
      _ = M_inf * ‖(u k).toL1 - u₀.toL1‖ := by rw [toL1_sub]
      _ < M_inf * (ε ^ 2 / M_inf) := mul_lt_mul_of_pos_left h_l1 hM_inf
      _ = ε ^ 2 := mul_div_cancel₀ _ hM_inf.ne'
  exact (abs_lt_of_sq_lt_sq' h_sq hε.le).2

/-- **Weak-$*$ lower semicontinuity of total variation** in `VectorIntervalBV a b E`. -/
theorem norm_derivMeasure_le_liminf_of_tendstoWeakStarBV
    {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E}
    (h : TendstoWeakStarBV u u₀)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖(u k).derivMeasure‖)) :
    ‖u₀.derivMeasure‖ ≤ liminf (fun k ↦ ‖(u k).derivMeasure‖) atTop :=
  VectorMeasure.norm_le_liminf_of_tendstoWeakStar h.tendstoWeakStar_derivMeasure hbdd

/-- **Weak-$*$ lower semicontinuity of the BV norm** in `VectorIntervalBV a b E`. -/
theorem norm_le_liminf_of_tendstoWeakStarBV
    {u : ℕ → VectorIntervalBV a b E} {u₀ : VectorIntervalBV a b E}
    (h : TendstoWeakStarBV u u₀)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖u k‖)) :
    ‖u₀‖ ≤ liminf (fun k ↦ ‖u k‖) atTop := by
  have hbdd_deriv : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖(u k).derivMeasure‖) :=
    hbdd.mono_le (Eventually.of_forall fun k ↦ norm_derivMeasure_le (u k))
  have h_deriv_lsc := norm_derivMeasure_le_liminf_of_tendstoWeakStarBV h hbdd_deriv
  have h_l1_lim : Tendsto (fun k ↦ ‖(u k).toL1‖) atTop (𝓝 ‖u₀.toL1‖) := h.tendsto_toL1.norm
  refine (le_liminf_iff hbdd.isCoboundedUnder_ge
    (isBoundedUnder_of ⟨0, fun k ↦ by
      rw [norm_def]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)⟩)).mpr fun y hy ↦ ?_
  let δ : ℝ := (‖u₀‖ - y) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h_l1_ev : ∀ᶠ k in atTop, ‖u₀.toL1‖ - δ < ‖(u k).toL1‖ := by
    rw [eventually_atTop]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_l1_lim δ hδ
    exact ⟨N, fun k hk ↦ by have h1 := hN k hk; rw [Real.dist_eq, abs_lt] at h1; linarith⟩
  have h_deriv_ev : ∀ᶠ k in atTop, ‖u₀.derivMeasure‖ - δ < ‖(u k).derivMeasure‖ :=
    eventually_lt_of_lt_liminf (by dsimp [δ]; linarith)
      (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
  filter_upwards [h_l1_ev, h_deriv_ev] with k hk1 hk2
  dsimp [δ] at hk1 hk2
  rw [norm_def] at hy hk1 hk2 ⊢; linarith

end L2AndLSC

/-! ### 3. Weak-$*$ sequential compactness in `VectorIntervalBV a b E` -/

section Compactness

/-- **Banach-space weak-$*$ sequential compactness on `(a, b)`**: for `a < b` and a
finite-dimensional real inner product space `E`, every bounded sequence
`u : ℕ → VectorIntervalBV a b E` (`∀ k, ‖u k‖ ≤ M`) admits a strictly increasing subsequence
`φ : ℕ → ℕ` and a limit `u₀ : VectorIntervalBV a b E` with `‖u₀‖ ≤ M` such that
`TendstoWeakStarBV (u ∘ φ) u₀` and `toLp2 hab (u (φ k)) → toLp2 hab u₀` strongly in
$L^2((a, b); E)$. -/
theorem exists_subseq_tendstoWeakStarBV_of_bounded {a b : ℝ} (hab : a < b) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : ℕ → VectorIntervalBV a b E) {M : ℝ} (hu : ∀ k, ‖u k‖ ≤ M) :
    ∃ (u₀ : VectorIntervalBV a b E) (φ : ℕ → ℕ),
      StrictMono φ ∧ ‖u₀‖ ≤ M ∧ TendstoWeakStarBV (u ∘ φ) u₀ ∧
        Tendsto (fun k ↦ toLp2 hab (u (φ k))) atTop (𝓝 (toLp2 hab u₀)) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hu 0)
  let f : ℕ → ℝ → E := fun k t ↦
    cumulativeMeasure a b (u k).derivMeasure t -
      (cumulativeBV a b (u k).derivMeasure).meanValue + (u k).meanValue
  have hf_ae : ∀ k : ℕ, (u k : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] f k := fun k ↦ by
    have h1 := coeFn_operatorB hab (u k).derivMeasure (u k).meanValue
    rwa [operatorB_derivMeasure_meanValue hab (u k)] at h1
  let B : ℝ := (2 + (b - a)⁻¹) * M
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity [sub_pos.mpr hab]) hM_nn
  have hf_bound : ∀ k t, ‖f k t‖ ≤ B := fun k t ↦ by
    have h1 : ‖cumulativeMeasure a b (u k).derivMeasure t‖ ≤ M :=
      (norm_cumulativeMeasure_le a b _ t).trans ((norm_derivMeasure_le (u k)).trans (hu k))
    have h2 : ‖(cumulativeBV a b (u k).derivMeasure).meanValue‖ ≤ M := by
      calc ‖(cumulativeBV a b (u k).derivMeasure).meanValue‖
          ≤ |(b - a)⁻¹| * ‖(cumulativeBV a b (u k).derivMeasure).toL1‖ := norm_meanValue_le_toL1 _
        _ ≤ |(b - a)⁻¹| * ((b - a) * ‖(u k).derivMeasure‖) := by
            gcongr; simpa only [max_eq_left (sub_nonneg.mpr hab.le)] using
              norm_toL1_cumulativeBV_le a b (u k).derivMeasure
        _ = ‖(u k).derivMeasure‖ := by
            rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr hab)), ← mul_assoc,
              inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul]
        _ ≤ M := (norm_derivMeasure_le (u k)).trans (hu k)
    have h3 : ‖(u k).meanValue‖ ≤ (b - a)⁻¹ * M := by
      calc ‖(u k).meanValue‖ ≤ |(b - a)⁻¹| * ‖(u k).toL1‖ := norm_meanValue_le_toL1 (u k)
        _ = (b - a)⁻¹ * ‖(u k).toL1‖ := by rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
        _ ≤ (b - a)⁻¹ * M := mul_le_mul_of_nonneg_left ((norm_toL1_le (u k)).trans (hu k))
              (inv_nonneg.mpr (sub_pos.mpr hab).le)
    calc ‖f k t‖ ≤ ‖cumulativeMeasure a b (u k).derivMeasure t‖ +
          ‖(cumulativeBV a b (u k).derivMeasure).meanValue‖ + ‖(u k).meanValue‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ M + M + (b - a)⁻¹ * M := by gcongr
      _ = B := by dsimp [B]; ring
  let V : ℝ≥0 := ⟨M, hM_nn⟩
  have hf_var : ∀ k, eVariationOn (f k) (Icc a b) ≤ V := fun k ↦ by
    let c := (u k).meanValue - (cumulativeBV a b (u k).derivMeasure).meanValue
    have hf_eq : f k = (fun y : E ↦ y + c) ∘ cumulativeMeasure a b (u k).derivMeasure := by
      ext t; dsimp [f, c]; abel
    have hed : eVariationOn (f k) (Icc a b) =
        eVariationOn (cumulativeMeasure a b (u k).derivMeasure) (Icc a b) := by
      rw [hf_eq]
      exact eVariationOn.comp_eq_of_edist_eq fun x _ y _ ↦ by simp [eDist_eq_eNorm_sub]
    rw [hed]
    refine (eVariationOn_cumulativeMeasure_le a b (u k).derivMeasure).trans ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((norm_derivMeasure_le (u k)).trans (hu k))
  obtain ⟨φ₁, g, hφ₁, -, hconv, -, -⟩ := BoundedVariationOn.exists_subseq_tendsto_Icc
    (f := f) (a := a) (b := b) (M := B) (V := V) (fun k ↦ hf_bound k a) hf_var
  obtain ⟨q₀, φ₂, hφ₂, hq₀_le, hq₀_ws⟩ :=
    VectorMeasure.exists_subseq_tendstoWeakStar_of_bounded (fun k ↦ (u (φ₁ k)).derivMeasure)
      (M := M) fun k ↦ (norm_derivMeasure_le (u (φ₁ k))).trans (hu (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hconv_φ : ∀ t ∈ Ioo a b, Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 (g t)) := fun t ht ↦
    (hconv t (Ioo_subset_Icc_self ht)).comp hφ₂.tendsto_atTop
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f (φ k)) (volume.restrict (Ioo a b)) := fun k ↦
    (u (φ k)).integrableOn.aestronglyMeasurable.congr (hf_ae (φ k))
  have hg_ae_lim : ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 (g t)) :=
    ae_restrict_of_forall_mem measurableSet_Ioo hconv_φ
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hf_meas hg_ae_lim
  have hg_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖g t‖ ≤ B :=
    hg_ae_lim.mono fun t ht ↦
      _root_.le_of_tendsto ht.norm (Eventually.of_forall fun k ↦ hf_bound _ t)
  have hg_int : IntegrableOn g (Ioo a b) volume :=
    Integrable.of_bound hg_meas B hg_bound
  have h_l1_conv : Tendsto (fun k ↦ ∫ t in Ioo a b, ‖f (φ k) t - g t‖) atTop (𝓝 0) := by
    have h_dom : Tendsto (fun k ↦ ∫ t in Ioo a b, ‖f (φ k) t - g t‖) atTop
        (𝓝 (∫ _t in Ioo a b, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B)
        (fun k ↦ ((hf_meas k).sub hg_meas).norm)
        (integrableOn_const measure_Ioo_lt_top.ne) (fun k ↦ hg_bound.mono fun t ht ↦ ?_)
        (hg_ae_lim.mono fun t ht ↦ by
          simpa only [sub_self, norm_zero] using (ht.sub (tendsto_const_nhds (x := g t))).norm)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hf_bound (φ k) t])
    simpa only [integral_zero] using h_dom
  have hg_deriv : HasVectorDistributionalDeriv a b g q₀ := by
    refine hasVectorDistributionalDeriv_iff.mpr ⟨hg_int, fun ψ_test ↦ ?_⟩
    have hd_cont : Continuous (deriv (ψ_test : ℝ → E)) :=
      ψ_test.contDiff.continuous_deriv (by simp)
    obtain ⟨Cψ, hCψ⟩ := hd_cont.bounded_above_of_compact_support ψ_test.hasCompactSupport.deriv
    have h_pair_eq : ∀ k : ℕ, ∫ t in Ioo a b, ⟪f (φ k) t, deriv ψ_test t⟫_ℝ =
        -VectorMeasure.toC0Dual (u (φ k)).derivMeasure (testToC0Ioo ψ_test) := fun k ↦ by
      rw [← (u (φ k)).hasVectorDistributionalDeriv_derivMeasure.integral_eq ψ_test]
      exact integral_congr_ae ((hf_ae (φ k)).symm.mono fun t ht ↦ by dsimp only; rw [ht])
    have h_lhs : Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪f (φ k) t, deriv ψ_test t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪g t, deriv ψ_test t⟫_ℝ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_bd : ∀ k : ℕ, ‖(∫ t in Ioo a b, ⟪f (φ k) t, deriv ψ_test t⟫_ℝ) -
            ∫ t in Ioo a b, ⟪g t, deriv ψ_test t⟫_ℝ‖ ≤
          max Cψ 0 * ∫ t in Ioo a b, ‖f (φ k) t - g t‖ := fun k ↦ by
        have hi1 : IntegrableOn (fun t ↦ ⟪f (φ k) t, deriv ψ_test t⟫_ℝ) (Ioo a b) volume :=
          Integrable.mono' ((Integrable.of_bound (hf_meas k) B
            (ae_of_all _ fun t ↦ hf_bound (φ k) t)).norm.const_mul (max Cψ 0))
            ((hf_meas k).inner hd_cont.aestronglyMeasurable)
            (ae_of_all _ fun t ↦ by
              rw [Real.norm_eq_abs, mul_comm]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((hCψ t).trans (le_max_left _ _)) (norm_nonneg _)))
        have hi0 : IntegrableOn (fun t ↦ ⟪g t, deriv ψ_test t⟫_ℝ) (Ioo a b) volume :=
          Integrable.mono' (hg_int.norm.const_mul (max Cψ 0))
            (hg_meas.inner hd_cont.aestronglyMeasurable)
            (ae_of_all _ fun t ↦ by
              rw [Real.norm_eq_abs, mul_comm]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((hCψ t).trans (le_max_left _ _)) (norm_nonneg _)))
        rw [← integral_sub hi1 hi0, ← integral_const_mul]
        have h_sub : (fun t ↦ ⟪f (φ k) t, deriv ψ_test t⟫_ℝ - ⟪g t, deriv ψ_test t⟫_ℝ) =
            fun t ↦ ⟪f (φ k) t - g t, deriv ψ_test t⟫_ℝ := by
          ext t; rw [inner_sub_left]
        rw [h_sub]
        refine (norm_integral_le_integral_norm _).trans (integral_mono ?_
          (((Integrable.of_bound (hf_meas k) B
            (ae_of_all _ fun t ↦ hf_bound (φ k) t)).sub hg_int).norm.const_mul (max Cψ 0))
          fun t ↦ ?_)
        · exact ((hi1.sub hi0).congr_fun (fun t _ ↦ by simp only [Pi.sub_apply, inner_sub_left])
            measurableSet_Ioo).norm
        · rw [Real.norm_eq_abs, mul_comm]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((hCψ t).trans (le_max_left _ _)) (norm_nonneg _))
      have h_mul := tendsto_const_nhds.mul h_l1_conv (a := max Cψ 0)
      rw [mul_zero] at h_mul
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_mul
        (fun _ ↦ norm_nonneg _) h_bd
    have h_rhs : Tendsto (fun k ↦ -VectorMeasure.toC0Dual (u (φ k)).derivMeasure
        (testToC0Ioo ψ_test)) atTop (𝓝 (-VectorMeasure.toC0Dual q₀ (testToC0Ioo ψ_test))) :=
      (VectorMeasure.tendstoWeakStar_iff.mp hq₀_ws (testToC0Ioo ψ_test)).neg
    exact tendsto_nhds_unique h_lhs (h_rhs.congr fun k ↦ (h_pair_eq k).symm)
  let u₀ : VectorIntervalBV a b E := ofFunction g hg_deriv
  have hu₀_deriv : u₀.derivMeasure = q₀ := derivMeasure_ofFunction g hg_deriv
  have h_u_l1 : Tendsto (fun k ↦ ‖(u (φ k)).toL1 - u₀.toL1‖) atTop (𝓝 0) := by
    have h_eq : ∀ k : ℕ, ‖(u (φ k)).toL1 - u₀.toL1‖ = ∫ t in Ioo a b, ‖f (φ k) t - g t‖ :=
        fun k ↦ by
      rw [← toL1_sub, L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_sub (u (φ k)) u₀, hf_ae (φ k), coeFn_ofFunction g hg_deriv]
        with t hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    simp_rw [h_eq]; exact h_l1_conv
  have h_ws : TendstoWeakStarBV (u ∘ φ) u₀ := by
    refine tendstoWeakStarBV_iff.mpr ⟨h_u_l1, VectorMeasure.tendstoWeakStar_iff.mpr fun ψ ↦ ?_⟩
    rw [hu₀_deriv]
    exact VectorMeasure.tendstoWeakStar_iff.mp hq₀_ws ψ
  have hu₀_norm : ‖u₀‖ ≤ M := by
    have h_lsc := norm_le_liminf_of_tendstoWeakStarBV h_ws
      (isBoundedUnder_of ⟨M, fun k ↦ hu (φ k)⟩)
    exact h_lsc.trans (liminf_le_of_frequently_le
      (Eventually.of_forall fun k ↦ hu (φ k)).frequently
      (isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg ((u ∘ φ) k)⟩))
  exact ⟨u₀, φ, hφ, hu₀_norm, h_ws,
    tendsto_toLp2_of_tendstoWeakStarBV_of_bounded hab h_ws fun k ↦ hu (φ k)⟩

end Compactness

/-! ### 4. Non-vacuity and strict-vs-weak-$*$ separation witnesses on `(0, 1) × ℝ²` -/

section Witnesses

/-- **Non-vacuity witness on `(0, 1) × EuclideanSpace ℝ (Fin 2)`**: verifies `jumpIndicator`,
`derivMeasure_jumpIndicator`, `operatorB`, `bvEquivMeasureProd`, and exact Dirac norm additivity. -/
theorem exists_jumpIndicator_operatorB_witness_Ioo :
    ∃ (u : VectorIntervalBV 0 1 (EuclideanSpace ℝ (Fin 2)))
      (q : VectorMeasure.boundedVariationSubmodule (Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
      (m : EuclideanSpace ℝ (Fin 2)),
      u ≠ 0 ∧ u.derivMeasure = q ∧ ‖u.derivMeasure‖ = 3 ∧ u.meanValue = m ∧
      bvEquivMeasureProd zero_lt_one u = (q, m) ∧
      operatorB zero_lt_one (u.derivMeasure, u.meanValue) = u ∧
      bvEquivMeasureProd zero_lt_one (operatorB zero_lt_one (q, m)) = (q, m) := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[3, -1]
  have hx₁ : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx₂ : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let u := jumpIndicator zero_lt_one hx₁ v₁ + jumpIndicator zero_lt_one hx₂ v₂ + constBV 0 1 c
  let q := VectorMeasure.bvDirac (⟨1 / 3, hx₁⟩ : Ioo (0 : ℝ) 1) v₁ +
    VectorMeasure.bvDirac (⟨2 / 3, hx₂⟩ : Ioo (0 : ℝ) 1) v₂
  let m := (2 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ + c
  have hv₁_norm : ‖v₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₁]
  have hv₂_norm : ‖v₂‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [v₂]
  have h_deriv : u.derivMeasure = q := by
    simp only [u, q, derivMeasure_add, derivMeasure_jumpIndicator, derivMeasure_constBV, add_zero]
  have h_q_norm : ‖q‖ = 3 := by
    have h_sum : q = ∑ i ∈ ({0, 1} : Finset (Fin 2)),
        VectorMeasure.bvDirac (if i = 0 then (⟨1 / 3, hx₁⟩ : Ioo (0 : ℝ) 1) else ⟨2 / 3, hx₂⟩)
          (if i = 0 then v₁ else v₂) := by
      rw [Finset.sum_pair (by decide)]; rfl
    have h_inj : Set.InjOn (fun i : Fin 2 ↦ if i = 0 then (⟨1 / 3, hx₁⟩ : Ioo (0 : ℝ) 1) else
        ⟨2 / 3, hx₂⟩) (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) := fun i _ j _ hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff] <;> norm_num at hij
    rw [h_sum, VectorMeasure.norm_finset_sum_bvDirac h_inj, Finset.sum_pair (by decide)]
    simp [hv₁_norm, hv₂_norm]; norm_num
  have h_mean : u.meanValue = m := by
    simp only [u, m, meanValue_add, meanValue_jumpIndicator, meanValue_constBV zero_lt_one]
    norm_num
  have h_ne : u ≠ 0 := fun h0 ↦ by
    have hq0 : q = 0 := by rw [← h_deriv, h0, derivMeasure_zero]
    rw [hq0, norm_zero] at h_q_norm; norm_num at h_q_norm
  refine ⟨u, q, m, h_ne, h_deriv, h_deriv ▸ h_q_norm, h_mean,
    by rw [bvEquivMeasureProd_apply, h_deriv, h_mean],
    operatorB_derivMeasure_meanValue zero_lt_one u,
    bvEquivMeasureProd_symm_apply zero_lt_one (q, m) ▸
      (bvEquivMeasureProd zero_lt_one).apply_symm_apply (q, m)⟩

/-- **Strict-vs-weak-$*$ separation witness on `(0, 1) × EuclideanSpace ℝ (Fin 2)`**:
`u k = jumpIndicator zero_lt_one (hx k) v` satisfies `TendstoWeakStarBV u (constBV 0 1 v)` and
converges strongly in $L^2((0, 1); \mathbb{R}^2)$, yet `‖(u k).derivMeasure‖ = 1` while
`‖(constBV 0 1 v).derivMeasure‖ = 0`, so `¬ TendstoStrictBV u (constBV 0 1 v)`. -/
theorem exists_tendstoWeakStarBV_not_tendstoStrictBV_Ioo :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let x : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hx : ∀ k : ℕ, x k ∈ Ioo (0 : ℝ) 1 := fun k ↦ ⟨by positivity, by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    let u : ℕ → VectorIntervalBV 0 1 (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ jumpIndicator zero_lt_one (hx k) v
    let u₀ : VectorIntervalBV 0 1 (EuclideanSpace ℝ (Fin 2)) := constBV 0 1 v
    (∀ k : ℕ, ‖u k‖ ≤ 2) ∧
    TendstoWeakStarBV u u₀ ∧
    Tendsto (fun k ↦ toLp2 zero_lt_one (u k)) atTop (𝓝 (toLp2 zero_lt_one u₀)) ∧
    (∀ k : ℕ, ‖(u k).derivMeasure‖ = 1) ∧
    ‖u₀.derivMeasure‖ = 0 ∧
    ¬ TendstoStrictBV u u₀ := by
  intro v x hx u u₀
  have hv_norm : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v]
  have h_deriv_norm : ∀ k : ℕ, ‖(u k).derivMeasure‖ = 1 := fun k ↦ by
    rw [derivMeasure_jumpIndicator, VectorMeasure.norm_bvDirac, hv_norm]
  have hu₀_deriv_norm : ‖u₀.derivMeasure‖ = 0 := by
    rw [derivMeasure_constBV, norm_zero]
  have hu_bdd : ∀ k : ℕ, ‖u k‖ ≤ 2 := fun k ↦ by
    rw [norm_def, h_deriv_norm k, L1.norm_eq_integral_norm]
    have h_l1 : ∫ t in Ioo (0 : ℝ) 1, ‖u k t‖ ≤ 1 := by
      rw [integral_congr_ae ((coeFn_jumpIndicator zero_lt_one (hx k) v).mono fun t ht ↦
        by rw [ht])]
      calc ∫ t in Ioo (0 : ℝ) 1, ‖(Ioo (x k) 1).indicator (fun _ ↦ v) t‖
          ≤ ∫ _t in Ioo (0 : ℝ) 1, (1 : ℝ) :=
            integral_mono ((integrableOn_const measure_Ioo_lt_top.ne).indicator
              measurableSet_Ioo).norm (integrableOn_const measure_Ioo_lt_top.ne) fun t ↦ by
                by_cases ht : t ∈ Ioo (x k) 1 <;> simp [ht, hv_norm]
        _ = 1 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one]; ring
    linarith
  have h_l1_conv : Tendsto (fun k ↦ ‖(u k).toL1 - u₀.toL1‖) atTop (𝓝 0) := by
    have h_bd : ∀ k : ℕ, ‖(u k).toL1 - u₀.toL1‖ ≤ x k := fun k ↦ by
      rw [← toL1_sub, L1.norm_eq_integral_norm]
      have h_ae : (fun t ↦ ‖(u k - u₀) t‖) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun t ↦ ‖(Ioo (x k) 1).indicator (fun _ ↦ v) t - v‖ := by
        filter_upwards [coeFn_sub (u k) u₀, coeFn_jumpIndicator zero_lt_one (hx k) v,
          coeFn_constBV (0 : ℝ) 1 v] with t hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2]
      rw [integral_congr_ae h_ae]
      have h_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
          ‖(Ioo (x k) 1).indicator (fun _ ↦ v) t - v‖ ≤
            (Ioc (0 : ℝ) (x k)).indicator (fun _ ↦ (1 : ℝ)) t := fun t ht ↦ by
        rcases le_or_gt t (x k) with htx | hxt
        · have h_not : t ∉ Ioo (x k) 1 := fun h ↦ not_le.mpr h.1 htx
          rw [indicator_of_notMem h_not, zero_sub, norm_neg, hv_norm,
            indicator_of_mem (show t ∈ Ioc (0 : ℝ) (x k) from ⟨ht.1, htx⟩)]
        · rw [indicator_of_mem (show t ∈ Ioo (x k) 1 from ⟨hxt, ht.2⟩), sub_self, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ zero_le_one) t
      have hx_le : volume (Ioc (0 : ℝ) (x k)) ≠ ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      calc ∫ t in Ioo (0 : ℝ) 1, ‖(Ioo (x k) 1).indicator (fun _ ↦ v) t - v‖
          ≤ ∫ t in Ioo (0 : ℝ) 1, (Ioc (0 : ℝ) (x k)).indicator (fun _ ↦ (1 : ℝ)) t :=
            setIntegral_mono_on (((integrableOn_const measure_Ioo_lt_top.ne).indicator
              measurableSet_Ioo).sub (integrableOn_const measure_Ioo_lt_top.ne)).norm
              ((integrableOn_const measure_Ioo_lt_top.ne).indicator measurableSet_Ioc)
              measurableSet_Ioo h_pt
        _ ≤ ∫ t, (Ioc (0 : ℝ) (x k)).indicator (fun _ ↦ (1 : ℝ)) t :=
            setIntegral_le_integral ((integrableOn_const hx_le).integrable_indicator
              measurableSet_Ioc) (ae_of_all _ fun t ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t)
        _ = x k := by
            rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le (hx k).1.le, sub_zero, mul_one]
    have h_x_lim : Tendsto x atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_x_lim
      (fun _ ↦ norm_nonneg _) h_bd
  have h_ws_deriv : VectorMeasure.TendstoWeakStar (fun k ↦ (u k).derivMeasure) u₀.derivMeasure := by
    have h_rmk := VectorMeasure.tendstoWeakStar_bvDirac_inv_add_two_zero_Ioo
    dsimp only at h_rmk
    have h_deriv_eq : (fun k ↦ (u k).derivMeasure) =
        fun k ↦ VectorMeasure.bvDirac (⟨x k, hx k⟩ : Ioo (0 : ℝ) 1) v := by
      ext1 k; exact derivMeasure_jumpIndicator zero_lt_one (hx k) v
    rw [h_deriv_eq, derivMeasure_constBV]
    exact h_rmk.2.2.1
  have h_ws : TendstoWeakStarBV u u₀ := tendstoWeakStarBV_iff.mpr ⟨h_l1_conv, h_ws_deriv⟩
  have h_l2 := tendsto_toLp2_of_tendstoWeakStarBV_of_bounded zero_lt_one h_ws hu_bdd
  refine ⟨hu_bdd, h_ws, h_l2, h_deriv_norm, hu₀_deriv_norm, fun h_strict ↦ ?_⟩
  have h_lim1 : Tendsto (fun k ↦ ‖(u k).derivMeasure‖) atTop (𝓝 1) := by
    simp [h_deriv_norm]
  have h01 := tendsto_nhds_unique ((tendstoStrictBV_iff.mp h_strict).2) h_lim1
  rw [hu₀_deriv_norm] at h01; norm_num at h01

end Witnesses

end MeasureTheory.VectorIntervalBV
