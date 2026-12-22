/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bases

/-!
# Clarke Subdifferential Calculus for Carathéodory Integral Functionals on `L²`

Core Clarke nonsmooth differential calculus for Carathéodory integral functionals
`J(u) = ∫ x, j x (u x) ∂μ` on `Lp E 2 μ` over a finite measure space `(α, μ)` with values in a
finite-dimensional real normed space `E` (and real inner product space `F` for `L²` norm-square
relaxed monotonicity) (Clarke's Theorem 2.7.5; Migórski–Ochal–Sofonea Theorem 3.47): pointwise
Lipschitz estimates from linear Clarke subgradient growth, Carathéodory measurability and `L²`
local Lipschitzness, the Fatou upper bound for `clarkeDirDeriv`, dual-norm linear growth, relaxed
monotonicity transfer, and perturbation bounds without measurable selection.

## Main declarations

* `VariationalAnalysis.integralFunctional`, `VariationalAnalysis.integralFunctional_def`,
  `VariationalAnalysis.integralFunctional_zero`,
  `VariationalAnalysis.abs_sub_le_of_clarkeSubdiff_growth`,
  `VariationalAnalysis.abs_sub_le_add_of_clarkeSubdiff_growth`,
  `VariationalAnalysis.abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth`,
  `VariationalAnalysis.aestronglyMeasurable_comp_of_caratheodory`,
  `VariationalAnalysis.integrable_comp_Lp_of_clarkeSubdiff_growth`,
  `VariationalAnalysis.abs_integralFunctional_sub_le`,
  `VariationalAnalysis.locallyLipschitzOn_integralFunctional`.
* `VariationalAnalysis.aestronglyMeasurable_clarkeDirDeriv_comp`,
  `VariationalAnalysis.integrable_clarkeDirDeriv_comp`,
  `VariationalAnalysis.clarkeDirDeriv_integralFunctional_le`.
* `VariationalAnalysis.norm_le_of_mem_clarkeSubdiff_integralFunctional`,
  `VariationalAnalysis.norm_le_linear_of_mem_clarkeSubdiff_integralFunctional`,
  `VariationalAnalysis.relaxedMonotone_clarkeSubdiff_integralFunctional`,
  `VariationalAnalysis.norm_sub_le_of_mem_clarkeSubdiff_integralFunctional_linear`,
  `VariationalAnalysis.norm_sub_le_of_mem_clarkeSubdiff_integralFunctional_const`.

## References

* Yun-hua Weng, Tao Chen, Nan-jing Huang, Donal O'Regan, *A new class of fractional impulsive
  differential hemivariational inequalities with an application*, arXiv:2011.07789 (2020)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Pointwise Lipschitz bounds from linear Clarke subgradient growth -/

section PointwiseLipschitz

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Lipschitz estimate derived from linear Clarke subgradient growth via Lebourg's
Mean Value Theorem (`lebourg_mvt`): if `f : E → ℝ` is locally Lipschitz on `Set.univ`
and every `ζ ∈ clarkeSubdiff f z` satisfies `‖ζ‖ ≤ c * (1 + ‖z‖)` with `0 ≤ c`, then
`|f v - f w| ≤ c * (1 + max ‖v‖ ‖w‖) * ‖v - w‖` for all `v, w : E`. -/
theorem abs_sub_le_of_clarkeSubdiff_growth {f : E → ℝ} {c : ℝ}
    (hf : LocallyLipschitzOn Set.univ f) (hc : 0 ≤ c)
    (hgrowth : ∀ z : E, ∀ ζ ∈ clarkeSubdiff f z, ‖ζ‖ ≤ c * (1 + ‖z‖)) (v w : E) :
    |f v - f w| ≤ c * (1 + max ‖v‖ ‖w‖) * ‖v - w‖ := by
  by_cases hvw : w = v
  · subst hvw; simp
  · obtain ⟨τ, hτ, ζ, hζ, heq⟩ := lebourg_mvt isOpen_univ hf (subset_univ _) hvw
    have hz_norm : ‖w + τ • (v - w)‖ ≤ max ‖v‖ ‖w‖ := by
      rw [show w + τ • (v - w) = (1 - τ) • w + τ • v by rw [smul_sub, sub_smul, one_smul]; abel]
      have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
      calc ‖(1 - τ) • w + τ • v‖ ≤ ‖(1 - τ) • w‖ + ‖τ • v‖ := norm_add_le _ _
        _ = (1 - τ) * ‖w‖ + τ * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hτ.1.le]
        _ ≤ (1 - τ) * max ‖v‖ ‖w‖ + τ * max ‖v‖ ‖w‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.1.le)
        _ = max ‖v‖ ‖w‖ := by ring
    have hζ_norm : ‖ζ‖ ≤ c * (1 + max ‖v‖ ‖w‖) :=
      (hgrowth _ ζ hζ).trans (mul_le_mul_of_nonneg_left (by linarith) hc)
    rw [heq]
    calc |ζ (v - w)| = ‖ζ (v - w)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ζ‖ * ‖v - w‖ := ζ.le_opNorm (v - w)
      _ ≤ c * (1 + max ‖v‖ ‖w‖) * ‖v - w‖ := mul_le_mul_of_nonneg_right hζ_norm (norm_nonneg _)

/-- Additive-norm corollary of `abs_sub_le_of_clarkeSubdiff_growth`:
`|f v - f w| ≤ c * (1 + ‖v‖ + ‖w‖) * ‖v - w‖`. -/
theorem abs_sub_le_add_of_clarkeSubdiff_growth {f : E → ℝ} {c : ℝ}
    (hf : LocallyLipschitzOn Set.univ f) (hc : 0 ≤ c)
    (hgrowth : ∀ z : E, ∀ ζ ∈ clarkeSubdiff f z, ‖ζ‖ ≤ c * (1 + ‖z‖)) (v w : E) :
    |f v - f w| ≤ c * (1 + ‖v‖ + ‖w‖) * ‖v - w‖ := by
  have hmax : max ‖v‖ ‖w‖ ≤ ‖v‖ + ‖w‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact (abs_sub_le_of_clarkeSubdiff_growth hf hc hgrowth v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc) (norm_nonneg _))

/-- Pointwise bound on `|clarkeDirDeriv f v w|` under linear Clarke subgradient growth. -/
theorem abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth {f : E → ℝ} {c : ℝ}
    (hf : LocallyLipschitzOn Set.univ f)
    (hgrowth : ∀ z : E, ∀ ζ ∈ clarkeSubdiff f z, ‖ζ‖ ≤ c * (1 + ‖z‖)) (v w : E) :
    |clarkeDirDeriv f v w| ≤ c * (1 + ‖v‖) * ‖w‖ := by
  obtain ⟨ζ, hζ, heq⟩ := exists_mem_clarkeSubdiff_apply_eq isOpen_univ hf (mem_univ v) w
  rw [← heq]
  calc |ζ w| = ‖ζ w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ζ‖ * ‖w‖ := ζ.le_opNorm w
    _ ≤ c * (1 + ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (hgrowth v ζ hζ) (norm_nonneg w)

end PointwiseLipschitz

/-! ### Carathéodory measurability and `L²` integral functionals -/

section CaratheodoryAndIntegralFunctional

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Carathéodory composition measurability: if `j x v` is `AEStronglyMeasurable` in `x` for each
`v : E` and continuous in `v` for `μ`-a.e. `x`, and `u : α → E` is `AEStronglyMeasurable`, then
`fun x ↦ j x (u x)` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_comp_of_caratheodory [TopologicalSpace E]
    {j : α → E → ℝ} {u : α → E}
    (hj_meas : ∀ v : E, AEStronglyMeasurable (fun x ↦ j x v) μ)
    (hj_cont : ∀ᵐ x ∂μ, Continuous (j x)) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ j x (u x)) μ := by
  let g : α → E := hu.mk u
  have hg_sm : StronglyMeasurable g := hu.stronglyMeasurable_mk
  let s : ℕ → SimpleFunc α E := hg_sm.approx
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ j x (s n x)) μ := fun n ↦ by
    classical
    have hsum : (fun x ↦ j x (s n x)) =
        fun x ↦ ∑ v ∈ (s n).range, Set.indicator (s n ⁻¹' {v}) (fun y ↦ j y v) x := by
      ext x
      rw [Finset.sum_eq_single (s n x)]
      · simp [Set.indicator_of_mem]
      · exact fun v _ hv ↦ Set.indicator_of_notMem (by simp [Ne.symm hv]) _
      · exact fun hnot ↦ absurd (SimpleFunc.mem_range_self (s n) x) hnot
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum (s n).range fun v _ ↦
      (hj_meas v).indicator ((s n).measurableSet_fiber v)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ j x (s n x)) atTop (𝓝 (j x (u x))) := by
    filter_upwards [hj_cont, hu.ae_eq_mk] with x hx_cont hx_eq
    rw [hx_eq]
    exact (hx_cont.tendsto (g x)).comp (hg_sm.tendsto_approx x)
  exact aestronglyMeasurable_of_tendsto_ae atTop hs_meas hlim

/-- Integral functional `J(u) = ∫ x, j x (u x) ∂μ` associated with an integrand `j : α → E → ℝ`
on `Lp E 2 μ`. -/
@[expose]
def integralFunctional [NormedAddCommGroup E] (μ : Measure α) (j : α → E → ℝ)
    (u : Lp E 2 μ) : ℝ :=
  ∫ x, j x (u x) ∂μ

/-- Definitional formula for `VariationalAnalysis.integralFunctional`. -/
theorem integralFunctional_def [NormedAddCommGroup E] (μ : Measure α) (j : α → E → ℝ)
    (u : Lp E 2 μ) : integralFunctional μ j u = ∫ x, j x (u x) ∂μ := rfl

@[simp, grind =]
theorem integralFunctional_zero [NormedAddCommGroup E] (μ : Measure α) (u : Lp E 2 μ) :
    integralFunctional μ 0 u = 0 := by
  simp [integralFunctional_def]

private lemma integral_norm_sq_Lp_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : Lp F 2 μ) : ∫ x, ‖u x‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
  have h1 : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  rw [← h1, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (real_inner_self_eq_norm_sq (u x)).symm)

private lemma integrable_norm_mul_norm_Lp {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] (u : Lp F 2 μ) (v : Lp G 2 μ) :
    Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ := by
  refine ((((Lp.memLp u).norm.integrable_sq).add ((Lp.memLp v).norm.integrable_sq)).const_mul
    (1 / 2 : ℝ)).mono' ((Lp.aestronglyMeasurable u).norm.mul (Lp.aestronglyMeasurable v).norm)
    (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]

private lemma integrable_norm_Lp [NormedAddCommGroup E] [IsFiniteMeasure μ] (u : Lp E 2 μ) :
    Integrable (fun x ↦ ‖u x‖) μ := ((Lp.memLp u).integrable one_le_two).norm

private lemma integral_norm_mul_norm_Lp_le [NormedAddCommGroup E] (u v : Lp E 2 μ) :
    ∫ x, ‖u x‖ * ‖v x‖ ∂μ ≤ ‖u‖ * ‖v‖ := by
  let fu : Lp ℝ 2 μ := MemLp.toLp (fun x ↦ ‖u x‖) (Lp.memLp u).norm
  let fv : Lp ℝ 2 μ := MemLp.toLp (fun x ↦ ‖v x‖) (Lp.memLp v).norm
  have hfu : ‖fu‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (u : α → E) (Lp.aestronglyMeasurable u)]
  have hfv : ‖fv‖ = ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (v : α → E) (Lp.aestronglyMeasurable v)]
  have hinner : ⟪fu, fv⟫ = ∫ x, ‖u x‖ * ‖v x‖ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (Lp.memLp u).norm,
      MemLp.coeFn_toLp (Lp.memLp v).norm] with x hxu hxv
    dsimp only [fu, fv]; rw [RCLike.inner_apply, conj_trivial, hxu, hxv, mul_comm]
  calc ∫ x, ‖u x‖ * ‖v x‖ ∂μ = ⟪fu, fv⟫ := hinner.symm
    _ ≤ ‖fu‖ * ‖fv‖ := real_inner_le_norm fu fv
    _ = ‖u‖ * ‖v‖ := by rw [hfu, hfv]

private lemma integral_norm_Lp_le [NormedAddCommGroup E] [IsFiniteMeasure μ] (u : Lp E 2 μ) :
    ∫ x, ‖u x‖ ∂μ ≤ √(μ.real Set.univ) * ‖u‖ := by
  let f1 : Lp ℝ 2 μ := MemLp.toLp (fun _ ↦ (1 : ℝ)) (memLp_const 1)
  let fu : Lp ℝ 2 μ := MemLp.toLp (fun x ↦ ‖u x‖) (Lp.memLp u).norm
  have hf1_norm : ‖f1‖ = √(μ.real Set.univ) := by
    have hsq : ‖f1‖ ^ 2 = μ.real Set.univ := by
      rw [← integral_norm_sq_Lp_eq f1]
      have hae : (fun x ↦ ‖f1 x‖ ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ) (p := 2) (μ := μ))] with x hx
        dsimp only [f1]; rw [hx, norm_one, one_pow]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
    rw [← hsq, Real.sqrt_sq (norm_nonneg f1)]
  have hfu_norm : ‖fu‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (u : α → E) (Lp.aestronglyMeasurable u)]
  have hinner : ⟪f1, fu⟫ = ∫ x, ‖u x‖ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ) (p := 2) (μ := μ)),
      MemLp.coeFn_toLp (Lp.memLp u).norm] with x hx1 hxu
    dsimp only [f1, fu]; rw [RCLike.inner_apply, conj_trivial, hx1, hxu, mul_one]
  calc ∫ x, ‖u x‖ ∂μ = ⟪f1, fu⟫ := hinner.symm
    _ ≤ ‖f1‖ * ‖fu‖ := real_inner_le_norm f1 fu
    _ = √(μ.real Set.univ) * ‖u‖ := by rw [hf1_norm, hfu_norm]

section L2Estimates

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [IsFiniteMeasure μ]

/-- Integrability of the Carathéodory composition `x ↦ j x (u x)` for every `u : Lp E 2 μ`
under linear Clarke subgradient growth and integrability of `j · 0`. -/
theorem integrable_comp_Lp_of_clarkeSubdiff_growth {j : α → E → ℝ} {c : ℝ}
    (hj_meas : ∀ v : E, AEStronglyMeasurable (fun x ↦ j x v) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ v : E, ∀ ζ ∈ clarkeSubdiff (j x) v, ‖ζ‖ ≤ c * (1 + ‖v‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ) (u : Lp E 2 μ) :
    Integrable (fun x ↦ j x (u x)) μ := by
  have hj_cont : ∀ᵐ x ∂μ, Continuous (j x) :=
    hj_loc.mono fun x hx ↦ continuousOn_univ.1 hx.continuousOn
  have hmeas := aestronglyMeasurable_comp_of_caratheodory hj_meas hj_cont
    (Lp.aestronglyMeasurable u)
  have hdom_int : Integrable (fun x ↦ |j x 0| + c * (‖u x‖ + ‖u x‖ ^ 2)) μ :=
    hj0.norm.add (((integrable_norm_Lp u).add (Lp.memLp u).norm.integrable_sq).const_mul c)
  refine hdom_int.mono' hmeas ?_
  filter_upwards [hj_loc, hj_growth] with x hx_loc hx_growth
  have hlip := abs_sub_le_add_of_clarkeSubdiff_growth hx_loc hc hx_growth (u x) 0
  rw [norm_zero, add_zero, sub_zero] at hlip
  rw [Real.norm_eq_abs]
  calc |j x (u x)| = |(j x (u x) - j x 0) + j x 0| := by ring_nf
    _ ≤ |j x (u x) - j x 0| + |j x 0| := abs_add_le _ _
    _ ≤ c * (1 + ‖u x‖) * ‖u x‖ + |j x 0| := by linarith
    _ = |j x 0| + c * (‖u x‖ + ‖u x‖ ^ 2) := by ring

/-- Global quadratic-Lipschitz bound on `VariationalAnalysis.integralFunctional μ j` on
`Lp E 2 μ`: `|integralFunctional μ j u - integralFunctional μ j v| ≤
  c * (√(μ.real Set.univ) + ‖u‖ + ‖v‖) * ‖u - v‖`. -/
theorem abs_integralFunctional_sub_le {j : α → E → ℝ} {c : ℝ}
    (hj_meas : ∀ v : E, AEStronglyMeasurable (fun x ↦ j x v) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ v : E, ∀ ζ ∈ clarkeSubdiff (j x) v, ‖ζ‖ ≤ c * (1 + ‖v‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ) (u v : Lp E 2 μ) :
    |integralFunctional μ j u - integralFunctional μ j v| ≤
      c * (√(μ.real Set.univ) + ‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hu_int := integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0 u
  have hv_int := integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0 v
  have h1 := integrable_norm_Lp (u - v)
  have h2 := integrable_norm_mul_norm_Lp u (u - v)
  have h3 := integrable_norm_mul_norm_Lp v (u - v)
  have hdom_int : Integrable (fun x ↦ c * (1 + ‖u x‖ + ‖v x‖) * ‖(u - v) x‖) μ := by
    have heq : (fun x ↦ c * (1 + ‖u x‖ + ‖v x‖) * ‖(u - v) x‖) =
        fun x ↦ c * ((‖(u - v) x‖ + ‖u x‖ * ‖(u - v) x‖) + ‖v x‖ * ‖(u - v) x‖) := by
      ext x; ring
    rw [heq]; exact ((h1.add h2).add h3).const_mul c
  have hpt : ∀ᵐ x ∂μ, ‖j x (u x) - j x (v x)‖ ≤ c * (1 + ‖u x‖ + ‖v x‖) * ‖(u - v) x‖ := by
    filter_upwards [hj_loc, hj_growth, Lp.coeFn_sub u v] with x hx_loc hx_growth hsub
    rw [Real.norm_eq_abs, hsub, Pi.sub_apply]
    exact abs_sub_le_add_of_clarkeSubdiff_growth hx_loc hc hx_growth (u x) (v x)
  have hstep1 : |integralFunctional μ j u - integralFunctional μ j v| ≤
      ∫ x, c * (1 + ‖u x‖ + ‖v x‖) * ‖(u - v) x‖ ∂μ := by
    rw [integralFunctional_def, integralFunctional_def, ← integral_sub hu_int hv_int,
      ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hdom_int hpt
  have h12 : Integrable (fun x ↦ ‖(u - v) x‖ + ‖u x‖ * ‖(u - v) x‖) μ := h1.add h2
  have hexpand : ∫ x, c * (1 + ‖u x‖ + ‖v x‖) * ‖(u - v) x‖ ∂μ =
      c * ((∫ x, ‖(u - v) x‖ ∂μ) + (∫ x, ‖u x‖ * ‖(u - v) x‖ ∂μ) +
        (∫ x, ‖v x‖ * ‖(u - v) x‖ ∂μ)) := by
    have heq : (fun x ↦ c * (1 + ‖u x‖ + ‖v x‖) * ‖(u - v) x‖) =
        fun x ↦ c * ((‖(u - v) x‖ + ‖u x‖ * ‖(u - v) x‖) + ‖v x‖ * ‖(u - v) x‖) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_add h12 h3, integral_add h1 h2]
  have hcs1 := integral_norm_Lp_le (u - v)
  have hcs2 := integral_norm_mul_norm_Lp_le u (u - v)
  have hcs3 := integral_norm_mul_norm_Lp_le v (u - v)
  calc |integralFunctional μ j u - integralFunctional μ j v|
      ≤ c * ((∫ x, ‖(u - v) x‖ ∂μ) + (∫ x, ‖u x‖ * ‖(u - v) x‖ ∂μ) +
          (∫ x, ‖v x‖ * ‖(u - v) x‖ ∂μ)) := hstep1.trans_eq hexpand
    _ ≤ c * (√(μ.real Set.univ) * ‖u - v‖ + ‖u‖ * ‖u - v‖ + ‖v‖ * ‖u - v‖) := by gcongr
    _ = c * (√(μ.real Set.univ) + ‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-- Local Lipschitz continuity of `VariationalAnalysis.integralFunctional μ j` on all of
`Lp E 2 μ`. -/
theorem locallyLipschitzOn_integralFunctional {j : α → E → ℝ} {c : ℝ}
    (hj_meas : ∀ v : E, AEStronglyMeasurable (fun x ↦ j x v) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ v : E, ∀ ζ ∈ clarkeSubdiff (j x) v, ‖ζ‖ ≤ c * (1 + ‖v‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ) :
    LocallyLipschitzOn Set.univ (integralFunctional μ j) := by
  intro u _
  let K_real : ℝ := c * (√(μ.real Set.univ) + 2 * (‖u‖ + 1))
  refine ⟨⟨K_real, by positivity⟩, Metric.ball u 1,
    nhdsWithin_univ u ▸ Metric.ball_mem_nhds u zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hnorm : ∀ w, w ∈ Metric.ball u 1 → ‖w‖ ≤ ‖u‖ + 1 := fun w hw ↦ by
    have h : ‖w - u‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - u) + u‖ := by abel_nf
      _ ≤ ‖w - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + 1 := by linarith
  have hw₁_norm := hnorm w₁ hw₁
  have hw₂_norm := hnorm w₂ hw₂
  exact (abs_integralFunctional_sub_le hj_meas hj_loc hc hj_growth hj0 w₁ w₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc) (norm_nonneg _))

end L2Estimates

end CaratheodoryAndIntegralFunctional

/-! ### Fatou upper bound for Clarke directional derivatives -/

section ClarkeFatou

private lemma liminf_ofReal_sub_eq_ofReal_sub_limsup {u : ℕ → ℝ} {a M : ℝ}
    (hbd : ∀ n : ℕ, |u n| ≤ M) :
    Filter.liminf (fun n ↦ ENNReal.ofReal (a - u n)) atTop =
      ENNReal.ofReal (a - Filter.limsup u atTop) := by
  have hbd_le : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of ⟨M, fun n ↦ (le_abs_self _).trans (hbd n)⟩
  have hbd_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of ⟨-M, fun n ↦ (abs_le.1 (hbd n)).1⟩
  have hsub : Filter.liminf (fun n ↦ a - u n) atTop = a - Filter.limsup u atTop := by
    have h1 := Antitone.map_limsSup_of_continuousAt
      (F := atTop.map u) (f := fun y : ℝ ↦ a - y) (fun _ _ hab ↦ sub_le_sub_left hab a)
      (continuous_const.sub continuous_id).continuousAt hbd_le hbd_ge.isCoboundedUnder_le
    simpa [Filter.liminf, Filter.limsup, Filter.map_map, Function.comp_def] using h1.symm
  have hge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ a - u n) :=
    isBoundedUnder_of ⟨a - M, fun n ↦ sub_le_sub_left ((le_abs_self _).trans (hbd n)) a⟩
  have hle : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ a - u n) :=
    isBoundedUnder_of ⟨a + M, fun n ↦ by linarith [(abs_le.1 (hbd n)).1]⟩
  rw [← hsub]
  have h2 := Monotone.map_limsInf_of_continuousAt
    (F := atTop.map (fun n ↦ a - u n)) (f := ENNReal.ofReal)
    (fun _ _ hab ↦ ENNReal.ofReal_le_ofReal hab) ENNReal.continuous_ofReal.continuousAt
    hle.isCoboundedUnder_ge hge
  simpa [Filter.liminf, Filter.map_map, Function.comp_def] using h2.symm

/-- Real-valued reverse Fatou lemma for a sequence of `Integrable` functions `f n : α → ℝ`
bounded in absolute value a.e. by a fixed integrable function `g : α → ℝ`. -/
private lemma limsup_integral_le_integral_limsup_of_abs_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_int : ∀ n : ℕ, Integrable (f n) μ) (hg_int : Integrable g μ)
    (hbound : ∀ n : ℕ, ∀ᵐ x ∂μ, |f n x| ≤ g x)
    (hlim_int : Integrable (fun x ↦ Filter.limsup (fun n ↦ f n x) atTop) μ) :
    Filter.limsup (fun n ↦ ∫ x, f n x ∂μ) atTop ≤
      ∫ x, Filter.limsup (fun n ↦ f n x) atTop ∂μ := by
  let F : ℕ → α → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (g x - f n x)
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) μ := fun n ↦
    (hg_int.sub (hf_int n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF_int : ∀ n : ℕ, ∫⁻ x, F n x ∂μ = ENNReal.ofReal (∫ x, g x - f n x ∂μ) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hg_int.sub (hf_int n))
      ((hbound n).mono fun x hx ↦ sub_nonneg.2 ((le_abs_self _).trans hx))).symm
  have hpt_liminf : ∀ᵐ x ∂μ, ENNReal.ofReal (g x - Filter.limsup (fun n ↦ f n x) atTop) ≤
      Filter.liminf (fun n ↦ F n x) atTop :=
    (ae_all_iff.2 hbound).mono fun x hx ↦ (liminf_ofReal_sub_eq_ofReal_sub_limsup hx).ge
  have hlim_le_g : ∀ᵐ x ∂μ, Filter.limsup (fun n ↦ f n x) atTop ≤ g x :=
    (ae_all_iff.2 hbound).mono fun x hx ↦ Filter.limsup_le_of_le
      (isBoundedUnder_of ⟨-g x, fun n ↦ (abs_le.1 (hx n)).1⟩).isCoboundedUnder_le
      (Eventually.of_forall fun n ↦ (le_abs_self _).trans (hx n))
  have hlhs : ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, Filter.limsup (fun n ↦ f n x) atTop ∂μ) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, f n x ∂μ)) atTop := by
    have hsub : Integrable (fun x ↦ g x - Filter.limsup (fun n ↦ f n x) atTop) μ :=
      hg_int.sub hlim_int
    rw [(integral_sub hg_int hlim_int).symm,
      ofReal_integral_eq_lintegral_ofReal hsub (hlim_le_g.mono fun x hx ↦ sub_nonneg.2 hx)]
    calc ∫⁻ x, ENNReal.ofReal (g x - Filter.limsup (fun n ↦ f n x) atTop) ∂μ
        ≤ ∫⁻ x, Filter.liminf (fun n ↦ F n x) atTop ∂μ := lintegral_mono_ae hpt_liminf
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ x, F n x ∂μ) atTop := lintegral_liminf_le' (u := atTop) hF_meas
      _ = Filter.liminf (fun n ↦ ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, f n x ∂μ)) atTop := by
          congr 1; ext n; rw [hF_int n, integral_sub hg_int (hf_int n)]
  have hint_abs : ∀ n : ℕ, |∫ x, f n x ∂μ| ≤ ∫ x, g x ∂μ := fun n ↦ by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hg_int ((hbound n).mono fun x hx ↦ by rwa [Real.norm_eq_abs])
  rw [liminf_ofReal_sub_eq_ofReal_sub_limsup hint_abs] at hlhs
  have hint_bd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ ∫ x, f n x ∂μ) :=
    isBoundedUnder_of ⟨-(∫ x, g x ∂μ), fun n ↦ (abs_le.1 (hint_abs n)).1⟩
  have hrhs_nn : 0 ≤ ∫ x, g x ∂μ - Filter.limsup (fun n ↦ ∫ x, f n x ∂μ) atTop := by
    have hle := Filter.limsup_le_of_le hint_bd_ge.isCoboundedUnder_le
      (Eventually.of_forall fun n ↦ (le_abs_self _).trans (hint_abs n))
    linarith
  linarith [(ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hlhs]

/-- Countable `EReal` representation of `clarkeDirDeriv f v w` using any countable dense sequence
`d : ℕ → E` and positive rationals `q : ℚ`. -/
private lemma clarkeDirDeriv_eq_toReal_iInf_iSup_dense
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : LocallyLipschitzOn Set.univ f) {d : ℕ → E} (hd : DenseRange d) (v w : E) :
    (clarkeDirDeriv f v w : EReal) =
      ⨅ m : ℕ, ⨆ n : ℕ, ⨆ q : ℚ,
        if ‖d n - v‖ < 1 / ((m : ℝ) + 1) ∧ (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1)
        then (((f (d n + (q : ℝ) • w) - f (d n)) / (q : ℝ) : ℝ) : EReal)
        else ⊥ := by
  let g : ℕ → ℕ → ℚ → EReal := fun m n q ↦
    if ‖d n - v‖ < 1 / ((m : ℝ) + 1) ∧ (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1)
    then (((f (d n + (q : ℝ) • w) - f (d n)) / (q : ℝ) : ℝ) : EReal)
    else ⊥
  have hcont : Continuous f := continuousOn_univ.1 hf.continuousOn
  refine le_antisymm ?_ ?_
  · refine le_iInf fun m ↦ ?_
    set S : EReal := ⨆ n : ℕ, ⨆ q : ℚ, g m n q
    rcases eq_top_or_lt_top S with htop | hlt_top
    · rw [htop]; exact le_top
    · have hle_S : ∀ r : ℝ, S < (r : EReal) → clarkeDirDeriv f v w ≤ r := fun r hr ↦ by
        rw [clarkeDirDeriv_eq_sInf]
        refine csInf_le (isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hf (mem_univ v) w) ?_
        filter_upwards [prod_mem_prod
          (Metric.ball_mem_nhds v (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
          (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))] with y ⟨hy, ht₀, ht₁⟩
        by_contra hlt
        push Not at hlt
        have hquot_cont :
            ContinuousAt (fun z : E × ℝ ↦ (f (z.1 + z.2 • w) - f z.1) / z.2) y := by
          have h1 : ContinuousAt (fun z : E × ℝ ↦ f (z.1 + z.2 • w) - f z.1) y := by
            fun_prop
          exact h1.div continuous_snd.continuousAt ht₀.ne'
        have hopen := hquot_cont.eventually (lt_mem_nhds hlt)
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hopen
        rcases hopen with ⟨U, hU, V, hV, hUV⟩
        have hy_ball : Metric.ball v (1 / ((m : ℝ) + 1)) ∈ 𝓝 y.1 := Metric.isOpen_ball.mem_nhds hy
        obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hy_ball)
        obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hd y.1 r₁ hr₁
        have hdn_mem : d n ∈ Metric.ball y.1 r₁ := by rwa [Metric.mem_ball, dist_comm]
        have hdn_U : U (d n) := (hball₁ hdn_mem).1
        have hdn_ball : ‖d n - v‖ < 1 / ((m : ℝ) + 1) := by
          simpa [Metric.mem_ball, dist_eq_norm] using (hball₁ hdn_mem).2
        obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1
          (Filter.inter_mem hV (isOpen_Ioo.mem_nhds ⟨ht₀, ht₁⟩))
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right y.2 (half_pos hr₂))
        have hq_ball : (q : ℝ) ∈ Metric.ball y.2 r₂ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hq_gt)]; linarith
        have hq_V : V (q : ℝ) := (hball₂ hq_ball).1
        have hq_Ioo : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1) := (hball₂ hq_ball).2
        have hg_eq : g m n q = (((f (d n + (q : ℝ) • w) - f (d n)) / (q : ℝ) : ℝ) : EReal) := by
          dsimp only [g]; split_ifs with hc
          · rfl
          · exact absurd ⟨hdn_ball, hq_Ioo.1, hq_Ioo.2⟩ hc
        have hle_sup : (((f (d n + (q : ℝ) • w) - f (d n)) / (q : ℝ) : ℝ) : EReal) ≤ S := by
          rw [← hg_eq]; exact le_iSup_of_le n (le_iSup_of_le q le_rfl)
        exact not_lt_of_ge ((EReal.coe_lt_coe_iff.2 (hUV hdn_U hq_V)).trans_le hle_sup).le hr
      have hne_bot : S ≠ ⊥ := by
        obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hd v (1 / ((m : ℝ) + 1)) (by positivity)
        obtain ⟨q, hq0, hq1⟩ :=
          exists_rat_btwn (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
        have hdn_v : ‖d n - v‖ < 1 / ((m : ℝ) + 1) := by rwa [← dist_eq_norm, dist_comm]
        have hg_eq : g m n q = (((f (d n + (q : ℝ) • w) - f (d n)) / (q : ℝ) : ℝ) : EReal) := by
          dsimp only [g]; split_ifs with hc
          · rfl
          · exact absurd ⟨hdn_v, hq0, hq1⟩ hc
        intro hbot
        have hle : (((f (d n + (q : ℝ) • w) - f (d n)) / (q : ℝ) : ℝ) : EReal) ≤ ⊥ := by
          rw [← hg_eq, ← hbot]; exact le_iSup_of_le n (le_iSup_of_le q le_rfl)
        exact absurd (le_bot_iff.1 hle) (EReal.coe_ne_bot _)
      set s : ℝ := S.toReal
      have hs : (s : EReal) = S := EReal.coe_toReal hlt_top.ne hne_bot
      rw [← hs, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hlt : S < ((s + ε / 2 : ℝ) : EReal) := by
        rw [← hs, EReal.coe_lt_coe_iff]; linarith
      exact (hle_S (s + ε / 2) hlt).trans_lt (by linarith)
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    obtain ⟨r, hr₁, hr₂⟩ := EReal.exists_between_coe_real hy
    have hev := Filter.eventually_lt_of_limsup_lt (EReal.coe_lt_coe_iff.1 hr₁)
      (isBoundedUnder_le_clarkeDirDeriv isOpen_univ hf (mem_univ v) w)
    rw [Filter.eventually_prod_iff] at hev
    rcases hev with ⟨P, hP, Q, hQ, hPQ⟩
    obtain ⟨δ, hδ, hPball⟩ := Metric.mem_nhds_iff.1 hP
    obtain ⟨η, hη, hQball⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 hQ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ hη)
    refine (iInf_le _ m).trans ((iSup_le fun n ↦ iSup_le fun q ↦ ?_).trans hr₂.le)
    split_ifs with hcond
    · rcases hcond with ⟨hn_ball, hq0, hq1⟩
      have hdn_P : P (d n) := hPball <| Metric.mem_ball.2 <| by
        rw [dist_eq_norm]; exact hn_ball.trans (hm.trans_le (min_le_left _ _))
      have hq_Q : Q (q : ℝ) := hQball ⟨hq0, hq1.trans (hm.trans_le (min_le_right _ _))⟩
      exact EReal.coe_le_coe_iff.2 (hPQ hdn_P hq_Q).le
    · exact bot_le

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `AEStronglyMeasurable` for `x ↦ clarkeDirDeriv (j x) (u x) (v x)` when `j` is a Carathéodory
locally Lipschitz integrand on a finite-dimensional real normed space `E`. -/
theorem aestronglyMeasurable_clarkeDirDeriv_comp {j : α → E → ℝ} {u v : α → E}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x))
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x ↦ clarkeDirDeriv (j x) (u x) (v x)) μ := by
  have hj_cont : ∀ᵐ x ∂μ, Continuous (j x) :=
    hj_loc.mono fun x hx ↦ continuousOn_univ.1 hx.continuousOn
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let g : ℕ → ℕ → ℚ → α → EReal := fun m n q x ↦
    if ‖d n - u x‖ < 1 / ((m : ℝ) + 1) ∧ (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1)
    then (((j x (d n + (q : ℝ) • v x) - j x (d n)) / (q : ℝ) : ℝ) : EReal)
    else ⊥
  have hg_meas : ∀ m n q, AEMeasurable (g m n q) μ := fun m n q ↦ by
    have hq_val : AEMeasurable
        (fun x ↦ (((j x (d n + (q : ℝ) • v x) - j x (d n)) / (q : ℝ) : ℝ) : EReal)) μ := by
      have hcomp : AEStronglyMeasurable (fun x ↦ j x (d n + (q : ℝ) • v x)) μ :=
        aestronglyMeasurable_comp_of_caratheodory hj_meas hj_cont
          (aestronglyMeasurable_const.add (hv.const_smul (q : ℝ)))
      have hdiff : AEStronglyMeasurable
          (fun x ↦ (j x (d n + (q : ℝ) • v x) - j x (d n)) / (q : ℝ)) μ := by
        have hsmul := (hcomp.sub (hj_meas (d n))).const_smul ((q : ℝ)⁻¹)
        refine hsmul.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.smul_apply, Pi.sub_apply]
        rw [smul_eq_mul, ← div_eq_inv_mul]
      exact hdiff.aemeasurable.coe_real_ereal
    by_cases hq_cond : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1)
    · let u_mk : α → E := hu.mk u
      have hnorm_sm : StronglyMeasurable (fun x ↦ ‖d n - u_mk x‖) :=
        (stronglyMeasurable_const.sub hu.stronglyMeasurable_mk).norm
      let s : Set α := {x | ‖d n - u_mk x‖ < 1 / ((m : ℝ) + 1)}
      have hs_meas : MeasurableSet s := measurableSet_lt hnorm_sm.measurable measurable_const
      let f_mk : α → EReal := hq_val.mk _
      refine ⟨s.piecewise f_mk (fun _ ↦ (⊥ : EReal)),
        hq_val.measurable_mk.piecewise hs_meas measurable_const, ?_⟩
      filter_upwards [hu.ae_eq_mk, hq_val.ae_eq_mk] with x hxu hxf
      change (if ‖d n - u x‖ < 1 / ((m : ℝ) + 1) ∧
            (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 / ((m : ℝ) + 1)
          then (((j x (d n + (q : ℝ) • v x) - j x (d n)) / (q : ℝ) : ℝ) : EReal) else ⊥) =
        if ‖d n - u_mk x‖ < 1 / ((m : ℝ) + 1) then f_mk x else ⊥
      change u x = u_mk x at hxu; rw [hxu]
      split_ifs with h1 h2 h2
      · exact hxf
      · exact absurd h1.1 h2
      · exact absurd ⟨h2, hq_cond.1, hq_cond.2⟩ h1
      · rfl
    · refine ⟨fun _ ↦ (⊥ : EReal), measurable_const, ae_of_all _ fun x ↦ ?_⟩
      dsimp only [g]; split_ifs with hc
      · exact absurd ⟨hc.2.1, hc.2.2⟩ hq_cond
      · rfl
  have hinf_meas : AEMeasurable (fun x ↦ ⨅ m : ℕ, ⨆ n : ℕ, ⨆ q : ℚ, g m n q x) μ :=
    AEMeasurable.iInf fun m ↦ AEMeasurable.iSup fun n ↦ AEMeasurable.iSup fun q ↦ hg_meas m n q
  have hae_eq : (fun x ↦ (⨅ m : ℕ, ⨆ n : ℕ, ⨆ q : ℚ, g m n q x).toReal) =ᵐ[μ]
      fun x ↦ clarkeDirDeriv (j x) (u x) (v x) := by
    filter_upwards [hj_loc] with x hx_loc
    rw [← clarkeDirDeriv_eq_toReal_iInf_iSup_dense hx_loc hd (u x) (v x), EReal.toReal_coe]
  exact (hinf_meas.ereal_toReal.congr hae_eq).aestronglyMeasurable

variable [IsFiniteMeasure μ]

/-- Integrability of `x ↦ clarkeDirDeriv (j x) (u x) (v x)` for `u, v : Lp E 2 μ`. -/
theorem integrable_clarkeDirDeriv_comp {j : α → E → ℝ} {c : ℝ}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x))
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ζ ∈ clarkeSubdiff (j x) z, ‖ζ‖ ≤ c * (1 + ‖z‖))
    (u v : Lp E 2 μ) :
    Integrable (fun x ↦ clarkeDirDeriv (j x) (u x) (v x)) μ := by
  have hmeas := aestronglyMeasurable_clarkeDirDeriv_comp hj_meas hj_loc
    (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)
  have hdom_int : Integrable (fun x ↦ c * (1 + ‖u x‖) * ‖v x‖) μ := by
    have heq : (fun x ↦ c * (1 + ‖u x‖) * ‖v x‖) = fun x ↦ c * (‖v x‖ + ‖u x‖ * ‖v x‖) := by
      ext x; ring
    rw [heq]; exact ((integrable_norm_Lp v).add (integrable_norm_mul_norm_Lp u v)).const_mul c
  refine hdom_int.mono' hmeas ?_
  filter_upwards [hj_loc, hj_growth] with x hx_loc hx_growth
  rw [Real.norm_eq_abs]
  exact abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hx_loc hx_growth (u x) (v x)

/-- Fast-converging `L²` sequence `(w n)` with `‖w n - u‖ < 2⁻ⁿ` admits an `L²` envelope `S`
such that `w n x → u x` and `‖w n x‖ ≤ ‖u x‖ + ‖S x‖` for `μ`-a.e. `x`. -/
private lemma exists_Lp_envelope_of_geometric_dist {α' F : Type*} [MeasurableSpace α']
    {ν : Measure α'} [NormedAddCommGroup F] {u : Lp F 2 ν} {w : ℕ → Lp F 2 ν}
    (hw : ∀ n : ℕ, ‖w n - u‖ < ((1 : ℝ) / 2) ^ n) :
    ∃ S : Lp ℝ 2 ν, (∀ᵐ x ∂ν, Tendsto (fun n ↦ w n x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂ν, ∀ n : ℕ, ‖w n x‖ ≤ ‖u x‖ + ‖S x‖) := by
  let d_lp : ℕ → Lp ℝ 2 ν := fun n ↦ MemLp.toLp (fun x ↦ ‖(w n - u) x‖) (Lp.memLp (w n - u)).norm
  have hd_norm : ∀ n : ℕ, ‖d_lp n‖ < ((1 : ℝ) / 2) ^ n := fun n ↦ by
    have h1 : ‖d_lp n‖ = ‖w n - u‖ := by
      rw [Lp.norm_toLp, Lp.norm_def,
        eLpNorm_norm ((w n - u : Lp F 2 ν) : α' → F) (Lp.aestronglyMeasurable (w n - u))]
    rw [h1]; exact hw n
  have hd_sum : Summable (fun n : ℕ ↦ ‖d_lp n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (hd_norm n).le) summable_geometric_two
  have hd_ne_top : (∑' n : ℕ, ‖d_lp n‖ₑ) ≠ ⊤ := by
    have htsum : ∑' n : ℕ, ‖d_lp n‖ₑ = ENNReal.ofReal (∑' n : ℕ, ‖d_lp n‖) := by
      simp_rw [← ofReal_norm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hd_sum).symm
    rw [htsum]; exact ENNReal.ofReal_ne_top
  let S : Lp ℝ 2 ν := ∑' n : ℕ, d_lp n
  have hS_ae : ∀ᵐ x ∂ν, HasSum (fun n ↦ d_lp n x) (S x) := Lp.hasSum_coeFn_tsum hd_ne_top
  have hd_ae : ∀ᵐ x ∂ν, ∀ n : ℕ, d_lp n x = ‖w n x - u x‖ := ae_all_iff.2 fun n ↦ by
    filter_upwards [MemLp.coeFn_toLp (Lp.memLp (w n - u)).norm, Lp.coeFn_sub (w n) u] with x h1 h2
    rw [h1, h2, Pi.sub_apply]
  refine ⟨S, ?_, ?_⟩
  · filter_upwards [hS_ae, hd_ae] with x hxS hxd
    exact tendsto_iff_norm_sub_tendsto_zero.2 (hxS.summable.tendsto_atTop_zero.congr hxd)
  · filter_upwards [hS_ae, hd_ae] with x hxS hxd n
    have hle : d_lp n x ≤ S x := by
      rw [← hxS.tsum_eq]
      exact Summable.le_tsum hxS.summable n fun k _ ↦ by rw [hxd k]; exact norm_nonneg _
    rw [hxd n] at hle
    have htri : ‖w n x‖ ≤ ‖w n x - u x‖ + ‖u x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w n x - u x) (u x)
    linarith [le_abs_self (S x), Real.norm_eq_abs (S x)]

/-- **Fatou upper bound for Clarke directional derivatives of integral functionals**: under
Carathéodory measurability, a.e. local Lipschitzness, linear Clarke subgradient growth, and
`Integrable (fun x ↦ j x 0) μ`,
`clarkeDirDeriv (integralFunctional μ j) u v ≤ ∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ`. -/
theorem clarkeDirDeriv_integralFunctional_le {j : α → E → ℝ} {c : ℝ}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ζ ∈ clarkeSubdiff (j x) z, ‖ζ‖ ≤ c * (1 + ‖z‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ) (u v : Lp E 2 μ) :
    clarkeDirDeriv (integralFunctional μ j) u v ≤
      ∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ := by
  let J : Lp E 2 μ → ℝ := integralFunctional μ j
  have hJ_loc : LocallyLipschitzOn Set.univ J :=
    locallyLipschitzOn_integralFunctional hj_meas hj_loc hc hj_growth hj0
  have hex : ∀ n : ℕ, ∃ p : Lp E 2 μ × ℝ,
      ‖p.1 - u‖ < ((1 : ℝ) / 2) ^ n ∧ (0 : ℝ) < p.2 ∧ p.2 < ((1 : ℝ) / 2) ^ n ∧
      clarkeDirDeriv J u v - 1 / ((n : ℝ) + 1) < (J (p.1 + p.2 • v) - J p.1) / p.2 := fun n ↦ by
    have hlt : clarkeDirDeriv J u v - 1 / ((n : ℝ) + 1) < clarkeDirDeriv J u v := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hJ_loc (mem_univ u) v) hlt
    have hmem : {p : Lp E 2 μ × ℝ |
        ‖p.1 - u‖ < ((1 : ℝ) / 2) ^ n ∧ (0 : ℝ) < p.2 ∧ p.2 < ((1 : ℝ) / 2) ^ n} ∈
        𝓝 u ×ˢ 𝓝[>] (0 : ℝ) :=
      Filter.mem_of_superset (prod_mem_prod
        (Metric.ball_mem_nhds u (by positivity : (0 : ℝ) < ((1 : ℝ) / 2) ^ n))
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((1 : ℝ) / 2) ^ n))) fun p hp ↦
        ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hp.1, hp.2.1, hp.2.2⟩
    obtain ⟨p, hp_gt, hp_mem⟩ := (hfreq.and_eventually hmem).exists
    exact ⟨p, hp_mem.1, hp_mem.2.1, hp_mem.2.2, hp_gt⟩
  choose seq hseq_u hseq_tpos hseq_tlt hseq_gt using hex
  let w : ℕ → Lp E 2 μ := fun n ↦ (seq n).1
  let t : ℕ → ℝ := fun n ↦ (seq n).2
  obtain ⟨S_lp, hw_tendsto_ae, hw_dom_ae⟩ := exists_Lp_envelope_of_geometric_dist hseq_u
  have ht_tendsto : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun n ↦ (hseq_tpos n).le) (fun n ↦ (hseq_tlt n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)),
      Eventually.of_forall hseq_tpos⟩
  have ht_le1 : ∀ n : ℕ, t n ≤ 1 := fun n ↦
    (hseq_tlt n).le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  let q : ℕ → α → ℝ := fun n x ↦ (j x (w n x + t n • v x) - j x (w n x)) / t n
  have hq_ae : ∀ n : ℕ, (fun x ↦ j x ((w n + t n • v) x) - j x (w n x)) =ᵐ[μ]
      fun x ↦ j x (w n x + t n • v x) - j x (w n x) := fun n ↦ by
    filter_upwards [Lp.coeFn_add (w n) (t n • v), Lp.coeFn_smul (t n) v] with x hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  have hq_int : ∀ n : ℕ, Integrable (q n) μ := fun n ↦
    (((integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0
      (w n + t n • v)).sub (integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth
        hj0 (w n))).congr (hq_ae n)).div_const (t n)
  have hq_integral_eq : ∀ n : ℕ, ∫ x, q n x ∂μ = (J (w n + t n • v) - J (w n)) / t n := fun n ↦ by
    dsimp only [q, J, integralFunctional]
    rw [integral_div, integral_congr_ae (hq_ae n).symm,
      integral_sub (integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0 _)
        (integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0 _)]
  let G : α → ℝ := fun x ↦ c * (1 + ‖u x‖ + ‖S_lp x‖ + ‖v x‖) * ‖v x‖
  have hG_int : Integrable G μ := by
    have heq : G = fun x ↦
        c * (((‖v x‖ + ‖u x‖ * ‖v x‖) + ‖S_lp x‖ * ‖v x‖) + ‖v x‖ * ‖v x‖) := by
      ext x; dsimp only [G]; ring
    rw [heq]
    exact ((((integrable_norm_Lp v).add (integrable_norm_mul_norm_Lp u v)).add
      (integrable_norm_mul_norm_Lp S_lp v)).add (integrable_norm_mul_norm_Lp v v)).const_mul c
  have hq_dom : ∀ n : ℕ, ∀ᵐ x ∂μ, |q n x| ≤ G x := fun n ↦ by
    filter_upwards [hj_loc, hj_growth, hw_dom_ae] with x hx_loc hx_growth hwn
    have ht_pos : 0 < t n := hseq_tpos n
    have hlip := abs_sub_le_of_clarkeSubdiff_growth hx_loc hc hx_growth
      (w n x + t n • v x) (w n x)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip
    have hshift_le : ‖w n x + t n • v x‖ ≤ ‖u x‖ + ‖S_lp x‖ + ‖v x‖ :=
      calc ‖w n x + t n • v x‖ ≤ ‖w n x‖ + ‖t n • v x‖ := norm_add_le _ _
        _ = ‖w n x‖ + t n * ‖v x‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ (‖u x‖ + ‖S_lp x‖) + 1 * ‖v x‖ := add_le_add (hwn n)
            (mul_le_mul_of_nonneg_right (ht_le1 n) (norm_nonneg _))
        _ = ‖u x‖ + ‖S_lp x‖ + ‖v x‖ := by ring
    have hmax : max ‖w n x + t n • v x‖ ‖w n x‖ ≤ ‖u x‖ + ‖S_lp x‖ + ‖v x‖ :=
      max_le hshift_le (by linarith [hwn n, norm_nonneg (v x)])
    dsimp only [q, G]
    rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
    calc |j x (w n x + t n • v x) - j x (w n x)|
        ≤ c * (1 + max ‖w n x + t n • v x‖ ‖w n x‖) * (t n * ‖v x‖) := hlip
      _ ≤ c * (1 + (‖u x‖ + ‖S_lp x‖ + ‖v x‖)) * (t n * ‖v x‖) := by gcongr
      _ = c * (1 + ‖u x‖ + ‖S_lp x‖ + ‖v x‖) * ‖v x‖ * t n := by ring
  have hlimsup_meas : AEStronglyMeasurable (fun x ↦ Filter.limsup (fun n ↦ q n x) atTop) μ := by
    have hereal : AEMeasurable (fun x ↦ ⨅ m : ℕ, ⨆ n : ℕ, ((q (n + m) x : ℝ) : EReal)) μ :=
      AEMeasurable.iInf fun m ↦ AEMeasurable.iSup fun n ↦
        (hq_int (n + m)).aestronglyMeasurable.aemeasurable.coe_real_ereal
    have hae : (fun x ↦ (⨅ m : ℕ, ⨆ n : ℕ, ((q (n + m) x : ℝ) : EReal)).toReal) =ᵐ[μ]
        fun x ↦ Filter.limsup (fun n ↦ q n x) atTop := by
      filter_upwards [ae_all_iff.2 hq_dom] with x hx
      have hbd_le : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ q n x) :=
        isBoundedUnder_of ⟨G x, fun n ↦ (le_abs_self _).trans (hx n)⟩
      have hbd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ q n x) :=
        isBoundedUnder_of ⟨-G x, fun n ↦ (abs_le.1 (hx n)).1⟩
      have h1 : Filter.limsup (fun n ↦ ((q n x : ℝ) : EReal)) atTop =
          ((Filter.limsup (fun n ↦ q n x) atTop : ℝ) : EReal) := by
        have h := Monotone.map_limsSup_of_continuousAt
          (F := atTop.map (fun n ↦ q n x)) (f := ((↑) : ℝ → EReal))
          (fun _ _ hab ↦ EReal.coe_le_coe_iff.2 hab) continuous_coe_real_ereal.continuousAt
          hbd_le hbd_ge.isCoboundedUnder_le
        simpa [Filter.limsup, Filter.map_map, Function.comp_def] using h.symm
      rw [← Filter.limsup_eq_iInf_iSup_of_nat' (u := fun k : ℕ ↦ ((q k x : ℝ) : EReal)),
        h1, EReal.toReal_coe]
    exact (hereal.ereal_toReal.congr hae).aestronglyMeasurable
  have hlimsup_int : Integrable (fun x ↦ Filter.limsup (fun n ↦ q n x) atTop) μ := by
    refine hG_int.mono' hlimsup_meas ?_
    filter_upwards [ae_all_iff.2 hq_dom] with x hx
    rw [Real.norm_eq_abs, abs_le]
    have hbd_le : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ q n x) :=
      isBoundedUnder_of ⟨G x, fun n ↦ (le_abs_self _).trans (hx n)⟩
    have hbd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ q n x) :=
      isBoundedUnder_of ⟨-G x, fun n ↦ (abs_le.1 (hx n)).1⟩
    exact ⟨Filter.le_limsup_of_frequently_le
        (Eventually.of_forall fun n ↦ (abs_le.1 (hx n)).1).frequently hbd_le,
      Filter.limsup_le_of_le hbd_ge.isCoboundedUnder_le
        (Eventually.of_forall fun n ↦ (le_abs_self _).trans (hx n))⟩
  have hlimsup_pt_le : ∀ᵐ x ∂μ,
      Filter.limsup (fun n ↦ q n x) atTop ≤ clarkeDirDeriv (j x) (u x) (v x) := by
    filter_upwards [hj_loc, hw_tendsto_ae, ae_all_iff.2 hq_dom] with x hx_loc hx_tend hx_dom
    have hbd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ q n x) :=
      isBoundedUnder_of ⟨-G x, fun n ↦ (abs_le.1 (hx_dom n)).1⟩
    rw [clarkeDirDeriv_def]
    exact Filter.limsup_le_limsup_of_le (hx_tend.prodMk ht_tendsto) hbd_ge.isCoboundedUnder_le
      (isBoundedUnder_le_clarkeDirDeriv isOpen_univ hx_loc (mem_univ (u x)) (v x))
  have hcl_le_limsup : clarkeDirDeriv J u v ≤ Filter.limsup (fun n ↦ ∫ x, q n x ∂μ) atTop := by
    have hbd_le : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ∫ x, q n x ∂μ) :=
      isBoundedUnder_of ⟨∫ x, G x ∂μ, fun n ↦
        integral_mono_ae (hq_int n) hG_int ((hq_dom n).mono fun x hx ↦ (le_abs_self _).trans hx)⟩
    have hbd_ge :
        atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦ clarkeDirDeriv J u v - 1 / ((n : ℝ) + 1)) :=
      isBoundedUnder_of ⟨clarkeDirDeriv J u v - 1, fun n ↦ by
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith⟩
    have htend : Tendsto (fun n : ℕ ↦ clarkeDirDeriv J u v - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (clarkeDirDeriv J u v)) := by
      have hsub := (tendsto_const_nhds (x := clarkeDirDeriv J u v)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at hsub
    exact htend.limsup_eq.symm.trans_le (Filter.limsup_le_limsup
      (Eventually.of_forall fun n ↦ (hq_integral_eq n).symm ▸ (hseq_gt n).le)
      hbd_ge.isCoboundedUnder_le hbd_le)
  exact (hcl_le_limsup.trans
    (limsup_integral_le_integral_limsup_of_abs_le hq_int hG_int hq_dom hlimsup_int)).trans
    (integral_mono_ae hlimsup_int (integrable_clarkeDirDeriv_comp hj_meas hj_loc hj_growth u v)
      hlimsup_pt_le)

/-! ### Linear growth, relaxed monotonicity, and perturbation bounds -/

/-- Dual-norm bound on Clarke subgradients of `VariationalAnalysis.integralFunctional μ j`:
every `ζ ∈ clarkeSubdiff (integralFunctional μ j) u` satisfies
`‖ζ‖ ≤ c * (√(μ.real Set.univ) + ‖u‖)`. -/
theorem norm_le_of_mem_clarkeSubdiff_integralFunctional {j : α → E → ℝ} {c : ℝ}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j x) z, ‖ξ‖ ≤ c * (1 + ‖z‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ)
    {u : Lp E 2 μ} {ζ : Lp E 2 μ →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff (integralFunctional μ j) u) :
    ‖ζ‖ ≤ c * (√(μ.real Set.univ) + ‖u‖) := by
  have hbound_dir : ∀ v : Lp E 2 μ, ζ v ≤ c * (√(μ.real Set.univ) + ‖u‖) * ‖v‖ := fun v ↦ by
    have h1 : ζ v ≤ ∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ :=
      (hζ v).trans (clarkeDirDeriv_integralFunctional_le hj_meas hj_loc hc hj_growth hj0 u v)
    have hv1 := integrable_norm_Lp v
    have huv := integrable_norm_mul_norm_Lp u v
    have hdom_int : Integrable (fun x ↦ c * (1 + ‖u x‖) * ‖v x‖) μ := by
      have heq : (fun x ↦ c * (1 + ‖u x‖) * ‖v x‖) = fun x ↦ c * (‖v x‖ + ‖u x‖ * ‖v x‖) := by
        ext x; ring
      rw [heq]; exact (hv1.add huv).const_mul c
    have h2 : ∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ ≤
        ∫ x, c * (1 + ‖u x‖) * ‖v x‖ ∂μ := by
      refine integral_mono_ae
        (integrable_clarkeDirDeriv_comp hj_meas hj_loc hj_growth u v) hdom_int ?_
      filter_upwards [hj_loc, hj_growth] with x hx_loc hx_growth
      exact (le_abs_self _).trans
        (abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hx_loc hx_growth (u x) (v x))
    have h3 : ∫ x, c * (1 + ‖u x‖) * ‖v x‖ ∂μ ≤ c * (√(μ.real Set.univ) + ‖u‖) * ‖v‖ := by
      have heq : (fun x ↦ c * (1 + ‖u x‖) * ‖v x‖) = fun x ↦ c * (‖v x‖ + ‖u x‖ * ‖v x‖) := by
        ext x; ring
      rw [heq, integral_const_mul, integral_add hv1 huv]
      have hcs1 := integral_norm_Lp_le v
      have hcs2 := integral_norm_mul_norm_Lp_le u v
      calc c * ((∫ x, ‖v x‖ ∂μ) + ∫ x, ‖u x‖ * ‖v x‖ ∂μ)
          ≤ c * (√(μ.real Set.univ) * ‖v‖ + ‖u‖ * ‖v‖) := by gcongr
        _ = c * (√(μ.real Set.univ) + ‖u‖) * ‖v‖ := by ring
    exact h1.trans (h2.trans h3)
  refine ζ.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have hneg := hbound_dir (-v)
  rw [ζ.map_neg, norm_neg] at hneg
  exact ⟨by linarith, hbound_dir v⟩

/-- Linear-growth corollary of `norm_le_of_mem_clarkeSubdiff_integralFunctional`:
`‖ζ‖ ≤ (c * max (√(μ.real Set.univ)) 1) * (1 + ‖u‖)`. -/
theorem norm_le_linear_of_mem_clarkeSubdiff_integralFunctional {j : α → E → ℝ} {c : ℝ}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j x) z, ‖ξ‖ ≤ c * (1 + ‖z‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ)
    {u : Lp E 2 μ} {ζ : Lp E 2 μ →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff (integralFunctional μ j) u) :
    ‖ζ‖ ≤ (c * max (√(μ.real Set.univ)) 1) * (1 + ‖u‖) := by
  have h := norm_le_of_mem_clarkeSubdiff_integralFunctional hj_meas hj_loc hc hj_growth hj0 hζ
  have hm1 : √(μ.real Set.univ) ≤ max (√(μ.real Set.univ)) 1 := le_max_left _ _
  have hm2 : (1 : ℝ) ≤ max (√(μ.real Set.univ)) 1 := le_max_right _ _
  calc ‖ζ‖ ≤ c * (√(μ.real Set.univ) + ‖u‖) := h
    _ ≤ c * (max (√(μ.real Set.univ)) 1 * 1 + max (√(μ.real Set.univ)) 1 * ‖u‖) := by
        gcongr
        · linarith
        · exact le_mul_of_one_le_left (norm_nonneg u) hm2
    _ = (c * max (√(μ.real Set.univ)) 1) * (1 + ‖u‖) := by ring

/-- **Relaxed monotonicity transfer**: if `j x` satisfies the pointwise relaxed monotonicity
condition
`clarkeDirDeriv (j x) s₁ (s₂ - s₁) + clarkeDirDeriv (j x) s₂ (s₁ - s₂) ≤ α_j * ‖s₁ - s₂‖ ^ 2`
for `μ`-a.e. `x`, then every `ζ₁ ∈ clarkeSubdiff (integralFunctional μ j) u₁` and
`ζ₂ ∈ clarkeSubdiff (integralFunctional μ j) u₂` satisfy
`-α_j * ‖u₁ - u₂‖ ^ 2 ≤ (ζ₁ - ζ₂) (u₁ - u₂)`. -/
theorem relaxedMonotone_clarkeSubdiff_integralFunctional {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {j : α → F → ℝ} {c α_j : ℝ}
    (hj_meas : ∀ z : F, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : F, ∀ ξ ∈ clarkeSubdiff (j x) z, ‖ξ‖ ≤ c * (1 + ‖z‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ)
    (hrm : ∀ᵐ x ∂μ, ∀ s₁ s₂ : F,
      clarkeDirDeriv (j x) s₁ (s₂ - s₁) + clarkeDirDeriv (j x) s₂ (s₁ - s₂) ≤
        α_j * ‖s₁ - s₂‖ ^ 2)
    {u₁ u₂ : Lp F 2 μ} {ζ₁ ζ₂ : Lp F 2 μ →L[ℝ] ℝ}
    (hζ₁ : ζ₁ ∈ clarkeSubdiff (integralFunctional μ j) u₁)
    (hζ₂ : ζ₂ ∈ clarkeSubdiff (integralFunctional μ j) u₂) :
    -α_j * ‖u₁ - u₂‖ ^ 2 ≤ (ζ₁ - ζ₂) (u₁ - u₂) := by
  have h1 : ζ₁ (u₂ - u₁) ≤ ∫ x, clarkeDirDeriv (j x) (u₁ x) ((u₂ - u₁) x) ∂μ :=
    (hζ₁ (u₂ - u₁)).trans
      (clarkeDirDeriv_integralFunctional_le hj_meas hj_loc hc hj_growth hj0 u₁ (u₂ - u₁))
  have h2 : ζ₂ (u₁ - u₂) ≤ ∫ x, clarkeDirDeriv (j x) (u₂ x) ((u₁ - u₂) x) ∂μ :=
    (hζ₂ (u₁ - u₂)).trans
      (clarkeDirDeriv_integralFunctional_le hj_meas hj_loc hc hj_growth hj0 u₂ (u₁ - u₂))
  have hint1 := integrable_clarkeDirDeriv_comp hj_meas hj_loc hj_growth u₁ (u₂ - u₁)
  have hint2 := integrable_clarkeDirDeriv_comp hj_meas hj_loc hj_growth u₂ (u₁ - u₂)
  have hsq_int : Integrable (fun x ↦ α_j * ‖(u₁ - u₂) x‖ ^ 2) μ :=
    ((Lp.memLp (u₁ - u₂)).norm.integrable_sq).const_mul α_j
  have hsum_le : ∫ x, clarkeDirDeriv (j x) (u₁ x) ((u₂ - u₁) x) ∂μ +
      ∫ x, clarkeDirDeriv (j x) (u₂ x) ((u₁ - u₂) x) ∂μ ≤ α_j * ‖u₁ - u₂‖ ^ 2 := by
    rw [← integral_add hint1 hint2, ← integral_norm_sq_Lp_eq (u₁ - u₂), ← integral_const_mul]
    refine integral_mono_ae (hint1.add hint2) hsq_int ?_
    filter_upwards [hrm, Lp.coeFn_sub u₂ u₁, Lp.coeFn_sub u₁ u₂] with x hx h21 h12
    rw [h21, h12, Pi.sub_apply, Pi.sub_apply]
    exact hx (u₁ x) (u₂ x)
  have hlin : (ζ₁ - ζ₂) (u₁ - u₂) = -(ζ₁ (u₂ - u₁) + ζ₂ (u₁ - u₂)) := by
    rw [(neg_sub u₁ u₂).symm, ζ₁.map_neg, sub_apply]; ring
  linarith

/-- Shared perturbation dual-norm reduction for two integral functionals. -/
private lemma opNorm_sub_clarkeSubdiff_integralFunctional_le
    {j j_δ : α → E → ℝ} {c c_δ M : ℝ} {g : α → ℝ}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j x) z, ‖ξ‖ ≤ c * (1 + ‖z‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ)
    (hjδ_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j_δ x z) μ)
    (hjδ_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j_δ x)) (hcδ : 0 ≤ c_δ)
    (hjδ_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j_δ x) z, ‖ξ‖ ≤ c_δ * (1 + ‖z‖))
    (hjδ0 : Integrable (fun x ↦ j_δ x 0) μ)
    {u : Lp E 2 μ} {ζ ζ_δ : Lp E 2 μ →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff (integralFunctional μ j) u)
    (hζδ : ζ_δ ∈ clarkeSubdiff (integralFunctional μ j_δ) u)
    (hM : 0 ≤ M)
    (hg_int : ∀ v : Lp E 2 μ, Integrable (fun x ↦ g x * ‖v x‖) μ)
    (hg_bd : ∀ v : Lp E 2 μ, ∫ x, g x * ‖v x‖ ∂μ ≤ M * ‖v‖)
    (hpert : ∀ᵐ x ∂μ, ∀ ξ ∈ clarkeSubdiff (j x) (u x), ∀ ξ_δ ∈ clarkeSubdiff (j_δ x) (u x),
      ‖ξ - ξ_δ‖ ≤ g x) :
    ‖ζ - ζ_δ‖ ≤ M := by
  have hdir : ∀ v : Lp E 2 μ, (ζ - ζ_δ) v ≤ M * ‖v‖ := fun v ↦ by
    have h1 : ζ v ≤ ∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ :=
      (hζ v).trans (clarkeDirDeriv_integralFunctional_le hj_meas hj_loc hc hj_growth hj0 u v)
    have h2 : ζ_δ (-v) ≤ ∫ x, clarkeDirDeriv (j_δ x) (u x) ((-v) x) ∂μ :=
      (hζδ (-v)).trans
        (clarkeDirDeriv_integralFunctional_le hjδ_meas hjδ_loc hcδ hjδ_growth hjδ0 u (-v))
    have hint1 := integrable_clarkeDirDeriv_comp hj_meas hj_loc hj_growth u v
    have hint2 := integrable_clarkeDirDeriv_comp hjδ_meas hjδ_loc hjδ_growth u (-v)
    have hpt : ∀ᵐ x ∂μ,
        clarkeDirDeriv (j x) (u x) (v x) + clarkeDirDeriv (j_δ x) (u x) ((-v) x) ≤
          g x * ‖v x‖ := by
      filter_upwards [hj_loc, hjδ_loc, hpert, Lp.coeFn_neg v] with x hloc hlocδ hpx hneg
      rw [hneg, Pi.neg_apply]
      obtain ⟨ξ, hξ, heq⟩ :=
        exists_mem_clarkeSubdiff_apply_eq isOpen_univ hloc (mem_univ (u x)) (v x)
      obtain ⟨ξ_δ, hξδ, heqδ⟩ :=
        exists_mem_clarkeSubdiff_apply_eq isOpen_univ hlocδ (mem_univ (u x)) (-(v x))
      rw [← heq, ← heqδ, ξ_δ.map_neg]
      calc ξ (v x) + -ξ_δ (v x) = (ξ - ξ_δ) (v x) := by rw [sub_apply]; ring
        _ ≤ ‖ξ - ξ_δ‖ * ‖v x‖ := ((Real.norm_eq_abs _).symm ▸ le_abs_self _).trans
            ((ξ - ξ_δ).le_opNorm (v x))
        _ ≤ g x * ‖v x‖ := mul_le_mul_of_nonneg_right (hpx ξ hξ ξ_δ hξδ) (norm_nonneg _)
    calc (ζ - ζ_δ) v = ζ v + ζ_δ (-v) := by rw [sub_apply, ζ_δ.map_neg]; ring
      _ ≤ ∫ x, clarkeDirDeriv (j x) (u x) (v x) +
            clarkeDirDeriv (j_δ x) (u x) ((-v) x) ∂μ :=
          (add_le_add h1 h2).trans_eq (integral_add hint1 hint2).symm
      _ ≤ ∫ x, g x * ‖v x‖ ∂μ := integral_mono_ae (hint1.add hint2) (hg_int v) hpt
      _ ≤ M * ‖v‖ := hg_bd v
  refine (ζ - ζ_δ).opNorm_le_bound hM fun v ↦ ?_
  have hneg := hdir (-v); rw [(ζ - ζ_δ).map_neg, norm_neg] at hneg
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hdir v⟩

/-- **Perturbation bound for two integral functionals (linear-growth variant)**: if `j` and `j_δ`
satisfy the standing hypotheses and `∀ᵐ x ∂μ, ∀ v, ∀ ξ ∈ clarkeSubdiff (j x) v,
∀ ξ_δ ∈ clarkeSubdiff (j_δ x) v, ‖ξ - ξ_δ‖ ≤ V_bar * ‖v‖` with `0 ≤ V_bar`, then every
`ζ ∈ clarkeSubdiff (integralFunctional μ j) u` and
`ζ_δ ∈ clarkeSubdiff (integralFunctional μ j_δ) u` satisfy `‖ζ - ζ_δ‖ ≤ V_bar * ‖u‖`. -/
theorem norm_sub_le_of_mem_clarkeSubdiff_integralFunctional_linear
    {j j_δ : α → E → ℝ} {c c_δ V_bar : ℝ}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j x) z, ‖ξ‖ ≤ c * (1 + ‖z‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ)
    (hjδ_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j_δ x z) μ)
    (hjδ_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j_δ x)) (hcδ : 0 ≤ c_δ)
    (hjδ_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j_δ x) z, ‖ξ‖ ≤ c_δ * (1 + ‖z‖))
    (hjδ0 : Integrable (fun x ↦ j_δ x 0) μ) (hV : 0 ≤ V_bar)
    (hpert : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j x) z, ∀ ξ_δ ∈ clarkeSubdiff (j_δ x) z,
      ‖ξ - ξ_δ‖ ≤ V_bar * ‖z‖)
    {u : Lp E 2 μ} {ζ ζ_δ : Lp E 2 μ →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff (integralFunctional μ j) u)
    (hζδ : ζ_δ ∈ clarkeSubdiff (integralFunctional μ j_δ) u) :
    ‖ζ - ζ_δ‖ ≤ V_bar * ‖u‖ :=
  opNorm_sub_clarkeSubdiff_integralFunctional_le (g := fun x ↦ V_bar * ‖u x‖)
    hj_meas hj_loc hc hj_growth hj0 hjδ_meas hjδ_loc hcδ hjδ_growth hjδ0 hζ hζδ (by positivity)
    (fun v ↦ by
      simpa [mul_assoc] using (integrable_norm_mul_norm_Lp u v).const_mul V_bar)
    (fun v ↦ by
      have heq : (fun x ↦ V_bar * ‖u x‖ * ‖v x‖) = fun x ↦ V_bar * (‖u x‖ * ‖v x‖) := by
        ext x; ring
      rw [heq, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_norm_mul_norm_Lp_le u v) hV).trans_eq (by ring))
    (hpert.mono fun x hx ↦ hx (u x))

/-- **Perturbation bound for two integral functionals (uniform-bound variant)**: if `j` and `j_δ`
satisfy the standing hypotheses and `∀ᵐ x ∂μ, ∀ v, ∀ ξ ∈ clarkeSubdiff (j x) v,
∀ ξ_δ ∈ clarkeSubdiff (j_δ x) v, ‖ξ - ξ_δ‖ ≤ V_bar` with `0 ≤ V_bar`, then every
`ζ ∈ clarkeSubdiff (integralFunctional μ j) u` and
`ζ_δ ∈ clarkeSubdiff (integralFunctional μ j_δ) u` satisfy
`‖ζ - ζ_δ‖ ≤ V_bar * √(μ.real Set.univ)`. -/
theorem norm_sub_le_of_mem_clarkeSubdiff_integralFunctional_const
    {j j_δ : α → E → ℝ} {c c_δ V_bar : ℝ}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x)) (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j x) z, ‖ξ‖ ≤ c * (1 + ‖z‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ)
    (hjδ_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j_δ x z) μ)
    (hjδ_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j_δ x)) (hcδ : 0 ≤ c_δ)
    (hjδ_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j_δ x) z, ‖ξ‖ ≤ c_δ * (1 + ‖z‖))
    (hjδ0 : Integrable (fun x ↦ j_δ x 0) μ) (hV : 0 ≤ V_bar)
    (hpert : ∀ᵐ x ∂μ, ∀ z : E, ∀ ξ ∈ clarkeSubdiff (j x) z, ∀ ξ_δ ∈ clarkeSubdiff (j_δ x) z,
      ‖ξ - ξ_δ‖ ≤ V_bar)
    {u : Lp E 2 μ} {ζ ζ_δ : Lp E 2 μ →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff (integralFunctional μ j) u)
    (hζδ : ζ_δ ∈ clarkeSubdiff (integralFunctional μ j_δ) u) :
    ‖ζ - ζ_δ‖ ≤ V_bar * √(μ.real Set.univ) :=
  opNorm_sub_clarkeSubdiff_integralFunctional_le (g := fun _ ↦ V_bar)
    hj_meas hj_loc hc hj_growth hj0 hjδ_meas hjδ_loc hcδ hjδ_growth hjδ0 hζ hζδ (by positivity)
    (fun v ↦ (integrable_norm_Lp v).const_mul V_bar)
    (fun v ↦ by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_norm_Lp_le v) hV).trans_eq (by ring))
    (hpert.mono fun x hx ↦ hx (u x))

end ClarkeFatou

end VariationalAnalysis
