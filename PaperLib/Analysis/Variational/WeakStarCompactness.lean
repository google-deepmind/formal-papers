/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weak-$^*$ Compactness on Finite-Measure Bochner Spaces and Hilbert Subsequences

This module establishes sequential weak compactness for norm-bounded sequences in real Hilbert
spaces, weak sequential closure of uniform almost-everywhere norm balls in `Lp E 2 μ`,
the upgrade from weak `L²` convergence with a uniform `L^∞` bound to weak-$^*$ ($\sigma(L^\infty,
L^1)$) convergence on finite-measure spaces, and sequential Banach–Alaoglu compactness for
`L^∞(μ; E)` in both general Bochner and interval-integral forms.

## Main declarations

* `TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded`: every norm-bounded sequence in a real
  Hilbert space admits a weakly convergent subsequence whose limit satisfies the same norm bound.
* `TauCeti.isClosed_setOf_ae_norm_le_Lp`, `TauCeti.convex_setOf_ae_norm_le_Lp`, and
  `TauCeti.ae_norm_le_of_tendsto_toWeakSpace_Lp`: norm closure, convexity, and weak sequential
  closure of uniform a.e.-norm balls in `Lp E 2 μ`.
* `TauCeti.tendsto_integral_inner_of_ae_norm_le_of_tendsto_toWeakSpace_Lp`: on a finite-measure
  space, weak `L²` convergence combined with a uniform a.e.-norm bound implies weak-$^*$
  convergence against every Bochner-integrable test function.
* `TauCeti.exists_subseq_weakStar_of_ae_norm_le` and
  `TauCeti.exists_subseq_intervalIntegral_weakStar_of_ae_norm_le`: sequential Banach–Alaoglu
  extraction for uniformly a.e.-bounded measurable sequences on finite-measure spaces and on
  intervals `[a, b]`.
* `TauCeti.exists_active_weakStar_non_norm_convergent_Ioc`,
  `TauCeti.exists_L2_bounded_not_weakStar_convergent_Ioc`, and
  `TauCeti.exists_ae_bounded_not_memLp_and_no_weak_L2_subseq_real`: non-vacuity and sharpness
  witnesses on `Ioc (0 : ℝ) 1` and `(ℝ, volume)`.

## References

* Daniel Wachsmuth, *A topological derivative-based algorithm to solve optimal control problems
  with $L^0(\Omega)$ control cost*, arXiv:2211.12246 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Interval

namespace TauCeti

/-! ### Hilbert weak sequential compactness -/

/-- Every norm-bounded sequence `u : ℕ → H` in a real Hilbert space (`∀ n, ‖u n‖ ≤ C`) admits a
limit `u₀ : H` with `‖u₀‖ ≤ C` and a strictly increasing subsequence converging weakly to `u₀`. -/
theorem exists_subseq_tendsto_toWeakSpace_of_bounded {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℕ → H} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ u₀ : H, ‖u₀‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H u₀)) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    surjective_inclusionInDoubleDual_of_innerProductSpace
  have hseq : IsSeqCompact (toWeakSpace ℝ H '' closedBall (0 : H) C) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 C)
  obtain ⟨-, ⟨u₀, hu₀_mem, rfl⟩, φ, hφ, hlim⟩ :=
    hseq (fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hu n)))
  exact ⟨u₀, mem_closedBall_zero_iff.mp hu₀_mem, φ, hφ, hlim⟩

/-! ### Closed convex `L^∞` balls inside `Lp E 2 μ` -/

section LpAeBall

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- For every `C : ℝ`, the set `{f : Lp E 2 μ | ∀ᵐ x ∂μ, ‖f x‖ ≤ C}` is norm-closed in
`Lp E 2 μ`. -/
theorem isClosed_setOf_ae_norm_le_Lp (C : ℝ) :
    IsClosed {f : Lp E 2 μ | ∀ᵐ x ∂μ, ‖f x‖ ≤ C} := by
  refine isSeqClosed_iff_isClosed.mp fun u f hu h_tendsto ↦ ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun n ↦ hu (φ n), hφ] with x hx hφx
  exact le_of_tendsto hφx.norm (Eventually.of_forall hx)

variable [NormedSpace ℝ E]

/-- For every `C : ℝ`, the set `{f : Lp E 2 μ | ∀ᵐ x ∂μ, ‖f x‖ ≤ C}` is `ℝ`-convex in
`Lp E 2 μ`. -/
theorem convex_setOf_ae_norm_le_Lp (C : ℝ) :
    Convex ℝ {f : Lp E 2 μ | ∀ᵐ x ∂μ, ‖f x‖ ≤ C} := by
  intro f hf g hg a b ha hb hab
  change ∀ᵐ x ∂μ, ‖(a • f + b • g) x‖ ≤ C
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g,
    hf, hg] with x hxadd hxa hxb hfx hgx
  calc ‖(a • f + b • g) x‖
      = ‖a • f x + b • g x‖ := by simp only [hxadd, hxa, hxb, Pi.add_apply, Pi.smul_apply]
    _ ≤ ‖a • f x‖ + ‖b • g x‖ := norm_add_le _ _
    _ = a * ‖f x‖ + b * ‖g x‖ := by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
    _ ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left hfx ha)
        (mul_le_mul_of_nonneg_left hgx hb)
    _ = C := by linear_combination C * hab

/-- Weak `Lp E 2 μ` limits preserve uniform almost-everywhere norm bounds: if
`∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C` and `u n ⇀ u₀` in `Lp E 2 μ`, then `∀ᵐ x ∂μ, ‖u₀ x‖ ≤ C`. -/
theorem ae_norm_le_of_tendsto_toWeakSpace_Lp {u : ℕ → Lp E 2 μ} {u₀ : Lp E 2 μ} {C : ℝ}
    (hu : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) u₀))) :
    ∀ᵐ x ∂μ, ‖u₀ x‖ ≤ C := by
  have hweak : IsClosed (toWeakSpace ℝ (Lp E 2 μ) '' {f : Lp E 2 μ | ∀ᵐ x ∂μ, ‖f x‖ ≤ C}) :=
    (convex_setOf_ae_norm_le_Lp C).isClosed_toWeakSpace_image ℝ (isClosed_setOf_ae_norm_le_Lp C)
  exact (isSeqClosed_toWeakSpace_image_iff.mp hweak.isSeqClosed) hu hlim

end LpAeBall

/-! ### Weak-$^*$ convergence from weak `L^2` convergence and uniform a.e. bounds -/

section WeakStarFromL2

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [IsFiniteMeasure μ] in
private lemma integrable_inner_of_ae_norm_le {v : Lp E 2 μ} {C : ℝ}
    (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ C) {ψ : α → E} (hψ : Integrable ψ μ) :
    Integrable (fun x ↦ ⟪v x, ψ x⟫_ℝ) μ := by
  refine (hψ.norm.const_mul (max C 0)).mono'
    ((Lp.aestronglyMeasurable v).inner hψ.aestronglyMeasurable) ?_
  filter_upwards [hv] with x hvx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (v x) (ψ x)).trans
    (mul_le_mul_of_nonneg_right (hvx.trans (le_max_left C 0)) (norm_nonneg _))

/-- On a finite-measure space, if `u : ℕ → Lp E 2 μ` satisfies a uniform a.e. norm bound
`∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C` and converges weakly in `Lp E 2 μ` to `u₀`, then for every
Bochner-integrable test function `ψ : α → E`,
`∫ x, ⟪u n x, ψ x⟫_ℝ ∂μ → ∫ x, ⟪u₀ x, ψ x⟫_ℝ ∂μ`. -/
theorem tendsto_integral_inner_of_ae_norm_le_of_tendsto_toWeakSpace_Lp
    {u : ℕ → Lp E 2 μ} {u₀ : Lp E 2 μ} {C : ℝ}
    (hu_bound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C)
    (hu_lim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) u₀)))
    {ψ : α → E} (hψ : Integrable ψ μ) :
    Tendsto (fun n ↦ ∫ x, ⟪u n x, ψ x⟫_ℝ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, ψ x⟫_ℝ ∂μ)) := by
  have hu₀_bound : ∀ᵐ x ∂μ, ‖u₀ x‖ ≤ C :=
    ae_norm_le_of_tendsto_toWeakSpace_Lp hu_bound hu_lim
  let ψk : ℕ → α → E := fun k ↦ {x : α | ‖ψ x‖ ≤ (k : ℝ)}.indicator ψ
  have hψk_meas (k : ℕ) : AEStronglyMeasurable (ψk k) μ :=
    hψ.aestronglyMeasurable.indicator₀
      (hψ.aestronglyMeasurable.norm.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic)
  have hψk_mem (k : ℕ) : MemLp (ψk k) 2 μ := by
    refine MemLp.of_bound (hψk_meas k) (k : ℝ) (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : ‖ψ x‖ ≤ (k : ℝ)
    · simp [ψk, hx]
    · simp [ψk, hx]
  have hψk_int (k : ℕ) : Integrable (ψk k) μ := (hψk_mem k).integrable one_le_two
  have hψk_lim (k : ℕ) :
      Tendsto (fun n ↦ ∫ x, ⟪u n x, ψk k x⟫_ℝ ∂μ) atTop (𝓝 (∫ x, ⟪u₀ x, ψk k x⟫_ℝ ∂μ)) := by
    have hdual : Tendsto (fun n ↦ innerSLFlip ℝ ((hψk_mem k).toLp (ψk k)) (u n)) atTop
        (𝓝 (innerSLFlip ℝ ((hψk_mem k).toLp (ψk k)) u₀)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_lim _
    refine (hdual.congr' (Eventually.of_forall fun n ↦ ?_)).trans_eq
      (congrArg 𝓝 ?_)
    · simp only [innerSLFlip_apply_apply]
      exact L2.inner_toLp (𝕜 := ℝ) (u n) (hψk_mem k)
    · simp only [innerSLFlip_apply_apply]
      exact L2.inner_toLp (𝕜 := ℝ) u₀ (hψk_mem k)
  have herr_tendsto : Tendsto (fun k ↦ ∫ x, ‖ψ x - ψk k x‖ ∂μ) atTop (𝓝 0) := by
    have hlim_zero : ∫ x, (0 : ℝ) ∂μ = 0 := integral_zero α ℝ
    rw [← hlim_zero]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x‖)
      (fun k ↦ (hψ.aestronglyMeasurable.sub (hψk_meas k)).norm) hψ.norm
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hx : ‖ψ x‖ ≤ (k : ℝ)
      · simp [ψk, hx]
      · simp [ψk, hx]
    · obtain ⟨K, hK⟩ := exists_nat_ge ‖ψ x‖
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      have hx : ‖ψ x‖ ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
      simp [ψk, hx]
  have herr_bound (v : Lp E 2 μ) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ C) (k : ℕ) :
      |∫ x, ⟪v x, ψ x⟫_ℝ ∂μ - ∫ x, ⟪v x, ψk k x⟫_ℝ ∂μ| ≤
        max C 0 * ∫ x, ‖ψ x - ψk k x‖ ∂μ := by
    have h1 := integrable_inner_of_ae_norm_le hv hψ
    have h2 := integrable_inner_of_ae_norm_le hv (hψk_int k)
    have h12 : Integrable (fun x ↦ ⟪v x, ψ x - ψk k x⟫_ℝ) μ :=
      (h1.sub h2).congr (Eventually.of_forall fun x ↦ (inner_sub_right _ _ _).symm)
    rw [← integral_sub h1 h2]
    have hsub_eq : (fun x ↦ ⟪v x, ψ x⟫_ℝ - ⟪v x, ψk k x⟫_ℝ) =
        fun x ↦ ⟪v x, ψ x - ψk k x⟫_ℝ := by
      ext x; rw [inner_sub_right]
    rw [hsub_eq, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae h12.abs
      ((hψ.sub (hψk_int k)).norm.const_mul (max C 0)) ?_)
    filter_upwards [hv] with x hvx
    simpa only [Real.norm_eq_abs] using (abs_real_inner_le_norm (v x) (ψ x - ψk k x)).trans
      (mul_le_mul_of_nonneg_right (hvx.trans (le_max_left C 0)) (norm_nonneg _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  have hδ : 0 < ε / (3 * M) := by positivity
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp herr_tendsto) (ε / (3 * M)) hδ
  have herr_k : ∫ x, ‖ψ x - ψk k x‖ ∂μ < ε / (3 * M) := by
    have hnonneg : 0 ≤ ∫ x, ‖ψ x - ψk k x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hk k le_rfl
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hψk_lim k)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmid : |∫ x, ⟪u n x, ψk k x⟫_ℝ ∂μ - ∫ x, ⟪u₀ x, ψk k x⟫_ℝ ∂μ| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn
  have he1 : |∫ x, ⟪u n x, ψ x⟫_ℝ ∂μ - ∫ x, ⟪u n x, ψk k x⟫_ℝ ∂μ| ≤ ε / 3 := by
    refine (herr_bound (u n) (hu_bound n) k).trans ?_
    calc max C 0 * ∫ x, ‖ψ x - ψk k x‖ ∂μ
        ≤ M * (ε / (3 * M)) := mul_le_mul (by linarith) herr_k.le
          (integral_nonneg fun _ ↦ norm_nonneg _) hM_pos.le
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have he2 : |∫ x, ⟪u₀ x, ψ x⟫_ℝ ∂μ - ∫ x, ⟪u₀ x, ψk k x⟫_ℝ ∂μ| ≤ ε / 3 := by
    refine (herr_bound u₀ hu₀_bound k).trans ?_
    calc max C 0 * ∫ x, ‖ψ x - ψk k x‖ ∂μ
        ≤ M * (ε / (3 * M)) := mul_le_mul (by linarith) herr_k.le
          (integral_nonneg fun _ ↦ norm_nonneg _) hM_pos.le
      _ = ε / 3 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ x, ⟪u n x, ψ x⟫_ℝ ∂μ) (∫ x, ⟪u n x, ψk k x⟫_ℝ ∂μ)
    (∫ x, ⟪u₀ x, ψ x⟫_ℝ ∂μ),
    abs_sub_le (∫ x, ⟪u n x, ψk k x⟫_ℝ ∂μ) (∫ x, ⟪u₀ x, ψk k x⟫_ℝ ∂μ)
    (∫ x, ⟪u₀ x, ψ x⟫_ℝ ∂μ),
    abs_sub_comm (∫ x, ⟪u₀ x, ψ x⟫_ℝ ∂μ) (∫ x, ⟪u₀ x, ψk k x⟫_ℝ ∂μ)]

end WeakStarFromL2

/-! ### Sequential Banach–Alaoglu for $L^\infty(\mu; E)$ on finite-measure spaces -/

section BanachAlaoglu

/-- **Sequential Banach–Alaoglu for `L^∞(μ; E)` on a finite-measure space.** Given a sequence
`v : ℕ → α → E` of `AEStronglyMeasurable` functions with uniform a.e. bound
`∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ C`, there exist `v₀ : α → E` (`AEStronglyMeasurable v₀ μ` and
`∀ᵐ x ∂μ, ‖v₀ x‖ ≤ C`) and a strictly increasing subsequence `φ : ℕ → ℕ` such that `v ∘ φ`
converges weakly to `v₀` in `Lp E 2 μ` and weak-$^*$ (`σ(L^∞, L¹)`) against every
Bochner-integrable test function `ψ : α → E`. -/
theorem exists_subseq_weakStar_of_ae_norm_le {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {v : ℕ → α → E} {C : ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) μ)
    (hv_bound : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ C) :
    ∃ v₀ : α → E, AEStronglyMeasurable v₀ μ ∧ (∀ᵐ x ∂μ, ‖v₀ x‖ ≤ C) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∃ (hv : ∀ n, MemLp (v n) 2 μ) (hv₀ : MemLp v₀ 2 μ),
          Tendsto (fun k ↦ toWeakSpace ℝ (Lp E 2 μ) ((hv (φ k)).toLp (v (φ k)))) atTop
            (𝓝 (toWeakSpace ℝ (Lp E 2 μ) (hv₀.toLp v₀)))) ∧
        ∀ ψ : α → E, Integrable ψ μ →
          Tendsto (fun k ↦ ∫ x, ⟪v (φ k) x, ψ x⟫_ℝ ∂μ) atTop (𝓝 (∫ x, ⟪v₀ x, ψ x⟫_ℝ ∂μ)) := by
  have hv_mem (n : ℕ) : MemLp (v n) 2 μ := MemLp.of_bound (hv_meas n) C (hv_bound n)
  let u : ℕ → Lp E 2 μ := fun n ↦ (hv_mem n).toLp (v n)
  let B : ℝ := (μ univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal C).toReal
  have hu_bdd : ∀ n, ‖u n‖ ≤ B := fun n ↦ by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono ?_ ?_
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
        ENNReal.ofReal_ne_top
    · have hle := eLpNorm_le_of_ae_bound (p := 2) (hv_meas n) (hv_bound n)
      have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
      rwa [htwo] at hle
  obtain ⟨u₀, -, φ, hφ, hweak⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded hu_bdd
  have hu_bound (k : ℕ) : ∀ᵐ x ∂μ, ‖u (φ k) x‖ ≤ C := by
    filter_upwards [(hv_mem (φ k)).coeFn_toLp, hv_bound (φ k)] with x hx hbx
    simpa only [u, hx] using hbx
  have hu₀_bound : ∀ᵐ x ∂μ, ‖u₀ x‖ ≤ C := ae_norm_le_of_tendsto_toWeakSpace_Lp hu_bound hweak
  have hu₀_mem : MemLp (u₀ : α → E) 2 μ := Lp.memLp u₀
  have htoLp_u₀ : hu₀_mem.toLp (u₀ : α → E) = u₀ := Lp.toLp_coeFn u₀ (Lp.memLp u₀)
  refine ⟨u₀, Lp.aestronglyMeasurable u₀, hu₀_bound, φ, hφ, ⟨hv_mem, hu₀_mem, ?_⟩, fun ψ hψ ↦ ?_⟩
  · simpa only [htoLp_u₀] using hweak
  · have hlim := tendsto_integral_inner_of_ae_norm_le_of_tendsto_toWeakSpace_Lp hu_bound hweak hψ
    refine hlim.congr fun k ↦ integral_congr_ae ?_
    filter_upwards [(hv_mem (φ k)).coeFn_toLp] with x hx
    simp only [u, hx]

/-- Interval-integral specialization of sequential Banach–Alaoglu on `[a, b]` (`a ≤ b`): every
uniformly a.e.-bounded measurable sequence `v : ℕ → ℝ → E` on `Ioc a b` admits an a.e.-bounded
measurable limit `v₀ : ℝ → E` and a strictly increasing subsequence `φ : ℕ → ℕ` converging both
weakly in `Lp E 2 (volume.restrict (Ioc a b))` and weak-$^*$ against every `IntervalIntegrable`
test function `ψ : ℝ → E` on `[a, b]`. -/
theorem exists_subseq_intervalIntegral_weakStar_of_ae_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {v : ℕ → ℝ → E} {C : ℝ}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Ioc a b)))
    (hv_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc a b), ‖v n t‖ ≤ C) :
    ∃ v₀ : ℝ → E, AEStronglyMeasurable v₀ (volume.restrict (Ioc a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioc a b), ‖v₀ t‖ ≤ C) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∃ (hv : ∀ n, MemLp (v n) 2 (volume.restrict (Ioc a b)))
           (hv₀ : MemLp v₀ 2 (volume.restrict (Ioc a b))),
          Tendsto
            (fun k ↦ toWeakSpace ℝ (Lp E 2 (volume.restrict (Ioc a b)))
              ((hv (φ k)).toLp (v (φ k))))
            atTop
            (𝓝 (toWeakSpace ℝ (Lp E 2 (volume.restrict (Ioc a b))) (hv₀.toLp v₀)))) ∧
        ∀ ψ : ℝ → E, IntervalIntegrable ψ volume a b →
          Tendsto (fun k ↦ ∫ t in a..b, ⟪v (φ k) t, ψ t⟫_ℝ) atTop
            (𝓝 (∫ t in a..b, ⟪v₀ t, ψ t⟫_ℝ)) := by
  obtain ⟨v₀, hv₀_meas, hv₀_bound, φ, hφ, hweak, hweakStar⟩ :=
    exists_subseq_weakStar_of_ae_norm_le hv_meas hv_bound
  refine ⟨v₀, hv₀_meas, hv₀_bound, φ, hφ, hweak, fun ψ hψ ↦ ?_⟩
  simp_rw [intervalIntegral.integral_of_le hab]
  exact hweakStar ψ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hψ)

end BanachAlaoglu

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Active non-vacuity witness on `Ioc (0 : ℝ) 1`.** The oscillatory sequence
`v n t = Real.sin (2 * π * (n + 1) * t)` is bounded by `1` on `Ioc 0 1` and admits a weak-$^*$
and `L²`-weakly convergent subsequence, yet satisfies `∫ t in 0..1, (v n t - v m t) ^ 2 = 1` for
all `n ≠ m` (so it has no `L²`-norm convergent subsequence). -/
theorem exists_active_weakStar_non_norm_convergent_Ioc :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ n, AEStronglyMeasurable (v n) (volume.restrict (Ioc (0 : ℝ) 1))) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖v n t‖ ≤ 1) ∧
      (∀ n m, n ≠ m → ∫ t in (0 : ℝ)..1, (v n t - v m t) ^ 2 = 1) ∧
      ∃ v₀ : ℝ → ℝ, AEStronglyMeasurable v₀ (volume.restrict (Ioc (0 : ℝ) 1)) ∧
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖v₀ t‖ ≤ 1) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ ψ : ℝ → ℝ, IntervalIntegrable ψ volume 0 1 →
            Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, ⟪v (φ k) t, ψ t⟫_ℝ) atTop
              (𝓝 (∫ t in (0 : ℝ)..1, ⟪v₀ t, ψ t⟫_ℝ)) := by
  let v : ℕ → ℝ → ℝ := fun n t ↦ Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)
  have hv_meas (n : ℕ) : AEStronglyMeasurable (v n) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hv_bound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖v n t‖ ≤ 1 :=
    Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
  have hint_cos_k (k : ℤ) (hk : k ≠ 0) :
      ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * t) = 0 := by
    have hderiv (t : ℝ) : HasDerivAt
        (fun s ↦ Real.sin (2 * Real.pi * (k : ℝ) * s) / (2 * Real.pi * (k : ℝ)))
        (Real.cos (2 * Real.pi * (k : ℝ) * t)) t := by
      have hc : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (k : ℝ) * s) (2 * Real.pi * (k : ℝ)) t := by
        simpa using HasDerivAt.const_mul (2 * Real.pi * (k : ℝ)) (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * s))
          (Real.cos (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ))) t :=
        (Real.hasDerivAt_sin _).comp t h1
      convert h2.div_const (2 * Real.pi * (k : ℝ)) using 1
      field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((by fun_prop : Continuous fun t ↦ Real.cos (2 * Real.pi * (k : ℝ) * t)).intervalIntegrable
        0 1)]
    have hsin1 : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    simp [hsin1]
  have hint_sq (n : ℕ) : ∫ t in (0 : ℝ)..1, (v n t) ^ 2 = 1 / 2 := by
    have htrig (t : ℝ) : (v n t) ^ 2 =
        1 / 2 - (1 / 2) * Real.cos (2 * Real.pi * ((2 * (n : ℤ) + 2 : ℤ) : ℝ) * t) := by
      have hcos := Real.cos_two_mul (2 * Real.pi * ((n : ℝ) + 1) * t)
      have hsq : Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) ^ 2 =
          1 - Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) ^ 2 := Real.cos_sq' _
      have hang : 2 * (2 * Real.pi * ((n : ℝ) + 1) * t) =
          2 * Real.pi * ((2 * (n : ℤ) + 2 : ℤ) : ℝ) * t := by push_cast; ring
      rw [hang] at hcos
      dsimp [v]; linarith
    simp_rw [htrig]
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hc2 : IntervalIntegrable
        (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((2 * (n : ℤ) + 2 : ℤ) : ℝ) * t))
        volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((2 * (n : ℤ) + 2 : ℤ) : ℝ) * t)).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hint_cos_k (2 * (n : ℤ) + 2) (by omega)]
    norm_num
  have hint_mul (n m : ℕ) (hnm : n ≠ m) : ∫ t in (0 : ℝ)..1, v n t * v m t = 0 := by
    have htrig (t : ℝ) : v n t * v m t =
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((n : ℤ) - m : ℤ) : ℝ) * t) -
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((n : ℤ) + m + 2 : ℤ) : ℝ) * t) := by
      have hprod := Real.two_mul_sin_mul_sin (2 * Real.pi * ((n : ℝ) + 1) * t)
        (2 * Real.pi * ((m : ℝ) + 1) * t)
      have hsub : 2 * Real.pi * ((n : ℝ) + 1) * t - 2 * Real.pi * ((m : ℝ) + 1) * t =
          2 * Real.pi * (((n : ℤ) - m : ℤ) : ℝ) * t := by push_cast; ring
      have hadd : 2 * Real.pi * ((n : ℝ) + 1) * t + 2 * Real.pi * ((m : ℝ) + 1) * t =
          2 * Real.pi * (((n : ℤ) + m + 2 : ℤ) : ℝ) * t := by push_cast; ring
      rw [hsub, hadd] at hprod
      dsimp [v]; linarith
    simp_rw [htrig]
    have hc1 : IntervalIntegrable
        (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((n : ℤ) - m : ℤ) : ℝ) * t))
        volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((n : ℤ) - m : ℤ) : ℝ) * t)).intervalIntegrable
        0 1
    have hc2 : IntervalIntegrable
        (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((n : ℤ) + m + 2 : ℤ) : ℝ) * t))
        volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((n : ℤ) + m + 2 : ℤ) : ℝ) * t)).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_cos_k ((n : ℤ) - m) (by omega),
      hint_cos_k ((n : ℤ) + m + 2) (by omega)]
    norm_num
  have hdist (n m : ℕ) (hnm : n ≠ m) : ∫ t in (0 : ℝ)..1, (v n t - v m t) ^ 2 = 1 := by
    have hexp (t : ℝ) : (v n t - v m t) ^ 2 = (v n t) ^ 2 - 2 * (v n t * v m t) + (v m t) ^ 2 := by
      ring
    simp_rw [hexp]
    have hi1 : IntervalIntegrable (fun t ↦ (v n t) ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun t ↦ (v n t) ^ 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t ↦ 2 * (v n t * v m t)) volume 0 1 :=
      (by fun_prop : Continuous fun t ↦ 2 * (v n t * v m t)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun t ↦ (v m t) ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun t ↦ (v m t) ^ 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, hint_sq n, hint_sq m, hint_mul n m hnm]
    norm_num
  obtain ⟨v₀, hv₀_meas, hv₀_bound, φ, hφ, -, hweakStar⟩ :=
    exists_subseq_intervalIntegral_weakStar_of_ae_norm_le (zero_le_one : (0 : ℝ) ≤ 1)
      hv_meas hv_bound
  exact ⟨v, hv_meas, hv_bound, hdist, v₀, hv₀_meas, hv₀_bound, φ, hφ, hweakStar⟩

/-- **Sharpness of uniform `L^∞` boundedness on `Ioc (0 : ℝ) 1`.** The sequence
`v n t = ((n + 1) : ℝ) ^ (1 / 2)` on `Ioc 0 (1 / (n + 1))` (and `0` elsewhere) satisfies
`‖v n‖_{L²} = 1` for every `n`, yet is not uniformly `L^∞`-bounded and admits an
`IntervalIntegrable` test function `ψ t = t ^ (-3 / 4)` for which no subsequence `(v (φ k))` has
convergent pairings `∫ t in 0..1, ⟪v (φ k) t, ψ t⟫_ℝ`. -/
theorem exists_L2_bounded_not_weakStar_convergent_Ioc :
    ∃ (v : ℕ → ℝ → ℝ) (ψ : ℝ → ℝ),
      (∀ n, MemLp (v n) 2 (volume.restrict (Ioc (0 : ℝ) 1))) ∧
      (∀ n, ∫ t in (0 : ℝ)..1, (v n t) ^ 2 = 1) ∧
      IntervalIntegrable ψ volume 0 1 ∧
      (¬ ∃ C : ℝ, ∀ n, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖v n t‖ ≤ C) ∧
      ∀ (v₀ : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ →
        ¬ Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, ⟪v (φ k) t, ψ t⟫_ℝ) atTop
          (𝓝 (∫ t in (0 : ℝ)..1, ⟪v₀ t, ψ t⟫_ℝ)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let v : ℕ → ℝ → ℝ := fun n ↦ (Ioc (0 : ℝ) (δ n)).indicator (fun _ ↦ √((n : ℝ) + 1))
  let ψ : ℝ → ℝ := fun t ↦ t ^ (-(3 / 4 : ℝ))
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ_le (n : ℕ) : δ n ≤ 1 := by
    dsimp [δ]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hv_mem (n : ℕ) : MemLp (v n) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound ?_ (√((n : ℝ) + 1)) (Eventually.of_forall fun t ↦ ?_)
    · exact aestronglyMeasurable_const.indicator measurableSet_Ioc
    · by_cases ht : t ∈ Ioc (0 : ℝ) (δ n)
      · simp [v, ht, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      · simp [v, ht, Real.sqrt_nonneg]
  have hv_sq (n : ℕ) : ∫ t in (0 : ℝ)..1, (v n t) ^ 2 = 1 := by
    have hsq_eq (t : ℝ) : (v n t) ^ 2 = (Ioc (0 : ℝ) (δ n)).indicator (fun _ ↦ (n : ℝ) + 1) t := by
      by_cases ht : t ∈ Ioc (0 : ℝ) (δ n)
      · simp [v, ht, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      · simp [v, ht]
    simp_rw [hsq_eq, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right (hδ_le n)), setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (hδ_pos n).le, sub_zero]
    dsimp [δ]; field_simp
  have hψ_int : IntervalIntegrable ψ volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_rpow'
    norm_num
  have hnot_Linf : ¬ ∃ C : ℝ, ∀ n, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖v n t‖ ≤ C := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 ^ 2)
    have hpos : 0 < volume.restrict (Ioc (0 : ℝ) 1) (Ioc (0 : ℝ) (δ n)) := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right (hδ_le n)),
        Real.volume_Ioc, sub_zero, ENNReal.ofReal_pos]
      exact hδ_pos n
    have hmem_ex : ∃ t ∈ Ioc (0 : ℝ) (δ n), ‖v n t‖ ≤ C := by
      by_contra! hbad
      have hsub : Ioc (0 : ℝ) (δ n) ⊆ {t | ¬ ‖v n t‖ ≤ C} := fun t ht ↦ not_le.mpr (hbad t ht)
      have hzero : volume.restrict (Ioc (0 : ℝ) 1) (Ioc (0 : ℝ) (δ n)) = 0 :=
        measure_mono_null hsub (ae_iff.mp (hC n))
      exact hpos.ne' hzero
    obtain ⟨t, ht, hle⟩ := hmem_ex
    have hsqrt_le : √((n : ℝ) + 1) ≤ max C 0 := by
      simpa [v, ht, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hle.trans (le_max_left C 0)
    have hsq_le : (n : ℝ) + 1 ≤ max C 0 ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith
  refine ⟨v, ψ, hv_mem, hv_sq, hψ_int, hnot_Linf, fun v₀ φ hφ hlim ↦ ?_⟩
  have hpair (n : ℕ) :
      ∫ t in (0 : ℝ)..1, ⟪v n t, ψ t⟫_ℝ = 4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    have hsplit : (fun t : ℝ ↦ ⟪v n t, ψ t⟫_ℝ) =
        (Ioc (0 : ℝ) (δ n)).indicator (fun t ↦ √((n : ℝ) + 1) * t ^ (-(3 / 4 : ℝ))) := by
      ext t
      by_cases ht : t ∈ Ioc (0 : ℝ) (δ n)
      · simp [v, ψ, ht, mul_comm]
      · simp [v, ht]
    rw [hsplit, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right (hδ_le n)),
      ← intervalIntegral.integral_of_le (hδ_pos n).le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ)))]
    have hrpow : (δ n) ^ (-(3 / 4 : ℝ) + 1) = ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
      rw [show (-(3 / 4 : ℝ) + 1) = 1 / 4 by norm_num, show δ n = ((n : ℝ) + 1)⁻¹ by
        dsimp [δ]; rw [one_div], Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have hzero : (0 : ℝ) ^ (-(3 / 4 : ℝ) + 1) = 0 := by norm_num
    rw [hzero, sub_zero, hrpow, Real.sqrt_eq_rpow]
    have hmul :
        ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) / (-(3 / 4 : ℝ) + 1)) =
        4 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) := by ring
    rw [hmul, ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    norm_num
  have hlim_sub : Tendsto (fun k ↦ 4 * ((φ k : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, ⟪v₀ t, ψ t⟫_ℝ)) := hlim.congr fun k ↦ hpair (φ k)
  have hdiv : Tendsto (fun k ↦ 4 * ((φ k : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
        tendsto_const_nhds)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  exact not_tendsto_nhds_of_tendsto_atTop hdiv _ hlim_sub

/-- **Sharpness of finite-measure hypothesis on `(ℝ, volume)`.**
1. The constant function `1` is uniformly bounded by `1` everywhere yet fails `MemLp _ 2 volume`.
2. The sequence `v n = (Ioc 0 (n : ℝ)).indicator 1` is uniformly bounded by `1` and belongs to
   `Lp ℝ 2 volume` for every `n`, yet `‖toLp (v n)‖_{L²} = √n → ∞` so no subsequence converges
   weakly in `Lp ℝ 2 volume`. -/
theorem exists_ae_bounded_not_memLp_and_no_weak_L2_subseq_real :
    (¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 volume) ∧
      ∃ v : ℕ → ℝ → ℝ,
        (∀ n, AEStronglyMeasurable (v n) volume) ∧
        (∀ n, ∀ᵐ t ∂volume, ‖v n t‖ ≤ 1) ∧
        (∀ n, MemLp (v n) 2 volume) ∧
        ∀ (hv : ∀ n, MemLp (v n) 2 volume) (u₀ : Lp ℝ 2 volume) (φ : ℕ → ℕ),
          StrictMono φ →
          ¬ Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 volume) ((hv (φ k)).toLp (v (φ k))))
            atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 volume) u₀)) := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · have hne : (volume : Measure ℝ) ≠ 0 := by
      intro h
      have h0 : (volume : Measure ℝ) (Ioc 0 1) = 0 := by rw [h]; simp
      simp at h0
    have htop : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 2 volume = ⊤ := by
      rw [eLpNorm_const (1 : ℝ) two_ne_zero hne, Real.volume_univ, ENNReal.top_rpow_of_pos
        (by norm_num), eNorm_one, one_mul]
    exact h1.eLpNorm_lt_top.ne htop
  let v : ℕ → ℝ → ℝ := fun n ↦ (Ioc (0 : ℝ) (n : ℝ)).indicator (fun _ ↦ 1)
  have hv_meas (n : ℕ) : AEStronglyMeasurable (v n) volume :=
    aestronglyMeasurable_const.indicator measurableSet_Ioc
  have hv_bound (n : ℕ) : ∀ᵐ t ∂volume, ‖v n t‖ ≤ 1 :=
    Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Ioc (0 : ℝ) (n : ℝ) <;> simp [v, ht]
  have hv_mem (n : ℕ) : MemLp (v n) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ)
      (Or.inr (by simp [Real.volume_Ioc]))
  refine ⟨v, hv_meas, hv_bound, hv_mem, fun hv u₀ φ hφ hlim ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  obtain ⟨k, hk⟩ := exists_nat_gt (max R 0 ^ 2)
  have hnorm_k : ‖(hv (φ k)).toLp (v (φ k))‖ = √(φ k : ℝ) := by
    rw [Lp.norm_toLp]
    have he : eLpNorm (v (φ k)) 2 volume = ENNReal.ofReal (√(φ k : ℝ)) := by
      rw [show v (φ k) = (Ioc (0 : ℝ) (φ k : ℝ)).indicator (fun _ ↦ (1 : ℝ)) from rfl,
        eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet
          two_ne_zero ENNReal.ofNat_ne_top]
      simp only [eNorm_one, one_mul, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofNat,
        Real.sqrt_eq_rpow]
      rw [ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity)]
    rw [he, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hle : √(φ k : ℝ) ≤ max R 0 := by
    rw [← hnorm_k]
    exact (hR _ (mem_range_self k)).trans (le_max_left R 0)
  have hsq : (φ k : ℝ) ≤ max R 0 ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  have hle_k : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
  linarith

end Witnesses

end TauCeti
