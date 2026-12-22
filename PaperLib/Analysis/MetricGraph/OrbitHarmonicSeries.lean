module

public import PaperLib.Analysis.MetricGraph.OrbitTraceSummation
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Harmonic Orbit Series and Upper Half-Plane Regularization on Metric Graphs

This module establishes the harmonic-analytic convergence infrastructure for the grouped
periodic-orbit expansion on a connected compact rayless metric multigraph
`G : MetricGraph V BEdge Empty`, proved entirely under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

1. Rapid polynomial decay `MetricGraph.norm_integral_cos_mul_schwartz_le` of oscillatory cosine
   pairings `‖∫ k, Real.cos (k * L) * ψ k‖` for any Schwartz test function `ψ : 𝓢(ℝ, ℂ)`.
2. Absolute and unconditional summability of the grouped orbit harmonic series
   `MetricGraph.summable_norm_orbitMultWeight_mul_integral_cos` and
   `MetricGraph.summable_orbitMultWeight_mul_integral_cos`, combining the uniform discrete
   Fourier bound `|G.orbitMultWeight α| ≤ 2 * G.totalLen` with product-of-series summability.
3. Cutoff convergence `MetricGraph.tendsto_sum_orbitMultWeight_cutoff` showing that the
   length-cutoff periodic-orbit cosine sums converge as `R → +∞` to the grouped multiplicity
   series.
4. Upper half-plane exponential summability `MetricGraph.summable_norm_orbitMultWeight_mul_exp`
   and `MetricGraph.summable_orbitMultWeight_mul_exp` for `0 < z.im`, and the boundary limit
   `MetricGraph.tendsto_integral_real_orbitExpSeries` as `ε → 0⁺`.

## Main declarations

- `MetricGraph.norm_integral_cos_mul_schwartz_le`
- `MetricGraph.summable_norm_orbitMultWeight_mul_integral_cos`
- `MetricGraph.summable_orbitMultWeight_mul_integral_cos`
- `MetricGraph.tendsto_sum_orbitMultWeight_cutoff`
- `MetricGraph.summable_norm_orbitMultWeight_mul_exp`
- `MetricGraph.summable_orbitMultWeight_mul_exp`
- `MetricGraph.tendsto_integral_real_orbitExpSeries`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Complex Filter Finset MeasureTheory
open scoped BigOperators SchwartzMap Topology

section SchwartzCosineDecay

private lemma integral_exp_mul_schwartz (ψ : 𝓢(ℝ, ℂ)) (L : ℝ) :
    ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * ψ k =
      (SchwartzMap.fourierTransformCLM ℂ ψ) (-(L / (2 * Real.pi))) := by
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma integral_cos_mul_schwartz_eq (ψ : 𝓢(ℝ, ℂ)) (L : ℝ) :
    ∫ k : ℝ, (Real.cos (k * L) : ℂ) * ψ k =
      (1 / 2 : ℂ) *
        ((SchwartzMap.fourierTransformCLM ℂ ψ) (-(L / (2 * Real.pi))) +
          (SchwartzMap.fourierTransformCLM ℂ ψ) (L / (2 * Real.pi))) := by
  have hint (a : ℝ) :
      Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) * ψ k) := by
    refine ψ.integrable.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun k ↦ ?_)
    change ‖Complex.exp (Complex.I * (k : ℂ) * (a : ℂ))‖ ≤ 1
    rw [show Complex.I * (k : ℂ) * (a : ℂ) = ((k * a : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hsplit : (fun k : ℝ ↦ (Real.cos (k * L) : ℂ) * ψ k) =
      fun k : ℝ ↦
        (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * ψ k +
            Complex.exp (Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ)) * ψ k) := by
    ext k
    have h2 := Complex.two_cos ((k : ℂ) * (L : ℂ))
    have hcos : (Real.cos (k * L) : ℂ) = Complex.cos ((k : ℂ) * (L : ℂ)) := by
      rw [Complex.ofReal_cos]
      push_cast
      rfl
    have hneg : Complex.exp (-((k : ℂ) * (L : ℂ)) * Complex.I) =
        Complex.exp (Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    have hpos : Complex.exp ((k : ℂ) * (L : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) := by
      congr 1; ring
    rw [hcos]
    calc Complex.cos ((k : ℂ) * (L : ℂ)) * ψ k
        = (1 / 2 : ℂ) * (2 * Complex.cos ((k : ℂ) * (L : ℂ))) * ψ k := by ring
      _ = (1 / 2 : ℂ) *
            (Complex.exp ((k : ℂ) * (L : ℂ) * Complex.I) +
              Complex.exp (-((k : ℂ) * (L : ℂ)) * Complex.I)) * ψ k := by rw [← h2]
      _ = (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * ψ k +
              Complex.exp (Complex.I * (k : ℂ) * ((-L : ℝ) : ℂ)) * ψ k) := by
          rw [hpos, hneg]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hsplit)), integral_const_mul,
    integral_add (hint L) (hint (-L)), integral_exp_mul_schwartz ψ L,
    integral_exp_mul_schwartz ψ (-L), neg_div, neg_neg]

private lemma one_add_pow_le_two_pow_mul (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
  by_cases h1 : r ≤ 1
  · have hle : (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have hnonneg : (0 : ℝ) ≤ r ^ N := pow_nonneg hr N
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) N]
  · have hr1 : 1 ≤ r := (not_le.mp h1).le
    have hle : (1 + r) ^ N ≤ (2 * r) ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith) N
    rw [mul_pow] at hle
    have hnonneg : (0 : ℝ) ≤ 2 ^ N := by positivity
    nlinarith

/-- Rapid polynomial decay of oscillatory cosine integrals against a Schwartz function: for
every `ψ : 𝓢(ℝ, ℂ)` and `N : ℕ`, there exists `C ≥ 0` such that
`‖∫ k, Real.cos (k * L) * ψ k‖ ≤ C / (1 + |L|) ^ N` for all `L : ℝ`. -/
theorem norm_integral_cos_mul_schwartz_le (ψ : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ,
      ‖∫ k : ℝ, (Real.cos (k * L) : ℂ) * ψ k‖ ≤ C / (1 + |L|) ^ N := by
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ ψ
  let s₀ : ℝ := SchwartzMap.seminorm ℂ 0 0 φ
  let sN : ℝ := SchwartzMap.seminorm ℂ N 0 φ
  let C : ℝ := 2 ^ N * (s₀ + (2 * Real.pi) ^ N * sN)
  have hs₀_nonneg : 0 ≤ s₀ := apply_nonneg _ _
  have hsN_nonneg : 0 ≤ sN := apply_nonneg _ _
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun L ↦ ?_⟩
  have hpt (y : ℝ) (hy : |y| = |L| / (2 * Real.pi)) :
      (1 + |L|) ^ N * ‖φ y‖ ≤ C := by
    have h0 : ‖φ y‖ ≤ s₀ := SchwartzMap.norm_le_seminorm ℂ φ y
    have hN0 : |y| ^ N * ‖φ y‖ ≤ sN := by
      simpa only [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℂ φ N y
    have hLN : |L| ^ N * ‖φ y‖ ≤ (2 * Real.pi) ^ N * sN := by
      have hL_eq : |L| = (2 * Real.pi) * |y| := by
        rw [hy]
        field_simp [Real.pi_ne_zero]
      rw [hL_eq, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hN0 (by positivity)
    have h1 : (1 + |L|) ^ N ≤ 2 ^ N * (1 + |L| ^ N) :=
      one_add_pow_le_two_pow_mul |L| (abs_nonneg L) N
    calc (1 + |L|) ^ N * ‖φ y‖
        ≤ 2 ^ N * (1 + |L| ^ N) * ‖φ y‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 2 ^ N * (‖φ y‖ + |L| ^ N * ‖φ y‖) := by ring
      _ ≤ 2 ^ N * (s₀ + (2 * Real.pi) ^ N * sN) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 hLN) (by positivity)
      _ = C := rfl
  have hneg_abs : |-(L / (2 * Real.pi))| = |L| / (2 * Real.pi) := by
    rw [abs_neg, abs_div, abs_of_pos Real.two_pi_pos]
  have hpos_abs : |L / (2 * Real.pi)| = |L| / (2 * Real.pi) := by
    rw [abs_div, abs_of_pos Real.two_pi_pos]
  have hbound1 := hpt (-(L / (2 * Real.pi))) hneg_abs
  have hbound2 := hpt (L / (2 * Real.pi)) hpos_abs
  have hden_pos : 0 < (1 + |L|) ^ N := pow_pos (by linarith [abs_nonneg L]) N
  rw [le_div_iff₀ hden_pos]
  rw [integral_cos_mul_schwartz_eq]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖(1 / 2 : ℂ) * (φ (-(L / (2 * Real.pi))) + φ (L / (2 * Real.pi)))‖ * (1 + |L|) ^ N
      = (1 / 2 : ℝ) * ‖φ (-(L / (2 * Real.pi))) + φ (L / (2 * Real.pi))‖ *
          (1 + |L|) ^ N := by rw [norm_mul, hhalf]
    _ ≤ (1 / 2 : ℝ) * (‖φ (-(L / (2 * Real.pi)))‖ + ‖φ (L / (2 * Real.pi))‖) *
          (1 + |L|) ^ N := by
        gcongr
        exact norm_add_le _ _
    _ = (1 / 2 : ℝ) *
          ((1 + |L|) ^ N * ‖φ (-(L / (2 * Real.pi)))‖ +
            (1 + |L|) ^ N * ‖φ (L / (2 * Real.pi))‖) := by ring
    _ ≤ (1 / 2 : ℝ) * (C + C) := by
        gcongr
    _ = C := by ring

end SchwartzCosineDecay

section HarmonicOrbitSeries

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

private lemma summable_inv_one_add_mul_sq {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) :
    Summable (fun n : ℕ ↦ ‖((1 + (n : ℝ) * ℓ₀) ^ 2)⁻¹‖) := by
  let c : ℝ := min 1 ℓ₀
  have hc_pos : 0 < c := lt_min zero_lt_one hℓ₀
  have hc_le1 : c ≤ 1 := min_le_left 1 ℓ₀
  have hc_leℓ : c ≤ ℓ₀ := min_le_right 1 ℓ₀
  have hp2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simp
  have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr hp2
  have hdom : Summable (fun n : ℕ ↦ c⁻¹ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    hshift.mul_left (c⁻¹ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have hbase_pos : 0 < 1 + (n : ℝ) * ℓ₀ := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hlin : c * ((n + 1 : ℕ) : ℝ) ≤ 1 + (n : ℝ) * ℓ₀ := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq : c ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + (n : ℝ) * ℓ₀) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hlin 2
    rwa [mul_pow] at hpow
  have hinv := inv_anti₀ (by positivity) hsq
  simpa [mul_inv, inv_pow, mul_comm] using hinv

/-- Absolute summability of the grouped periodic-orbit cosine series over multiplicity vectors
`α : BEdge → ℕ` for any connected compact rayless metric multigraph `G` and Schwartz function
`ψ : 𝓢(ℝ, ℂ)`. -/
theorem summable_norm_orbitMultWeight_mul_integral_cos [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun α : BEdge → ℕ ↦
      ‖(G.orbitMultWeight α : ℂ) *
        ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k‖) := by
  let N : ℕ := 2 * Fintype.card BEdge
  obtain ⟨C, hC_nonneg, hC⟩ := norm_integral_cos_mul_schwartz_le ψ N
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀_le⟩ := G.hasPosInfEdgeLen_of_finite
  let f : BEdge → ℕ → ℝ := fun _ n ↦ ((1 + (n : ℝ) * ℓ₀) ^ 2)⁻¹
  have hf_sum (e : BEdge) : Summable (fun n : ℕ ↦ ‖f e n‖) :=
    summable_inv_one_add_mul_sq hℓ₀_pos
  have hprod_sum : Summable (fun α : BEdge → ℕ ↦ ‖∏ e : BEdge, f e (α e)‖) :=
    TauCeti.summable_norm_prod_of_summable_norm hf_sum
  have hprod_eq : (fun α : BEdge → ℕ ↦ ‖∏ e : BEdge, f e (α e)‖) =
      fun α : BEdge → ℕ ↦ ∏ e : BEdge, ((1 + (α e : ℝ) * ℓ₀) ^ 2)⁻¹ := by
    ext α
    exact Real.norm_of_nonneg (Finset.prod_nonneg fun e _ ↦ by positivity)
  rw [hprod_eq] at hprod_sum
  have hdom : Summable (fun α : BEdge → ℕ ↦
      (2 * G.totalLen * C) * ∏ e : BEdge, ((1 + (α e : ℝ) * ℓ₀) ^ 2)⁻¹) :=
    hprod_sum.mul_left (2 * G.totalLen * C)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) hdom
  have htot : 0 ≤ G.totalLen := G.totalLen_nonneg
  have hlen_nonneg : 0 ≤ G.orbitMultLen α := G.orbitMultLen_nonneg α
  have hcos_le : ‖∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k‖ ≤
      C / (1 + G.orbitMultLen α) ^ N := by
    simpa [abs_of_nonneg hlen_nonneg] using hC (G.orbitMultLen α)
  have hw_le : ‖(G.orbitMultWeight α : ℂ)‖ ≤ 2 * G.totalLen := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using
      G.abs_orbitMultWeight_le_two_mul_totalLen hG α
  have hprod_le : ∏ e : BEdge, (1 + (α e : ℝ) * ℓ₀) ^ 2 ≤ (1 + G.orbitMultLen α) ^ N := by
    calc ∏ e : BEdge, (1 + (α e : ℝ) * ℓ₀) ^ 2
        ≤ ∏ _e : BEdge, (1 + G.orbitMultLen α) ^ 2 := by
          gcongr with e
          have h1 : (α e : ℝ) * ℓ₀ ≤ (α e : ℝ) * G.edgeLen e :=
            mul_le_mul_of_nonneg_left (hℓ₀_le e) (Nat.cast_nonneg _)
          have h2 : (α e : ℝ) * G.edgeLen e ≤ G.orbitMultLen α := by
            rw [G.orbitMultLen_def]
            exact Finset.single_le_sum (f := fun e' ↦ (α e' : ℝ) * G.edgeLen e')
              (fun e' _ ↦ mul_nonneg (Nat.cast_nonneg _) (G.edgeLen_pos e').le)
              (Finset.mem_univ e)
          exact h1.trans h2
      _ = ((1 + G.orbitMultLen α) ^ 2) ^ Fintype.card BEdge := by simp
      _ = (1 + G.orbitMultLen α) ^ N := by rw [← pow_mul]
  have hinv_le : ((1 + G.orbitMultLen α) ^ N)⁻¹ ≤
      ∏ e : BEdge, ((1 + (α e : ℝ) * ℓ₀) ^ 2)⁻¹ := by
    have hinv := inv_anti₀ (Finset.prod_pos fun e _ ↦ by positivity) hprod_le
    simpa only [Finset.prod_inv_distrib] using hinv
  calc ‖(G.orbitMultWeight α : ℂ) * ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k‖
      = ‖(G.orbitMultWeight α : ℂ)‖ *
          ‖∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k‖ := norm_mul _ _
    _ ≤ (2 * G.totalLen) * (C / (1 + G.orbitMultLen α) ^ N) :=
        mul_le_mul hw_le hcos_le (norm_nonneg _) (by linarith)
    _ = (2 * G.totalLen * C) * ((1 + G.orbitMultLen α) ^ N)⁻¹ := by ring
    _ ≤ (2 * G.totalLen * C) * ∏ e : BEdge, ((1 + (α e : ℝ) * ℓ₀) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)

/-- Unconditional summability of the grouped periodic-orbit cosine series over multiplicity
vectors `α : BEdge → ℕ`. -/
theorem summable_orbitMultWeight_mul_integral_cos [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun α : BEdge → ℕ ↦
      (G.orbitMultWeight α : ℂ) *
        ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k) :=
  (summable_norm_orbitMultWeight_mul_integral_cos hG ψ).of_norm

private noncomputable def cutoffMultFinset (G : MetricGraph V BEdge Empty) (R : ℝ) :
    Finset (BEdge → ℕ) :=
  (Fintype.piFinset fun e ↦ Finset.range (Nat.floor (max R 0 / G.edgeLen e) + 1)).filter
    fun α ↦ G.orbitMultLen α ≤ R

private lemma mem_cutoffMultFinset_iff {G : MetricGraph V BEdge Empty} {R : ℝ} {α : BEdge → ℕ} :
    α ∈ G.cutoffMultFinset R ↔ G.orbitMultLen α ≤ R := by
  simp only [cutoffMultFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hlen e
  refine Nat.le_floor ?_
  rw [le_div_iff₀ (G.edgeLen_pos e)]
  have h1 : (α e : ℝ) * G.edgeLen e ≤ G.orbitMultLen α := by
    rw [G.orbitMultLen_def]
    exact Finset.single_le_sum (f := fun e' ↦ (α e' : ℝ) * G.edgeLen e')
      (fun e' _ ↦ mul_nonneg (Nat.cast_nonneg _) (G.edgeLen_pos e').le) (Finset.mem_univ e)
  exact h1.trans (hlen.trans (le_max_left R 0))

private lemma tendsto_cutoffMultFinset (G : MetricGraph V BEdge Empty) :
    Tendsto G.cutoffMultFinset atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro t
  refine ⟨∑ α ∈ t, G.orbitMultLen α, fun R hR ↦ ?_⟩
  intro α hα
  rw [mem_cutoffMultFinset_iff]
  have hle : G.orbitMultLen α ≤ ∑ β ∈ t, G.orbitMultLen β :=
    Finset.single_le_sum (fun β _ ↦ G.orbitMultLen_nonneg β) hα
  exact hle.trans hR

private lemma cutoff_sum_eq_sum_cutoffMultFinset (G : MetricGraph V BEdge Empty) (R : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) :
    (∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
      ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
        ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k) =
      ∑ α ∈ G.cutoffMultFinset R,
        (G.orbitMultWeight α : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k := by
  let _ : Fintype { p : G.PeriodicOrbit // G.orbitLength p ≤ R } :=
    @Fintype.ofFinite _ (G.finite_periodicOrbit_length_le R)
  rw [tsum_fintype]
  have hmaps : ∀ p ∈ (Finset.univ : Finset { p : G.PeriodicOrbit // G.orbitLength p ≤ R }),
      p.val.edgeMult ∈ G.cutoffMultFinset R := fun p _ ↦ by
    rw [mem_cutoffMultFinset_iff, ← G.orbitLength_eq_orbitMultLen p.val]
    exact p.property
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_len : G.orbitMultLen α ≤ R := mem_cutoffMultFinset_iff.mp hα
  let _ : Fintype { p : G.PeriodicOrbit // p.edgeMult = α } :=
    @Fintype.ofFinite _ (G.finite_periodicOrbit_edgeMult_eq α)
  let eFib :
      { p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } //
        p ∈ Finset.univ.filter (fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦
          p.val.edgeMult = α) } ≃
        { p : G.PeriodicOrbit // p.edgeMult = α } :=
    { toFun := fun p ↦ ⟨p.val.val, (Finset.mem_filter.mp p.property).2⟩
      invFun := fun p ↦
        ⟨⟨p.val, by rw [G.orbitLength_eq_orbitMultLen p.val, p.property]; exact hα_len⟩, by
          simp [p.property]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort]
  have hcomp :
      (∑ p : { p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } //
          p ∈ Finset.univ.filter (fun p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦
            p.val.edgeMult = α) },
        ((G.primLength p.val.val * G.scatteringWeight p.val.val : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val.val) : ℂ) * ψ k) =
      ∑ p : { p : G.PeriodicOrbit // p.edgeMult = α },
        ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k := by
    refine (Equiv.sum_comp eFib (fun p : { p : G.PeriodicOrbit // p.edgeMult = α } ↦
      ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
        ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k)).trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [G.orbitLength_eq_orbitMultLen p.val, p.property]
  rw [hcomp, ← Finset.sum_mul, G.orbitMultWeight_def]
  push_cast
  convert rfl

/-- Convergence of the length-cutoff periodic-orbit cosine sums as `R → +∞` to the grouped
multiplicity series over `BEdge → ℕ`. -/
theorem tendsto_sum_orbitMultWeight_cutoff [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun R : ℝ ↦
        ∑' p : { p : G.PeriodicOrbit // G.orbitLength p ≤ R },
          ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
            ∫ k : ℝ, (Real.cos (k * G.orbitLength p.val) : ℂ) * ψ k)
      atTop
      (𝓝 (∑' α : BEdge → ℕ,
        (G.orbitMultWeight α : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k)) := by
  have hhas : HasSum
      (fun α : BEdge → ℕ ↦
        (G.orbitMultWeight α : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k)
      (∑' α : BEdge → ℕ,
        (G.orbitMultWeight α : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k) :=
    (summable_orbitMultWeight_mul_integral_cos hG ψ).hasSum
  have ht : Tendsto
      (fun R : ℝ ↦ ∑ α ∈ G.cutoffMultFinset R,
        (G.orbitMultWeight α : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k)
      atTop
      (𝓝 (∑' α : BEdge → ℕ,
        (G.orbitMultWeight α : ℂ) *
          ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k)) :=
    hhas.comp (tendsto_cutoffMultFinset G)
  exact ht.congr fun R ↦ (cutoff_sum_eq_sum_cutoffMultFinset G R ψ).symm

end HarmonicOrbitSeries

section UpperHalfPlaneSeries

variable {V BEdge : Type*} [Fintype BEdge]

private lemma norm_exp_I_mul_orbitMultLen {G : MetricGraph V BEdge Empty}
    (z : ℂ) (α : BEdge → ℕ) :
    ‖Complex.exp (Complex.I * z * G.orbitMultLen α)‖ =
      Real.exp (-z.im * G.orbitMultLen α) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private lemma exp_neg_mul_orbitMultLen_eq_prod {G : MetricGraph V BEdge Empty}
    (t : ℝ) (α : BEdge → ℕ) :
    Real.exp (-t * G.orbitMultLen α) = ∏ e : BEdge, (Real.exp (-t * G.edgeLen e)) ^ α e := by
  rw [G.orbitMultLen_def, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

private lemma summable_exp_neg_mul_orbitMultLen (G : MetricGraph V BEdge Empty)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun α : BEdge → ℕ ↦ Real.exp (-t * G.orbitMultLen α)) := by
  let f : BEdge → ℕ → ℝ := fun e n ↦ (Real.exp (-t * G.edgeLen e)) ^ n
  have hf_sum (e : BEdge) : Summable (fun n : ℕ ↦ ‖f e n‖) := by
    have hr_nonneg : 0 ≤ Real.exp (-t * G.edgeLen e) := (Real.exp_pos _).le
    have hr_lt : Real.exp (-t * G.edgeLen e) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (G.edgeLen_pos e))
    simpa [f, Real.norm_of_nonneg (pow_nonneg hr_nonneg _)] using
      summable_geometric_of_lt_one hr_nonneg hr_lt
  have hprod := TauCeti.summable_norm_prod_of_summable_norm hf_sum
  have hprod_eq : (fun α : BEdge → ℕ ↦ ‖∏ e : BEdge, f e (α e)‖) =
      fun α : BEdge → ℕ ↦ Real.exp (-t * G.orbitMultLen α) := by
    ext α
    rw [← exp_neg_mul_orbitMultLen_eq_prod t α, Real.norm_of_nonneg (Real.exp_pos _).le]
  rwa [hprod_eq] at hprod

/-- Absolute summability of the upper half-plane exponential orbit series for `0 < z.im`. -/
theorem summable_norm_orbitMultWeight_mul_exp [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun α : BEdge → ℕ ↦
      ‖(G.orbitMultWeight α : ℂ) *
        Complex.exp (Complex.I * z * G.orbitMultLen α)‖) := by
  have hdom : Summable (fun α : BEdge → ℕ ↦
      (2 * G.totalLen) * Real.exp (-z.im * G.orbitMultLen α)) :=
    (summable_exp_neg_mul_orbitMultLen G hz).mul_left (2 * G.totalLen)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) hdom
  rw [norm_mul, norm_exp_I_mul_orbitMultLen]
  have hw_le : ‖(G.orbitMultWeight α : ℂ)‖ ≤ 2 * G.totalLen := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using
      G.abs_orbitMultWeight_le_two_mul_totalLen hG α
  exact mul_le_mul_of_nonneg_right hw_le (Real.exp_pos _).le

/-- Unconditional summability of the upper half-plane exponential orbit series for `0 < z.im`. -/
theorem summable_orbitMultWeight_mul_exp [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun α : BEdge → ℕ ↦
      (G.orbitMultWeight α : ℂ) *
        Complex.exp (Complex.I * z * G.orbitMultLen α)) :=
  (summable_norm_orbitMultWeight_mul_exp hG hz).of_norm

private lemma re_orbitMultWeight_mul_exp [DecidableEq BEdge] {G : MetricGraph V BEdge Empty}
    (α : BEdge → ℕ) (k ε : ℝ) :
    ((G.orbitMultWeight α : ℂ) *
      Complex.exp (Complex.I * ((k : ℂ) + (ε : ℂ) * Complex.I) * G.orbitMultLen α)).re =
      G.orbitMultWeight α * Real.exp (-ε * G.orbitMultLen α) *
        Real.cos (k * G.orbitMultLen α) := by
  have harg : Complex.I * ((k : ℂ) + (ε : ℂ) * Complex.I) * (G.orbitMultLen α : ℂ) =
      ((-ε * G.orbitMultLen α : ℝ) : ℂ) + ((k * G.orbitMultLen α : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (G.orbitMultLen α : ℂ) * (ε : ℂ) * Complex.I_sq
  have hre : (Complex.exp (Complex.I * ((k : ℂ) + (ε : ℂ) * Complex.I) * G.orbitMultLen α)).re =
      Real.exp (-ε * G.orbitMultLen α) * Real.cos (k * G.orbitMultLen α) := by
    rw [harg, Complex.exp_re]
    simp
  rw [Complex.re_ofReal_mul, hre, mul_assoc]

private lemma integrand_eq_add_tsum [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε)
    (k : ℝ) :
    ((((G.totalLen : ℂ) +
      ∑' α : BEdge → ℕ,
        (G.orbitMultWeight α : ℂ) *
          Complex.exp
            (Complex.I * ((k : ℂ) + (ε : ℂ) * Complex.I) * G.orbitMultLen α)).re : ℝ) : ℂ) * ψ k =
      (G.totalLen : ℂ) * ψ k +
        ∑' α : BEdge → ℕ,
          (G.orbitMultWeight α : ℂ) * (Real.exp (-ε * G.orbitMultLen α) : ℂ) *
            ((Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k) := by
  let z : ℂ := (k : ℂ) + (ε : ℂ) * Complex.I
  have hzim : 0 < z.im := by simp [z, hε]
  have hsum_exp := summable_orbitMultWeight_mul_exp hG hzim
  have hre : ((G.totalLen : ℂ) +
      ∑' α : BEdge → ℕ,
        (G.orbitMultWeight α : ℂ) * Complex.exp (Complex.I * z * G.orbitMultLen α)).re =
      G.totalLen +
        ∑' α : BEdge → ℕ,
          G.orbitMultWeight α * Real.exp (-ε * G.orbitMultLen α) *
            Real.cos (k * G.orbitMultLen α) := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_tsum hsum_exp]
    congr 1
    refine tsum_congr fun α ↦ re_orbitMultWeight_mul_exp α k ε
  have htot : 0 ≤ G.totalLen := G.totalLen_nonneg
  have hsum_real : Summable (fun α : BEdge → ℕ ↦
      G.orbitMultWeight α * Real.exp (-ε * G.orbitMultLen α) *
        Real.cos (k * G.orbitMultLen α)) := by
    have hsum_norm := (summable_exp_neg_mul_orbitMultLen G hε).mul_left (2 * G.totalLen)
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) hsum_norm).of_norm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |G.orbitMultWeight α| * Real.exp (-ε * G.orbitMultLen α) *
          |Real.cos (k * G.orbitMultLen α)|
        ≤ (2 * G.totalLen) * Real.exp (-ε * G.orbitMultLen α) * 1 := by
          gcongr
          · exact G.abs_orbitMultWeight_le_two_mul_totalLen hG α
          · exact Real.abs_cos_le_one _
      _ = (2 * G.totalLen) * Real.exp (-ε * G.orbitMultLen α) := mul_one _
  have hsum_c : Summable (fun α : BEdge → ℕ ↦
      ((G.orbitMultWeight α * Real.exp (-ε * G.orbitMultLen α) *
        Real.cos (k * G.orbitMultLen α) : ℝ) : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.summable hsum_real
  rw [hre, Complex.ofReal_add, Complex.ofReal_tsum, add_mul, ← hsum_c.tsum_mul_right]
  congr 1
  refine tsum_congr fun α ↦ ?_
  push_cast
  ring

private lemma integral_add_tsum_eq [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ((1 / Real.pi : ℝ) : ℂ) *
      ∫ k : ℝ,
        ((((G.totalLen : ℂ) +
          ∑' α : BEdge → ℕ,
            (G.orbitMultWeight α : ℂ) *
              Complex.exp
                (Complex.I * ((k : ℂ) + (ε : ℂ) * Complex.I) * G.orbitMultLen α)).re : ℝ) : ℂ) *
          ψ k =
      ((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
        ((1 / Real.pi : ℝ) : ℂ) *
          ∑' α : BEdge → ℕ,
            (Real.exp (-ε * G.orbitMultLen α) : ℂ) *
              ((G.orbitMultWeight α : ℂ) *
                ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k) := by
  let F : (BEdge → ℕ) → ℝ → ℂ := fun α k ↦
    (G.orbitMultWeight α : ℂ) * (Real.exp (-ε * G.orbitMultLen α) : ℂ) *
      ((Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k)
  let b : (BEdge → ℕ) → ℝ := fun α ↦ 2 * G.totalLen * Real.exp (-ε * G.orbitMultLen α)
  have htot : 0 ≤ G.totalLen := G.totalLen_nonneg
  have hb_sum : Summable b := (summable_exp_neg_mul_orbitMultLen G hε).mul_left (2 * G.totalLen)
  have hF_le (α : BEdge → ℕ) (k : ℝ) : ‖F α k‖ ≤ b α * ‖ψ k‖ := by
    dsimp [F, b]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    calc |G.orbitMultWeight α| * Real.exp (-ε * G.orbitMultLen α) *
          (|Real.cos (k * G.orbitMultLen α)| * ‖ψ k‖)
        ≤ (2 * G.totalLen) * Real.exp (-ε * G.orbitMultLen α) * (1 * ‖ψ k‖) := by
          gcongr
          · exact G.abs_orbitMultWeight_le_two_mul_totalLen hG α
          · exact Real.abs_cos_le_one _
      _ = 2 * G.totalLen * Real.exp (-ε * G.orbitMultLen α) * ‖ψ k‖ := by ring
  have hF_cont (α : BEdge → ℕ) : Continuous (F α) := by
    dsimp [F]
    fun_prop
  have htsum_cont : Continuous (fun k : ℝ ↦ ∑' α : BEdge → ℕ, F α k) := by
    refine continuous_tsum hF_cont (hb_sum.mul_right (SchwartzMap.seminorm ℂ 0 0 ψ)) fun α k ↦ ?_
    exact (hF_le α k).trans (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ ψ k)
      (mul_nonneg (by linarith) (Real.exp_pos _).le))
  have htsum_int : Integrable (fun k : ℝ ↦ ∑' α : BEdge → ℕ, F α k) := by
    refine (ψ.integrable.norm.const_mul (∑' α, b α)).mono' htsum_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hsum_Fk : Summable (fun α ↦ ‖F α k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ hF_le α k) (hb_sum.mul_right _)
    calc ‖∑' α : BEdge → ℕ, F α k‖
        ≤ ∑' α : BEdge → ℕ, ‖F α k‖ := norm_tsum_le_tsum_norm hsum_Fk
      _ ≤ ∑' α : BEdge → ℕ, b α * ‖ψ k‖ :=
          hsum_Fk.tsum_le_tsum (fun α ↦ hF_le α k) (hb_sum.mul_right _)
      _ = (∑' α : BEdge → ℕ, b α) * ‖ψ k‖ := hb_sum.tsum_mul_right _
  have hF_int (α : BEdge → ℕ) : Integrable (F α) := by
    refine (ψ.integrable.norm.const_mul (b α)).mono' (hF_cont α).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k ↦ hF_le α k)
  have hF_norm_sum : Summable (fun α : BEdge → ℕ ↦ ∫ k : ℝ, ‖F α k‖) := by
    refine Summable.of_nonneg_of_le (fun α ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun α ↦ ?_) (hb_sum.mul_right (∫ k : ℝ, ‖ψ k‖))
    calc ∫ k : ℝ, ‖F α k‖
        ≤ ∫ k : ℝ, b α * ‖ψ k‖ :=
          integral_mono (hF_int α).norm (ψ.integrable.norm.const_mul (b α)) (hF_le α)
      _ = b α * ∫ k : ℝ, ‖ψ k‖ := integral_const_mul _ _
  have hint_eq : ∫ k : ℝ,
      ((((G.totalLen : ℂ) +
        ∑' α : BEdge → ℕ,
          (G.orbitMultWeight α : ℂ) *
            Complex.exp
              (Complex.I * ((k : ℂ) + (ε : ℂ) * Complex.I) * G.orbitMultLen α)).re : ℝ) : ℂ) *
        ψ k =
      (G.totalLen : ℂ) * (∫ k : ℝ, ψ k) + ∑' α : BEdge → ℕ, ∫ k : ℝ, F α k := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (integrand_eq_add_tsum hG ψ hε)),
      integral_add (ψ.integrable.const_mul _) htsum_int, integral_const_mul,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  rw [hint_eq, mul_add]
  congr 1
  · rw [← mul_assoc]
    congr 1
    push_cast
    ring
  · congr 1
    refine tsum_congr fun α ↦ ?_
    dsimp [F]
    rw [integral_const_mul]
    ring

/-- Upper half-plane boundary limit (`ε → 0⁺`) for the real part of the grouped exponential
orbit series paired against a Schwartz test function `ψ : 𝓢(ℝ, ℂ)`. -/
theorem tendsto_integral_real_orbitExpSeries [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto
      (fun ε : ℝ ↦
        ((1 / Real.pi : ℝ) : ℂ) *
          ∫ k : ℝ,
            ((((G.totalLen : ℂ) +
              ∑' α : BEdge → ℕ,
                (G.orbitMultWeight α : ℂ) *
                  Complex.exp
                    (Complex.I * ((k : ℂ) + (ε : ℂ) * Complex.I) *
                      G.orbitMultLen α)).re : ℝ) : ℂ) * ψ k)
      (𝓝[>] 0)
      (𝓝 (((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k) +
        ((1 / Real.pi : ℝ) : ℂ) *
          ∑' α : BEdge → ℕ,
            (G.orbitMultWeight α : ℂ) *
              ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k)) := by
  let g : (BEdge → ℕ) → ℂ := fun α ↦
    (G.orbitMultWeight α : ℂ) * ∫ k : ℝ, (Real.cos (k * G.orbitMultLen α) : ℂ) * ψ k
  let f : ℝ → (BEdge → ℕ) → ℂ := fun ε α ↦ (Real.exp (-ε * G.orbitMultLen α) : ℂ) * g α
  have hsum_bound : Summable (fun α ↦ ‖g α‖) :=
    summable_norm_orbitMultWeight_mul_integral_cos hG ψ
  have hlim (α : BEdge → ℕ) : Tendsto (fun ε : ℝ ↦ f ε α) (𝓝[>] 0) (𝓝 (g α)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (Real.exp (-ε * G.orbitMultLen α) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun ε : ℝ ↦ (Real.exp (-ε * G.orbitMultLen α) : ℂ)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [f] using h1.mul_const (g α)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : BEdge → ℕ, ‖f ε α‖ ≤ ‖g α‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) α
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-ε * G.orbitMultLen α) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
        (G.orbitMultLen_nonneg α))
    exact mul_le_of_le_one_left (norm_nonneg _) hexp
  have htsum_lim :
      Tendsto (fun ε : ℝ ↦ ∑' α : BEdge → ℕ, f ε α) (𝓝[>] 0) (𝓝 (∑' α : BEdge → ℕ, g α)) :=
    tendsto_tsum_of_dominated_convergence hsum_bound hlim hbound
  have hfull := (htsum_lim.const_mul ((1 / Real.pi : ℝ) : ℂ)).const_add
    (((G.totalLen / Real.pi : ℝ) : ℂ) * (∫ k : ℝ, ψ k))
  refine hfull.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_add_tsum_eq hG ψ hε).symm

end UpperHalfPlaneSeries

end MetricGraph
