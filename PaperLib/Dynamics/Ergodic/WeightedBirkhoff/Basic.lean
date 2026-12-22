module

public import PaperLib.Dynamics.Birkhoff.BochnerErgodic
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Weighted Birkhoff Sums, Smooth Bump Weights, and the Weighted Ergodic Theorem

This module develops weighted Birkhoff sums and averages on $[0, 1]$, smooth bump weight
functions with infinite-order boundary vanishing, the canonical exponential bump weight, and the
weighted Birkhoff pointwise ergodic theorem:

1. **Weight normalization sums (`PaperLib.Dynamics.weightSum`)**: algebraic identities,
   nonnegativity, bridge to `intervalIntegral.compositeTrapezoidal` when $w(0) = w(1) = 0$,
   Riemann sum convergence $(N : \mathbb{R})^{-1} W_N(w) \to \int_0^1 w(x)\,\mathrm{d}x$ for
   continuous weights on $[0, 1]$, and eventual positivity when $\int_0^1 w > 0$.
2. **Smooth bump weights (`PaperLib.Dynamics.IsSmoothBumpWeight`) and zero-extension
   (`PaperLib.Dynamics.zeroExtendBump`)**: $C^\infty$ nonnegative unit-integral weights on $[0, 1]$
   vanishing to all orders at $0$ and $1$, together with global $C^\infty$ smoothness and endpoint
   derivative vanishing of `PaperLib.Dynamics.zeroExtendBump`.
3. **Canonical exponential bump (`PaperLib.Dynamics.expBumpRaw`,
   `PaperLib.Dynamics.expBumpConst`, `PaperLib.Dynamics.expBumpWeight`)**: explicit construction
   from `expNegInvGlue (x * (1 - x))`, proof of global $C^\infty$ smoothness, symmetry, positivity
   on $(0, 1)$, `IsSmoothBumpWeight` certification, and strict positivity of
   `weightSum expBumpWeight N` for all $N \ge 2$.
4. **Weighted Birkhoff sums and averages (`PaperLib.Dynamics.weightedBirkhoffSum`,
   `PaperLib.Dynamics.weightedBirkhoffAverage`)**: module calculus (guarded constant evaluation,
   additivity, scalar homogeneity, semiconjugacy pullbacks, fixed-point evaluation) and seminorm
   bounds.
5. **Weighted Birkhoff Ergodic Theorem**: Abel summation by parts, $C^1$ mean-value bounds, and
   Cesàro convergence yield deterministic transfer from Birkhoff average convergence to weighted
   Birkhoff average convergence
   (`PaperLib.Dynamics.tendsto_weightedBirkhoffAverage_of_tendsto_birkhoffAverage`), and
   $\mu$-almost-everywhere convergence to $\int_\Omega g\,\mathrm{d}\mu$ for ergodic
   probability-preserving transformations
   (`PaperLib.Dynamics.ae_tendsto_weightedBirkhoffAverage_integral`,
   `PaperLib.Dynamics.ae_tendsto_weightedBirkhoffAverage_of_isSmoothBumpWeight`).
6. **Concrete witnesses**: positive convergence for `bochnerFinTwoObs` under $x \mapsto 1 - x$ on
   `(Fin 2, uniformFinTwoMeasure)` with `expBumpWeight`, negative non-ergodic witness under `id`,
   and boundary-vanishing failure `¬ IsSmoothBumpWeight (fun _ ↦ 1)`.

## Main definitions

- `PaperLib.Dynamics.weightSum`: discrete weight normalization sum $\sum_{n=0}^{N-1} w(n/N)$.
- `PaperLib.Dynamics.IsSmoothBumpWeight`: $C^\infty$ nonnegative unit-integral weights on $[0, 1]$
  vanishing to all orders at $0$ and $1$.
- `PaperLib.Dynamics.zeroExtendBump`: extension of a weight function by zero outside $[0, 1]$.
- `PaperLib.Dynamics.expBumpRaw`, `PaperLib.Dynamics.expBumpConst`,
  `PaperLib.Dynamics.expBumpWeight`: the canonical normalized exponential bump weight.
- `PaperLib.Dynamics.weightedBirkhoffSum`, `PaperLib.Dynamics.weightedBirkhoffAverage`: weighted
  Birkhoff sums and averages along orbits.

## Main results

- `PaperLib.Dynamics.inv_mul_weightSum_eq_compositeTrapezoidal`,
  `PaperLib.Dynamics.tendsto_inv_mul_weightSum_integral`,
  `PaperLib.Dynamics.eventually_pos_weightSum`
- `PaperLib.Dynamics.contDiff_zeroExtendBump`,
  `PaperLib.Dynamics.iteratedDeriv_zeroExtendBump_zero`,
  `PaperLib.Dynamics.iteratedDeriv_zeroExtendBump_one`
- `PaperLib.Dynamics.isSmoothBumpWeight_expBumpWeight`,
  `PaperLib.Dynamics.pos_weightSum_expBumpWeight`
- `PaperLib.Dynamics.weightedBirkhoffAverage_const`,
  `PaperLib.Dynamics.weightedBirkhoffAverage_comp_of_semiconj`,
  `PaperLib.Dynamics.norm_weightedBirkhoffAverage_le_of_nonneg`
- `PaperLib.Dynamics.tendsto_weightedBirkhoffAverage_of_tendsto_birkhoffAverage`,
  `PaperLib.Dynamics.ae_tendsto_weightedBirkhoffAverage_integral`,
  `PaperLib.Dynamics.ae_tendsto_weightedBirkhoffAverage_of_isSmoothBumpWeight`
- `PaperLib.Dynamics.tendsto_weightedBirkhoffAverage_swap_bochnerFinTwoObs`,
  `PaperLib.Dynamics.ae_tendsto_weightedBirkhoffAverage_swap_bochnerFinTwoObs`,
  `PaperLib.Dynamics.not_ae_tendsto_weightedBirkhoffAverage_id_bochnerFinTwoObs`,
  `PaperLib.Dynamics.not_isSmoothBumpWeight_const_one`

## References

- S. Das and J. A. Yorke, *Super convergence of ergodic averages for quasiperiodic orbits*,
  Nonlinearity 31 (2018), no. 2, 491–501. doi:10.1088/1361-6544/aa99a0.
- E. Sander and J. D. Meiss, *Birkhoff averages and rotational invariant circles for
  area-preserving maps*, Physica D 411 (2020), 132569. doi:10.1016/j.physd.2020.132569.
- P. Walters, *An Introduction to Ergodic Theory*, Springer, 1982.
  doi:10.1007/978-1-4612-5775-2.
- M. Einsiedler and T. Ward, *Ergodic Theory: With a View Towards Number Theory*, Springer, 2010.
  doi:10.1007/978-0-85729-021-2.
* Maria Bou-Sakr-El-Tayar, Jason J. Bramburger, Matthew J. Colbrook, *Weighted Birkhoff Averages
  Accelerate Data-Driven Methods*, arXiv:2511.17772 (2025) (source licensed under CC BY 4.0).

## Tags

ergodic theory, Birkhoff average, weighted Birkhoff average, smooth bump weight, Abel summation
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace PaperLib.Dynamics

/-! ### 1. Weight Sums, Composite Trapezoidal Bridge, and Riemann Limit -/

section WeightSum

/-- The discrete normalization sum $\sum_{n=0}^{N-1} w(n/N)$ of a weight function
$w : \mathbb{R} \to \mathbb{R}$ (equal to $0$ when $N = 0$). -/
noncomputable def weightSum (w : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, w ((n : ℝ) / N)

/-- Definitional expansion of `PaperLib.Dynamics.weightSum`. -/
theorem weightSum_def (w : ℝ → ℝ) (N : ℕ) :
    weightSum w N = ∑ n ∈ Finset.range N, w ((n : ℝ) / N) := by
  rfl

@[simp, grind =]
theorem weightSum_zero (w : ℝ → ℝ) : weightSum w 0 = 0 := by
  simp [weightSum]

@[simp, grind =]
theorem weightSum_one (w : ℝ → ℝ) : weightSum w 1 = w 0 := by
  simp [weightSum]

@[simp, grind =]
theorem weightSum_zero_fun (N : ℕ) : weightSum (fun _ : ℝ ↦ (0 : ℝ)) N = 0 := by
  simp [weightSum]

/-- Nonnegativity of `Dynamics.weightSum` when `w ≥ 0` on `Icc (0 : ℝ) 1`. -/
theorem weightSum_nonneg {w : ℝ → ℝ} (hw : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) (N : ℕ) :
    0 ≤ weightSum w N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine Finset.sum_nonneg fun n hn ↦ hw _ ⟨by positivity, ?_⟩
    exact (div_le_one (Nat.cast_pos.mpr hN)).mpr
      (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)

@[simp]
theorem weightSum_add (w₁ w₂ : ℝ → ℝ) (N : ℕ) :
    weightSum (fun x ↦ w₁ x + w₂ x) N = weightSum w₁ N + weightSum w₂ N := by
  simp [weightSum, Finset.sum_add_distrib]

@[simp]
theorem weightSum_smul (c : ℝ) (w : ℝ → ℝ) (N : ℕ) :
    weightSum (fun x ↦ c * w x) N = c * weightSum w N := by
  simp [weightSum, Finset.mul_sum]

/-- Evaluation of `Dynamics.weightSum` on the constant function `1`. -/
theorem weightSum_const_one (N : ℕ) : weightSum (fun _ : ℝ ↦ (1 : ℝ)) N = N := by
  simp [weightSum]

/-- Evaluation of `Dynamics.weightSum` on a constant function `c`. -/
theorem weightSum_const (c : ℝ) (N : ℕ) : weightSum (fun _ : ℝ ↦ c) N = (N : ℝ) * c := by
  simp [weightSum]

/-- Bridge between normalized weight sums and `intervalIntegral.compositeTrapezoidal` on `[0, 1]`
when `w 0 = 0` and `w 1 = 0`. -/
theorem inv_mul_weightSum_eq_compositeTrapezoidal {w : ℝ → ℝ} (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (N : ℕ) :
    (N : ℝ)⁻¹ * weightSum w N = intervalIntegral.compositeTrapezoidal w 0 1 N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico w 0 1 hN.ne',
      intervalIntegral.trapezoidalStep_def, hw0, hw1, sub_zero, zero_add, zero_div, zero_add,
      one_div]
    congr 1
    simp_rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
      sub_zero, zero_add, mul_one_div]
    rw [weightSum_def]
    have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_div, hw0, zero_add]

/-- Equivalent form of `Dynamics.inv_mul_weightSum_eq_compositeTrapezoidal` without division. -/
theorem weightSum_eq_mul_compositeTrapezoidal {w : ℝ → ℝ} (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (N : ℕ) :
    weightSum w N = (N : ℝ) * intervalIntegral.compositeTrapezoidal w 0 1 N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [← inv_mul_weightSum_eq_compositeTrapezoidal hw0 hw1 N,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- **Riemann sum convergence**: for any weight function $w : \mathbb{R} \to \mathbb{R}$
continuous on $[0, 1]$, the normalized weight sums $\frac{1}{N} \sum_{n=0}^{N-1} w(n/N)$ converge
to $\int_0^1 w(x)\,\mathrm{d}x$ as $N \to \infty$. -/
theorem tendsto_inv_mul_weightSum_integral {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * weightSum w N) atTop (𝓝 (∫ x in (0 : ℝ)..1, w x)) := by
  have huc : UniformContinuousOn w (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hw
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨max (N₀ + 1) 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ 1) hN)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_inv_lt : (N : ℝ)⁻¹ < δ := by
    have hN₀_le : (N₀ : ℝ) + 1 ≤ N := by
      exact_mod_cast le_trans (le_max_left (N₀ + 1) 1) hN
    have h1 : (N : ℝ)⁻¹ ≤ 1 / ((N₀ : ℝ) + 1) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) hN₀_le
    exact h1.trans_lt hN₀
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, hN_real.ne']
  have ha_step : ∀ k : ℕ, a (k + 1) - a k = (N : ℝ)⁻¹ := fun k ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]
    field_simp [hN_real.ne']
    ring
  have ha_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
    rw [← sub_nonneg, ha_step k]
    positivity
  have ha_mem : ∀ k ≤ N, a k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by positivity, (div_le_one hN_real).mpr (Nat.cast_le.mpr hk)⟩
  have hsub_Icc : ∀ k < N, Icc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦
    Icc_subset_Icc (ha_mem k hk.le).1 (ha_mem (k + 1) hk).2
  have hint_split : ∫ x in (0 : ℝ)..1, w x =
      ∑ k ∈ Finset.range N, ∫ x in a k..a (k + 1), w x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N) (f := w)
      fun k hk ↦ (hw.mono (hsub_Icc k hk)).intervalIntegrable_of_Icc (μ := volume) (ha_le k)
    rw [ha0, haN] at h
    exact h.symm
  have hsum_split : (N : ℝ)⁻¹ * weightSum w N =
      ∑ k ∈ Finset.range N, ∫ _ in a k..a (k + 1), w (a k) := by
    rw [weightSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, ha_step k]
  rw [Real.dist_eq, hsum_split, hint_split, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      |(∫ _ in a k..a (k + 1), w (a k)) - ∫ x in a k..a (k + 1), w x| ≤
        (N : ℝ)⁻¹ * (ε / 2) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hle := ha_le k
    have hint_k : IntervalIntegrable w volume (a k) (a (k + 1)) :=
      (hw.mono (hsub_Icc k hk_lt)).intervalIntegrable_of_Icc (μ := volume) hle
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_k]
    calc |∫ x in a k..a (k + 1), (w (a k) - w x)|
        ≤ ∫ x in a k..a (k + 1), |w (a k) - w x| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ _ in a k..a (k + 1), (ε / 2) := by
          refine intervalIntegral.integral_mono_on hle ?_ intervalIntegrable_const fun x hx ↦ ?_
          · exact (intervalIntegrable_const.sub hint_k).abs
          · have hx_mem : x ∈ Icc (0 : ℝ) 1 := hsub_Icc k hk_lt hx
            have hak_mem : a k ∈ Icc (0 : ℝ) 1 := ha_mem k hk_lt.le
            have hdist : dist (a k) x < δ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
              exact ((sub_le_sub_right hx.2 (a k)).trans_eq (ha_step k)).trans_lt hN_inv_lt
            have huc_k := hδ_uc (a k) hak_mem x hx_mem hdist
            rw [Real.dist_eq] at huc_k
            exact huc_k.le
      _ = (N : ℝ)⁻¹ * (ε / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, ha_step k]
  calc |∑ k ∈ Finset.range N,
        ((∫ _ in a k..a (k + 1), w (a k)) - ∫ x in a k..a (k + 1), w x)|
      ≤ ∑ k ∈ Finset.range N,
          |(∫ _ in a k..a (k + 1), w (a k)) - ∫ x in a k..a (k + 1), w x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, ((N : ℝ)⁻¹ * (ε / 2)) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hN_real.ne', one_mul]
    _ < ε := half_lt_self hε

/-- If $w$ is continuous on $[0, 1]$ with $\int_0^1 w(x)\,\mathrm{d}x > 0$, then
$\mathrm{weightSum}\,w\,N > 0$ for all sufficiently large $N$. -/
theorem eventually_pos_weightSum {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (hint : 0 < ∫ x in (0 : ℝ)..1, w x) :
    ∀ᶠ N : ℕ in atTop, 0 < weightSum w N := by
  have hlim := tendsto_inv_mul_weightSum_integral hw
  filter_upwards [hlim.eventually (Ioi_mem_nhds hint), eventually_gt_atTop 0] with N hN hN0
  have hN_inv : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN0)
  exact pos_of_mul_pos_right hN hN_inv.le

end WeightSum

/-! ### 2. Smooth Bump Weights and Global Zero-Extension -/

section SmoothBumpWeight

/-- A weight function $w : \mathbb{R} \to \mathbb{R}$ is a *smooth bump weight* on $[0, 1]$ if it
is $C^\infty$ and nonnegative on $[0, 1]$, has unit integral $\int_0^1 w(x)\,\mathrm{d}x = 1$, and
all of its iterated derivatives within $[0, 1]$ vanish at both endpoints $0$ and $1$. -/
def IsSmoothBumpWeight (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ w (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) ∧
    (∫ x in (0 : ℝ)..1, w x) = 1 ∧
    (∀ i : ℕ, iteratedDerivWithin i w (Icc (0 : ℝ) 1) 0 = 0 ∧
      iteratedDerivWithin i w (Icc (0 : ℝ) 1) 1 = 0)

/-- Definitional expansion of `PaperLib.Dynamics.IsSmoothBumpWeight`. -/
theorem isSmoothBumpWeight_def (w : ℝ → ℝ) :
    IsSmoothBumpWeight w =
      (ContDiffOn ℝ ∞ w (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) ∧
        (∫ x in (0 : ℝ)..1, w x) = 1 ∧
        (∀ i : ℕ, iteratedDerivWithin i w (Icc (0 : ℝ) 1) 0 = 0 ∧
          iteratedDerivWithin i w (Icc (0 : ℝ) 1) 1 = 0)) := by
  rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsSmoothBumpWeight`. -/
theorem isSmoothBumpWeight_iff (w : ℝ → ℝ) :
    IsSmoothBumpWeight w ↔
      ContDiffOn ℝ ∞ w (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) ∧
        (∫ x in (0 : ℝ)..1, w x) = 1 ∧
        (∀ i : ℕ, iteratedDerivWithin i w (Icc (0 : ℝ) 1) 0 = 0 ∧
          iteratedDerivWithin i w (Icc (0 : ℝ) 1) 1 = 0) := by
  rfl

/-- Smoothness of a `PaperLib.Dynamics.IsSmoothBumpWeight` on `[0, 1]`. -/
theorem IsSmoothBumpWeight.contDiffOn {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) :
    ContDiffOn ℝ ∞ w (Icc (0 : ℝ) 1) := by
  exact hw.1

/-- Continuity of a `PaperLib.Dynamics.IsSmoothBumpWeight` on `[0, 1]`. -/
theorem IsSmoothBumpWeight.continuousOn {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) :
    ContinuousOn w (Icc (0 : ℝ) 1) := by
  exact hw.1.continuousOn

/-- Nonnegativity of a `PaperLib.Dynamics.IsSmoothBumpWeight` on `[0, 1]`. -/
theorem IsSmoothBumpWeight.nonneg {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ w x := by
  exact hw.2.1 x hx

/-- Unit integral normalization $\int_0^1 w(x)\,\mathrm{d}x = 1$ of a
`PaperLib.Dynamics.IsSmoothBumpWeight`. -/
theorem IsSmoothBumpWeight.integral_eq_one {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) :
    (∫ x in (0 : ℝ)..1, w x) = 1 := by
  exact hw.2.2.1

/-- Vanishing of every iterated derivative within `[0, 1]` at the left endpoint `0`. -/
theorem IsSmoothBumpWeight.iteratedDerivWithin_zero {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w)
    (i : ℕ) : iteratedDerivWithin i w (Icc (0 : ℝ) 1) 0 = 0 := by
  exact (hw.2.2.2 i).1

/-- Vanishing of every iterated derivative within `[0, 1]` at the right endpoint `1`. -/
theorem IsSmoothBumpWeight.iteratedDerivWithin_one {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w)
    (i : ℕ) : iteratedDerivWithin i w (Icc (0 : ℝ) 1) 1 = 0 := by
  exact (hw.2.2.2 i).2

/-- Boundary vanishing `w 0 = 0` of a `PaperLib.Dynamics.IsSmoothBumpWeight`. -/
theorem IsSmoothBumpWeight.zero_eq {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) : w 0 = 0 := by
  have h := hw.iteratedDerivWithin_zero 0
  rwa [_root_.iteratedDerivWithin_zero] at h

/-- Boundary vanishing `w 1 = 0` of a `PaperLib.Dynamics.IsSmoothBumpWeight`. -/
theorem IsSmoothBumpWeight.one_eq {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) : w 1 = 0 := by
  have h := hw.iteratedDerivWithin_one 0
  rwa [_root_.iteratedDerivWithin_zero] at h

/-- Eventual positivity of `PaperLib.Dynamics.weightSum w N` for any smooth bump weight `w`. -/
theorem IsSmoothBumpWeight.eventually_pos_weightSum {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) :
    ∀ᶠ N : ℕ in atTop, 0 < weightSum w N :=
  PaperLib.Dynamics.eventually_pos_weightSum hw.continuousOn
    (by rw [hw.integral_eq_one]; norm_num)

/-- Extension of a weight function $w : \mathbb{R} \to \mathbb{R}$ by $0$ outside $[0, 1]$. -/
noncomputable def zeroExtendBump (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then w x else 0

/-- Definitional expansion of `PaperLib.Dynamics.zeroExtendBump`. -/
theorem zeroExtendBump_def (w : ℝ → ℝ) (x : ℝ) :
    zeroExtendBump w x = if x ∈ Icc (0 : ℝ) 1 then w x else 0 := by
  rfl

@[simp, grind =]
theorem zeroExtendBump_of_mem {w : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    zeroExtendBump w x = w x := by
  simp [zeroExtendBump, hx]

@[simp, grind =]
theorem zeroExtendBump_of_notMem {w : ℝ → ℝ} {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    zeroExtendBump w x = 0 := by
  simp [zeroExtendBump, hx]

/-- On $[0, 1]$, `Dynamics.zeroExtendBump w` agrees identically with `w`. -/
theorem zeroExtendBump_eqOn_Icc (w : ℝ → ℝ) :
    Set.EqOn (zeroExtendBump w) w (Icc (0 : ℝ) 1) :=
  fun _ hx ↦ zeroExtendBump_of_mem hx

private noncomputable def zeroExtendIterated (w : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then iteratedDerivWithin n w (Icc (0 : ℝ) 1) x else 0

private lemma hasDerivAt_zeroExtendIterated {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) (n : ℕ)
    (x : ℝ) :
    HasDerivAt (zeroExtendIterated w n) (zeroExtendIterated w (n + 1) x) x := by
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin n w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hw.contDiffOn.differentiableOn_iteratedDerivWithin (mod_cast WithTop.coe_lt_top n)
      uniqueDiffOn_Icc_zero_one
  have hwithin : ∀ y ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (zeroExtendIterated w n) (iteratedDerivWithin (n + 1) w (Icc (0 : ℝ) 1) y)
        (Icc (0 : ℝ) 1) y := by
    intro y hy
    have hderiv_y : HasDerivWithinAt (iteratedDerivWithin n w (Icc (0 : ℝ) 1))
        (iteratedDerivWithin (n + 1) w (Icc (0 : ℝ) 1) y) (Icc (0 : ℝ) 1) y := by
      rw [iteratedDerivWithin_succ]
      exact (hdiff y hy).hasDerivWithinAt
    exact hderiv_y.congr (fun z hz ↦ by simp [zeroExtendIterated, hz])
      (by simp [zeroExtendIterated, hy])
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have h_ev : zeroExtendIterated w n =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      simp [zeroExtendIterated, not_le.mpr hy]
    have hx_not : x ∉ Icc (0 : ℝ) 1 := fun hx ↦ not_le.mpr hx0 hx.1
    have h0 : zeroExtendIterated w (n + 1) x = 0 := by simp [zeroExtendIterated, hx_not]
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hleft : HasDerivWithinAt (zeroExtendIterated w n) 0 (Iic (0 : ℝ)) 0 := by
      have h_eq : ∀ y ∈ Iic (0 : ℝ), zeroExtendIterated w n y = 0 := by
        intro y hy
        rcases eq_or_lt_of_le hy with rfl | hy0
        · simp [zeroExtendIterated, hw.iteratedDerivWithin_zero n]
        · simp [zeroExtendIterated, not_le.mpr hy0]
      exact (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr h_eq
        (h_eq 0 le_rfl)
    have hright : HasDerivWithinAt (zeroExtendIterated w n) 0 (Ici (0 : ℝ)) 0 := by
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
      have hIcc := hwithin 0 ⟨le_rfl, zero_le_one⟩
      rw [hw.iteratedDerivWithin_zero (n + 1)] at hIcc
      exact hIcc.mono_of_mem_nhdsWithin hmem
    have h_eq0 : zeroExtendIterated w (n + 1) 0 = 0 := by
      simp [zeroExtendIterated, hw.iteratedDerivWithin_zero (n + 1)]
    rw [h_eq0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx0 hx1
      have hIcc := hwithin x ⟨hx0.le, hx1.le⟩
      have h_eq_x : zeroExtendIterated w (n + 1) x =
          iteratedDerivWithin (n + 1) w (Icc (0 : ℝ) 1) x := by
        simp [zeroExtendIterated, hx0.le, hx1.le]
      rw [h_eq_x]
      exact hIcc.hasDerivAt hmem
    · have hleft : HasDerivWithinAt (zeroExtendIterated w n) 0 (Iic (1 : ℝ)) 1 := by
        have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) := Icc_mem_nhdsLE zero_lt_one
        have hIcc := hwithin 1 ⟨zero_le_one, le_rfl⟩
        rw [hw.iteratedDerivWithin_one (n + 1)] at hIcc
        exact hIcc.mono_of_mem_nhdsWithin hmem
      have hright : HasDerivWithinAt (zeroExtendIterated w n) 0 (Ici (1 : ℝ)) 1 := by
        have h_eq : ∀ y ∈ Ici (1 : ℝ), zeroExtendIterated w n y = 0 := by
          intro y hy
          rcases eq_or_lt_of_le hy with rfl | hy1
          · simp [zeroExtendIterated, hw.iteratedDerivWithin_one n]
          · simp [zeroExtendIterated, not_le.mpr hy1]
        exact (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (0 : ℝ)).congr h_eq
          (h_eq 1 le_rfl)
      have h_eq1 : zeroExtendIterated w (n + 1) 1 = 0 := by
        simp [zeroExtendIterated, hw.iteratedDerivWithin_one (n + 1)]
      rw [h_eq1, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
      exact hleft.union hright
    · have h_ev : zeroExtendIterated w n =ᶠ[𝓝 x] 0 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        simp [zeroExtendIterated, not_le.mpr hy]
      have hx_not : x ∉ Icc (0 : ℝ) 1 := fun hx ↦ not_le.mpr hx1 hx.2
      have h1 : zeroExtendIterated w (n + 1) x = 0 := by simp [zeroExtendIterated, hx_not]
      rw [h1]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev

private lemma deriv_zeroExtendIterated {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) (n : ℕ) :
    deriv (zeroExtendIterated w n) = zeroExtendIterated w (n + 1) :=
  funext fun x ↦ (hasDerivAt_zeroExtendIterated hw n x).deriv

private lemma contDiff_nat_zeroExtendIterated {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) (m n : ℕ) :
    ContDiff ℝ m (zeroExtendIterated w n) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr
      fun x ↦ (hasDerivAt_zeroExtendIterated hw n x).continuousAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_zeroExtendIterated hw n x).differentiableAt,
      fun hω ↦ by simp at hω, ?_⟩
    rw [deriv_zeroExtendIterated hw n]
    exact ih (n + 1)

private lemma iteratedDeriv_zeroExtendIterated {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w)
    (i n : ℕ) : iteratedDeriv i (zeroExtendIterated w n) = zeroExtendIterated w (n + i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ', deriv_zeroExtendIterated hw n, ih (n + 1)]
    congr 1
    omega

/-- The zero-extension `Dynamics.zeroExtendBump w` of any smooth bump weight $w$ is globally
$C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_zeroExtendBump {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) :
    ContDiff ℝ ∞ (zeroExtendBump w) := by
  have h0 : zeroExtendBump w = zeroExtendIterated w 0 := by
    ext x
    simp [zeroExtendBump, zeroExtendIterated]
  rw [h0, contDiff_infty]
  exact fun m ↦ contDiff_nat_zeroExtendIterated hw m 0

/-- Every iterated derivative of `Dynamics.zeroExtendBump w` vanishes at $0$. -/
theorem iteratedDeriv_zeroExtendBump_zero {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) (i : ℕ) :
    iteratedDeriv i (zeroExtendBump w) 0 = 0 := by
  have h0 : zeroExtendBump w = zeroExtendIterated w 0 := by
    ext x
    simp [zeroExtendBump, zeroExtendIterated]
  rw [h0, iteratedDeriv_zeroExtendIterated hw i 0, zero_add]
  simp [zeroExtendIterated, hw.iteratedDerivWithin_zero i]

/-- Every iterated derivative of `Dynamics.zeroExtendBump w` vanishes at $1$. -/
theorem iteratedDeriv_zeroExtendBump_one {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) (i : ℕ) :
    iteratedDeriv i (zeroExtendBump w) 1 = 0 := by
  have h0 : zeroExtendBump w = zeroExtendIterated w 0 := by
    ext x
    simp [zeroExtendBump, zeroExtendIterated]
  rw [h0, iteratedDeriv_zeroExtendIterated hw i 0, zero_add]
  simp [zeroExtendIterated, hw.iteratedDerivWithin_one i]

end SmoothBumpWeight

/-! ### 3. Canonical Exponential Bump Weight -/

section ExpBumpWeight

/-- Unnormalized canonical exponential bump kernel $x \mapsto \mathrm{expNegInvGlue}(x(1 - x))$,
equal to $\exp(-(x(1 - x))^{-1})$ on $(0, 1)$ and $0$ outside $(0, 1)$. -/
noncomputable def expBumpRaw (x : ℝ) : ℝ :=
  expNegInvGlue (x * (1 - x))

/-- Definitional expansion of `PaperLib.Dynamics.expBumpRaw`. -/
theorem expBumpRaw_def (x : ℝ) : expBumpRaw x = expNegInvGlue (x * (1 - x)) := by
  rfl

/-- Explicit exponential formula for `PaperLib.Dynamics.expBumpRaw` on the open interval `(0, 1)`.
-/
theorem expBumpRaw_eq_exp {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    expBumpRaw x = Real.exp (-(x * (1 - x))⁻¹) := by
  have hpos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  simp [expBumpRaw, expNegInvGlue, not_le.mpr hpos]

/-- Nonnegativity of `PaperLib.Dynamics.expBumpRaw` everywhere on $\mathbb{R}$. -/
theorem expBumpRaw_nonneg (x : ℝ) : 0 ≤ expBumpRaw x := by
  exact expNegInvGlue.nonneg _

/-- Strict positivity of `PaperLib.Dynamics.expBumpRaw` on the open interval `(0, 1)`. -/
theorem expBumpRaw_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < expBumpRaw x := by
  exact expNegInvGlue.pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2))

/-- Vanishing of `PaperLib.Dynamics.expBumpRaw` for $x \le 0$. -/
theorem expBumpRaw_eq_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : expBumpRaw x = 0 := by
  have h1 : 0 ≤ 1 - x := by linarith
  exact expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx h1)

/-- Vanishing of `PaperLib.Dynamics.expBumpRaw` for $1 \le x$. -/
theorem expBumpRaw_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : expBumpRaw x = 0 := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : 1 - x ≤ 0 := by linarith
  exact expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0 h1)

/-- Reflection symmetry `expBumpRaw (1 - x) = expBumpRaw x` around `1 / 2`. -/
theorem expBumpRaw_symm (x : ℝ) : expBumpRaw (1 - x) = expBumpRaw x := by
  simp only [expBumpRaw]
  congr 1
  ring

/-- Global $C^\infty$ regularity of `PaperLib.Dynamics.expBumpRaw`. -/
theorem contDiff_expBumpRaw : ContDiff ℝ ∞ expBumpRaw := by
  exact expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))

/-- Strict positivity of the integral $\int_0^1 \mathrm{expBumpRaw}(x)\,\mathrm{d}x$. -/
theorem integral_expBumpRaw_pos : 0 < ∫ x in (0 : ℝ)..1, expBumpRaw x := by
  refine intervalIntegral.integral_pos zero_lt_one contDiff_expBumpRaw.continuous.continuousOn
    (fun x _ ↦ expBumpRaw_nonneg x) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  exact expBumpRaw_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩

/-- Normalization constant $(\int_0^1 \mathrm{expBumpRaw}(x)\,\mathrm{d}x)^{-1}$ of the canonical
exponential bump weight. -/
noncomputable def expBumpConst : ℝ :=
  (∫ x in (0 : ℝ)..1, expBumpRaw x)⁻¹

/-- Definitional expansion of `PaperLib.Dynamics.expBumpConst`. -/
theorem expBumpConst_def : expBumpConst = (∫ x in (0 : ℝ)..1, expBumpRaw x)⁻¹ := by
  rfl

/-- Strict positivity of `PaperLib.Dynamics.expBumpConst`. -/
theorem expBumpConst_pos : 0 < expBumpConst := by
  exact inv_pos.mpr integral_expBumpRaw_pos

/-- Canonical unit-integral $C^\infty$ exponential bump weight on $[0, 1]$. -/
noncomputable def expBumpWeight (x : ℝ) : ℝ :=
  expBumpConst * expBumpRaw x

/-- Definitional expansion of `PaperLib.Dynamics.expBumpWeight`. -/
theorem expBumpWeight_def (x : ℝ) : expBumpWeight x = expBumpConst * expBumpRaw x := by
  rfl

/-- Nonnegativity of `PaperLib.Dynamics.expBumpWeight` everywhere on $\mathbb{R}$. -/
theorem expBumpWeight_nonneg (x : ℝ) : 0 ≤ expBumpWeight x := by
  exact mul_nonneg expBumpConst_pos.le (expBumpRaw_nonneg x)

/-- Strict positivity of `PaperLib.Dynamics.expBumpWeight` on `(0, 1)`. -/
theorem expBumpWeight_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < expBumpWeight x := by
  exact mul_pos expBumpConst_pos (expBumpRaw_pos_of_mem_Ioo hx)

/-- Reflection symmetry `expBumpWeight (1 - x) = expBumpWeight x`. -/
theorem expBumpWeight_symm (x : ℝ) : expBumpWeight (1 - x) = expBumpWeight x := by
  simp only [expBumpWeight, expBumpRaw_symm]

@[simp, grind =]
theorem expBumpWeight_zero : expBumpWeight 0 = 0 := by
  simp [expBumpWeight, expBumpRaw_eq_zero_of_le_zero le_rfl]

@[simp, grind =]
theorem expBumpWeight_one : expBumpWeight 1 = 0 := by
  simp [expBumpWeight, expBumpRaw_eq_zero_of_one_le le_rfl]

/-- `Dynamics.expBumpWeight` is a smooth bump weight on `[0, 1]`. -/
theorem isSmoothBumpWeight_expBumpWeight : IsSmoothBumpWeight expBumpWeight := by
  refine ⟨(contDiff_const.mul contDiff_expBumpRaw).contDiffOn,
    fun x _ ↦ expBumpWeight_nonneg x, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · simp only [expBumpWeight, intervalIntegral.integral_const_mul, expBumpConst_def]
    exact inv_mul_cancel₀ integral_expBumpRaw_pos.ne'
  · have h_eq_deriv : iteratedDerivWithin i expBumpRaw (Icc (0 : ℝ) 1) 0 =
        iteratedDeriv i expBumpRaw 0 :=
      iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
        (contDiff_expBumpRaw.contDiffAt.of_le (mod_cast le_top)) ⟨le_rfl, zero_le_one⟩
    have h_eq_Iic : iteratedDerivWithin i expBumpRaw (Iic (0 : ℝ)) 0 =
        iteratedDeriv i expBumpRaw 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
        (contDiff_expBumpRaw.contDiffAt.of_le (mod_cast le_top)) Set.self_mem_Iic
    have h_zero_Iic : iteratedDerivWithin i expBumpRaw (Iic (0 : ℝ)) 0 = 0 := by
      have hcongr := iteratedDerivWithin_congr (n := i)
        (fun y hy ↦ expBumpRaw_eq_zero_of_le_zero (Set.mem_Iic.mp hy)) Set.self_mem_Iic
      rw [hcongr]
      cases i with
      | zero => simp
      | succ k => simp
    have hraw0 : iteratedDerivWithin i expBumpRaw (Icc (0 : ℝ) 1) 0 = 0 := by
      rw [h_eq_deriv, ← h_eq_Iic, h_zero_Iic]
    change iteratedDerivWithin i (fun x ↦ expBumpConst * expBumpRaw x) (Icc (0 : ℝ) 1) 0 = 0
    rw [iteratedDerivWithin_const_mul_field, hraw0, mul_zero]
  · have h_eq_deriv : iteratedDerivWithin i expBumpRaw (Icc (0 : ℝ) 1) 1 =
        iteratedDeriv i expBumpRaw 1 :=
      iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
        (contDiff_expBumpRaw.contDiffAt.of_le (mod_cast le_top)) ⟨zero_le_one, le_rfl⟩
    have h_eq_Ici : iteratedDerivWithin i expBumpRaw (Ici (1 : ℝ)) 1 =
        iteratedDeriv i expBumpRaw 1 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1)
        (contDiff_expBumpRaw.contDiffAt.of_le (mod_cast le_top)) Set.self_mem_Ici
    have h_zero_Ici : iteratedDerivWithin i expBumpRaw (Ici (1 : ℝ)) 1 = 0 := by
      have hcongr := iteratedDerivWithin_congr (n := i)
        (fun y hy ↦ expBumpRaw_eq_zero_of_one_le (Set.mem_Ici.mp hy)) Set.self_mem_Ici
      rw [hcongr]
      cases i with
      | zero => simp
      | succ k => simp
    have hraw1 : iteratedDerivWithin i expBumpRaw (Icc (0 : ℝ) 1) 1 = 0 := by
      rw [h_eq_deriv, ← h_eq_Ici, h_zero_Ici]
    change iteratedDerivWithin i (fun x ↦ expBumpConst * expBumpRaw x) (Icc (0 : ℝ) 1) 1 = 0
    rw [iteratedDerivWithin_const_mul_field, hraw1, mul_zero]

/-- Strict positivity of `weightSum expBumpWeight N` for every horizon `N ≥ 2`. -/
theorem pos_weightSum_expBumpWeight {N : ℕ} (hN : 2 ≤ N) : 0 < weightSum expBumpWeight N := by
  rw [weightSum_def]
  refine Finset.sum_pos' (fun k _ ↦ expBumpWeight_nonneg _)
    ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  refine expBumpWeight_pos_of_mem_Ioo ⟨?_, ?_⟩
  · positivity
  · have hN_pos : (0 : ℝ) < N := by positivity
    rw [Nat.cast_one, div_lt_one hN_pos]
    exact_mod_cast (by omega : 1 < N)

/-- At horizon `N = 1`, `weightSum expBumpWeight 1 = 0` since `expBumpWeight 0 = 0`. -/
theorem weightSum_expBumpWeight_one : weightSum expBumpWeight 1 = 0 := by
  simp

end ExpBumpWeight

/-! ### 4. Weighted Birkhoff Sums and Averages -/

section WeightedBirkhoffOps

section ModuleOps

variable {X M : Type*} [AddCommMonoid M] [Module ℝ M]

/-- The $N$-th $w$-weighted Birkhoff sum $\sum_{n=0}^{N-1} w(n/N) \cdot \varphi(T^n x)$ of an
observable $\varphi : X \to M$ along the forward orbit of $x$ under $T : X \to X$. -/
noncomputable def weightedBirkhoffSum (w : ℝ → ℝ) (T : X → X) (φ : X → M) (N : ℕ) (x : X) : M :=
  ∑ n ∈ Finset.range N, w ((n : ℝ) / N) • φ (T^[n] x)

/-- Definitional expansion of `PaperLib.Dynamics.weightedBirkhoffSum`. -/
theorem weightedBirkhoffSum_def (w : ℝ → ℝ) (T : X → X) (φ : X → M) (N : ℕ) (x : X) :
    weightedBirkhoffSum w T φ N x = ∑ n ∈ Finset.range N, w ((n : ℝ) / N) • φ (T^[n] x) := by
  rfl

theorem weightedBirkhoffSum_zero_apply (w : ℝ → ℝ) (T : X → X) (φ : X → M) (x : X) :
    weightedBirkhoffSum w T φ 0 x = 0 := by
  simp [weightedBirkhoffSum]

@[simp]
theorem weightedBirkhoffSum_zero (w : ℝ → ℝ) (T : X → X) (φ : X → M) :
    weightedBirkhoffSum w T φ 0 = 0 :=
  funext <| weightedBirkhoffSum_zero_apply w T φ

/-- The $N$-th $w$-weighted Birkhoff average $(W_N(w))^{-1} \cdot S_{w, N}^T \varphi(x)$
(totalized to `0` when `weightSum w N = 0`). -/
noncomputable def weightedBirkhoffAverage (w : ℝ → ℝ) (T : X → X) (φ : X → M) (N : ℕ)
    (x : X) : M :=
  (weightSum w N)⁻¹ • weightedBirkhoffSum w T φ N x

/-- Definitional expansion of `PaperLib.Dynamics.weightedBirkhoffAverage`. -/
theorem weightedBirkhoffAverage_def (w : ℝ → ℝ) (T : X → X) (φ : X → M) (N : ℕ) (x : X) :
    weightedBirkhoffAverage w T φ N x = (weightSum w N)⁻¹ • weightedBirkhoffSum w T φ N x := by
  rfl

theorem weightedBirkhoffAverage_zero_apply (w : ℝ → ℝ) (T : X → X) (φ : X → M) (x : X) :
    weightedBirkhoffAverage w T φ 0 x = 0 := by
  simp [weightedBirkhoffAverage]

@[simp]
theorem weightedBirkhoffAverage_zero (w : ℝ → ℝ) (T : X → X) (φ : X → M) :
    weightedBirkhoffAverage w T φ 0 = 0 :=
  funext <| weightedBirkhoffAverage_zero_apply w T φ

/-- Scaling `Dynamics.weightedBirkhoffAverage` by `weightSum w N` recovers
`Dynamics.weightedBirkhoffSum` whenever `weightSum w N ≠ 0`. -/
theorem smul_weightedBirkhoffAverage_eq_weightedBirkhoffSum (w : ℝ → ℝ) (T : X → X) (φ : X → M)
    {N : ℕ} (hw : weightSum w N ≠ 0) (x : X) :
    weightSum w N • weightedBirkhoffAverage w T φ N x = weightedBirkhoffSum w T φ N x :=
  smul_inv_smul₀ hw _

/-- The `N`-th weighted Birkhoff sum of a constant observable `fun _ ↦ c` equals
`weightSum w N • c`. -/
theorem weightedBirkhoffSum_const_apply (w : ℝ → ℝ) (T : X → X) (c : M) (N : ℕ) (x : X) :
    weightedBirkhoffSum w T (fun _ ↦ c) N x = weightSum w N • c := by
  simp [weightedBirkhoffSum, weightSum, Finset.sum_smul]

/-- Function-level evaluation of `Dynamics.weightedBirkhoffSum` on a constant observable. -/
theorem weightedBirkhoffSum_const (w : ℝ → ℝ) (T : X → X) (c : M) (N : ℕ) :
    weightedBirkhoffSum w T (fun _ ↦ c) N = fun _ ↦ weightSum w N • c :=
  funext <| weightedBirkhoffSum_const_apply w T c N

/-- The `N`-th weighted Birkhoff average of a constant observable `fun _ ↦ c` equals `c` whenever
`weightSum w N ≠ 0`. -/
theorem weightedBirkhoffAverage_const_apply (w : ℝ → ℝ) (T : X → X) (c : M) {N : ℕ}
    (hw : weightSum w N ≠ 0) (x : X) :
    weightedBirkhoffAverage w T (fun _ ↦ c) N x = c := by
  rw [weightedBirkhoffAverage_def, weightedBirkhoffSum_const_apply, inv_smul_smul₀ hw]

/-- Function-level evaluation of `Dynamics.weightedBirkhoffAverage` on a constant observable
whenever `weightSum w N ≠ 0`. -/
theorem weightedBirkhoffAverage_const (w : ℝ → ℝ) (T : X → X) (c : M) {N : ℕ}
    (hw : weightSum w N ≠ 0) :
    weightedBirkhoffAverage w T (fun _ ↦ c) N = fun _ ↦ c :=
  funext <| weightedBirkhoffAverage_const_apply w T c hw

/-- Pointwise evaluation of `PaperLib.Dynamics.weightedBirkhoffSum` at a fixed point `T x = x`. -/
theorem weightedBirkhoffSum_eq_of_isFixedPt {T : X → X} {x : X}
    (hx : Function.IsFixedPt T x) (w : ℝ → ℝ) (φ : X → M) (N : ℕ) :
    weightedBirkhoffSum w T φ N x = weightSum w N • φ x := by
  simp only [weightedBirkhoffSum_def, weightSum_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [(hx.iterate n).eq]

/-- Pointwise evaluation of `PaperLib.Dynamics.weightedBirkhoffAverage` at a fixed point `T x = x`
whenever `weightSum w N ≠ 0`. -/
theorem weightedBirkhoffAverage_eq_of_isFixedPt {T : X → X} {x : X}
    (hx : Function.IsFixedPt T x) (w : ℝ → ℝ) (φ : X → M) {N : ℕ} (hw : weightSum w N ≠ 0) :
    weightedBirkhoffAverage w T φ N x = φ x := by
  rw [weightedBirkhoffAverage_def, weightedBirkhoffSum_eq_of_isFixedPt hx w φ N, inv_smul_smul₀ hw]

theorem weightedBirkhoffSum_add_apply (w : ℝ → ℝ) (T : X → X) (φ ψ : X → M) (N : ℕ) (x : X) :
    weightedBirkhoffSum w T (φ + ψ) N x =
      weightedBirkhoffSum w T φ N x + weightedBirkhoffSum w T ψ N x := by
  simp [weightedBirkhoffSum_def, smul_add, Finset.sum_add_distrib]

/-- Function-level additivity of `PaperLib.Dynamics.weightedBirkhoffSum`. -/
theorem weightedBirkhoffSum_add (w : ℝ → ℝ) (T : X → X) (φ ψ : X → M) (N : ℕ) :
    weightedBirkhoffSum w T (φ + ψ) N =
      weightedBirkhoffSum w T φ N + weightedBirkhoffSum w T ψ N :=
  funext <| weightedBirkhoffSum_add_apply w T φ ψ N

theorem weightedBirkhoffAverage_add_apply (w : ℝ → ℝ) (T : X → X) (φ ψ : X → M) (N : ℕ)
    (x : X) :
    weightedBirkhoffAverage w T (φ + ψ) N x =
      weightedBirkhoffAverage w T φ N x + weightedBirkhoffAverage w T ψ N x := by
  simp [weightedBirkhoffAverage_def, weightedBirkhoffSum_add_apply, smul_add]

/-- Function-level additivity of `PaperLib.Dynamics.weightedBirkhoffAverage`. -/
theorem weightedBirkhoffAverage_add (w : ℝ → ℝ) (T : X → X) (φ ψ : X → M) (N : ℕ) :
    weightedBirkhoffAverage w T (φ + ψ) N =
      weightedBirkhoffAverage w T φ N + weightedBirkhoffAverage w T ψ N :=
  funext <| weightedBirkhoffAverage_add_apply w T φ ψ N

theorem weightedBirkhoffSum_smul_apply {S : Type*} [DistribSMul S M] [SMulCommClass ℝ S M]
    (w : ℝ → ℝ) (T : X → X) (c : S) (φ : X → M) (N : ℕ) (x : X) :
    weightedBirkhoffSum w T (fun y ↦ c • φ y) N x = c • weightedBirkhoffSum w T φ N x := by
  simp only [weightedBirkhoffSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_comm]

/-- Scalar homogeneity of `PaperLib.Dynamics.weightedBirkhoffSum`. -/
theorem weightedBirkhoffSum_smul {S : Type*} [DistribSMul S M] [SMulCommClass ℝ S M]
    (w : ℝ → ℝ) (T : X → X) (c : S) (φ : X → M) (N : ℕ) :
    weightedBirkhoffSum w T (c • φ) N = c • weightedBirkhoffSum w T φ N :=
  funext <| weightedBirkhoffSum_smul_apply w T c φ N

theorem weightedBirkhoffAverage_smul_apply {S : Type*} [DistribSMul S M] [SMulCommClass ℝ S M]
    (w : ℝ → ℝ) (T : X → X) (c : S) (φ : X → M) (N : ℕ) (x : X) :
    weightedBirkhoffAverage w T (fun y ↦ c • φ y) N x =
      c • weightedBirkhoffAverage w T φ N x := by
  rw [weightedBirkhoffAverage_def, weightedBirkhoffSum_smul_apply, smul_comm,
    ← weightedBirkhoffAverage_def]

/-- Scalar homogeneity of `PaperLib.Dynamics.weightedBirkhoffAverage`. -/
theorem weightedBirkhoffAverage_smul {S : Type*} [DistribSMul S M] [SMulCommClass ℝ S M]
    (w : ℝ → ℝ) (T : X → X) (c : S) (φ : X → M) (N : ℕ) :
    weightedBirkhoffAverage w T (c • φ) N = c • weightedBirkhoffAverage w T φ N :=
  funext <| weightedBirkhoffAverage_smul_apply w T c φ N

/-- With the constant unit weight `fun _ ↦ 1`, `PaperLib.Dynamics.weightedBirkhoffAverage`
coincides with Mathlib's `birkhoffAverage ℝ`. -/
theorem weightedBirkhoffAverage_const_one (T : X → X) (φ : X → M) (N : ℕ) (x : X) :
    weightedBirkhoffAverage (fun _ : ℝ ↦ (1 : ℝ)) T φ N x = birkhoffAverage ℝ T φ N x := by
  simp [weightedBirkhoffAverage_def, weightedBirkhoffSum_def, weightSum_const_one,
    birkhoffAverage, birkhoffSum]

/-- Pullback of `PaperLib.Dynamics.weightedBirkhoffSum` along a semiconjugacy `π : X → Y`. -/
theorem weightedBirkhoffSum_comp_apply_of_semiconj {Y : Type*} {π : X → Y}
    {T : X → X} {S : Y → Y} (hπ : Function.Semiconj π T S) (w : ℝ → ℝ) (ψ : Y → M)
    (N : ℕ) (x : X) :
    weightedBirkhoffSum w T (ψ ∘ π) N x = weightedBirkhoffSum w S ψ N (π x) := by
  simp only [weightedBirkhoffSum_def, comp_apply, hπ.iterate_right _ x]

/-- Function-level pullback of `PaperLib.Dynamics.weightedBirkhoffSum` along a semiconjugacy. -/
theorem weightedBirkhoffSum_comp_of_semiconj {Y : Type*} {π : X → Y}
    {T : X → X} {S : Y → Y} (hπ : Function.Semiconj π T S) (w : ℝ → ℝ) (ψ : Y → M) (N : ℕ) :
    weightedBirkhoffSum w T (ψ ∘ π) N = weightedBirkhoffSum w S ψ N ∘ π :=
  funext <| weightedBirkhoffSum_comp_apply_of_semiconj hπ w ψ N

/-- Pullback of `PaperLib.Dynamics.weightedBirkhoffAverage` along a semiconjugacy `π : X → Y`. -/
theorem weightedBirkhoffAverage_comp_apply_of_semiconj {Y : Type*} {π : X → Y}
    {T : X → X} {S : Y → Y} (hπ : Function.Semiconj π T S) (w : ℝ → ℝ) (ψ : Y → M)
    (N : ℕ) (x : X) :
    weightedBirkhoffAverage w T (ψ ∘ π) N x = weightedBirkhoffAverage w S ψ N (π x) := by
  simp only [weightedBirkhoffAverage_def, weightedBirkhoffSum_comp_apply_of_semiconj hπ]

/-- Function-level pullback of `PaperLib.Dynamics.weightedBirkhoffAverage` along a semiconjugacy.
-/
theorem weightedBirkhoffAverage_comp_of_semiconj {Y : Type*} {π : X → Y}
    {T : X → X} {S : Y → Y} (hπ : Function.Semiconj π T S) (w : ℝ → ℝ) (ψ : Y → M)
    (N : ℕ) :
    weightedBirkhoffAverage w T (ψ ∘ π) N = weightedBirkhoffAverage w S ψ N ∘ π :=
  funext <| weightedBirkhoffAverage_comp_apply_of_semiconj hπ w ψ N

end ModuleOps

section GroupOps

variable {X G : Type*} [AddCommGroup G] [Module ℝ G]

theorem weightedBirkhoffSum_sub_apply (w : ℝ → ℝ) (T : X → X) (φ ψ : X → G) (N : ℕ) (x : X) :
    weightedBirkhoffSum w T (φ - ψ) N x =
      weightedBirkhoffSum w T φ N x - weightedBirkhoffSum w T ψ N x := by
  simp [weightedBirkhoffSum_def, smul_sub, Finset.sum_sub_distrib]

theorem weightedBirkhoffAverage_sub_apply (w : ℝ → ℝ) (T : X → X) (φ ψ : X → G) (N : ℕ)
    (x : X) :
    weightedBirkhoffAverage w T (φ - ψ) N x =
      weightedBirkhoffAverage w T φ N x - weightedBirkhoffAverage w T ψ N x := by
  simp [weightedBirkhoffAverage_def, weightedBirkhoffSum_sub_apply, smul_sub]

/-- Function-level subtraction for `Dynamics.weightedBirkhoffAverage`. -/
theorem weightedBirkhoffAverage_sub (w : ℝ → ℝ) (T : X → X) (φ ψ : X → G) (N : ℕ) :
    weightedBirkhoffAverage w T (φ - ψ) N =
      weightedBirkhoffAverage w T φ N - weightedBirkhoffAverage w T ψ N :=
  funext <| weightedBirkhoffAverage_sub_apply w T φ ψ N

end GroupOps

section NormedOps

variable {X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm domination of `Dynamics.weightedBirkhoffSum` when `w ≥ 0` on `[0, 1]`. -/
theorem norm_weightedBirkhoffSum_le_of_nonneg {w : ℝ → ℝ}
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) (T : X → X) (φ : X → E) (N : ℕ) (x : X) :
    ‖weightedBirkhoffSum w T φ N x‖ ≤ weightedBirkhoffSum w T (fun y ↦ ‖φ y‖) N x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [weightedBirkhoffSum_zero_apply]
  · rw [weightedBirkhoffSum_def, weightedBirkhoffSum_def]
    refine (norm_sum_le (Finset.range N) _).trans_eq ?_
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_mem : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hN)).mpr
        (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)⟩
    rw [norm_smul, Real.norm_of_nonneg (hw _ hn_mem), smul_eq_mul]

/-- Norm domination of `Dynamics.weightedBirkhoffAverage` when `w ≥ 0` on `[0, 1]`. -/
theorem norm_weightedBirkhoffAverage_le_weightedBirkhoffAverage_norm {w : ℝ → ℝ}
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) (T : X → X) (φ : X → E) (N : ℕ) (x : X) :
    ‖weightedBirkhoffAverage w T φ N x‖ ≤
      weightedBirkhoffAverage w T (fun y ↦ ‖φ y‖) N x := by
  rw [weightedBirkhoffAverage_def, weightedBirkhoffAverage_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (weightSum_nonneg hw N)), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_weightedBirkhoffSum_le_of_nonneg hw T φ N x)
    (inv_nonneg.mpr (weightSum_nonneg hw N))

/-- Finite-orbit uniform norm bound for `Dynamics.weightedBirkhoffAverage` when `w ≥ 0` on
`[0, 1]` and `0 < weightSum w N`. -/
theorem norm_weightedBirkhoffAverage_le_of_nonneg {w : ℝ → ℝ}
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) (T : X → X) (φ : X → E) {N : ℕ}
    (hwN : 0 < weightSum w N) {B : ℝ} {x : X} (hφ : ∀ k < N, ‖φ (T^[k] x)‖ ≤ B) :
    ‖weightedBirkhoffAverage w T φ N x‖ ≤ B := by
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp at hwN
  refine (norm_weightedBirkhoffAverage_le_weightedBirkhoffAverage_norm hw T φ N x).trans ?_
  rw [weightedBirkhoffAverage_def, smul_eq_mul, inv_mul_le_iff₀ hwN, mul_comm]
  rw [weightedBirkhoffSum_def, weightSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < N := Finset.mem_range.mp hk
  have hk_mem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk_lt.le)⟩
  rw [smul_eq_mul, mul_comm B (w ((k : ℝ) / N))]
  exact mul_le_mul_of_nonneg_left (hφ k hk_lt) (hw _ hk_mem)

end NormedOps

end WeightedBirkhoffOps

/-! ### 5. Weighted Birkhoff Ergodic Theorem -/

section WeightedErgodic

private lemma tendsto_inv_smul_weightedBirkhoffSum_sub_tendsto_zero
    {X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1))
    {f : X → X} {g : X → E} {x : X} {L : E}
    (hx : Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, w ((k : ℝ) / N) • (g (f^[k] x) - L))
      atTop (𝓝 0) := by
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := hw.continuousOn
  have hne_Icc : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hw_cont.abs
  let M₀ : ℝ := |w t₀|
  have hM₀_bound : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ M₀ := fun t ht ↦ ht₀ ht
  have hderiv_cont : ContinuousOn (derivWithin w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hw.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hderiv_cont.abs
  let M₁ : ℝ := |derivWithin w (Icc (0 : ℝ) 1) t₁|
  have hM₁_nonneg : 0 ≤ M₁ := abs_nonneg _
  have hM₁_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin w (Icc (0 : ℝ) 1) t‖ ≤ M₁ := fun t ht ↦ by
    rw [Real.norm_eq_abs]; exact ht₁ ht
  have hw_diff : DifferentiableOn ℝ w (Icc (0 : ℝ) 1) := hw.differentiableOn one_ne_zero
  let u : ℕ → E := fun k ↦ g (f^[k] x) - L
  let δ : ℕ → E := fun m ↦ birkhoffAverage ℝ f g m x - L
  have hU_eq : ∀ m : ℕ, (∑ k ∈ Finset.range m, u k) = (m : ℝ) • δ m := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hsum : (∑ k ∈ Finset.range m, u k) = birkhoffSum f g m x - (m : ℝ) • L := by
        simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          Nat.cast_smul_eq_nsmul]
        rfl
      have havg : (m : ℝ) • birkhoffAverage ℝ f g m x = birkhoffSum f g m x := by
        rw [birkhoffAverage]
        exact smul_inv_smul₀ hm_real _
      rw [hsum, ← havg, ← smul_sub]
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, sub_self] using hx.sub (tendsto_const_nhds (x := L))
  have hterm1 : Tendsto (fun N : ℕ ↦ w (((N - 1 : ℕ) : ℝ) / N) • δ N) atTop (𝓝 0) := by
    have hbound : ∀ᶠ N : ℕ in atTop, ‖w (((N - 1 : ℕ) : ℝ) / N) • δ N‖ ≤ M₀ * ‖δ N‖ := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hmem : ((N - 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.sub_le N 1))⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM₀_bound _ hmem) (norm_nonneg _)
    have hzero : Tendsto (fun N : ℕ ↦ M₀ * ‖δ N‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := M₀)).mul hδ_lim.norm
    exact squeeze_zero_norm' hbound hzero
  let R : ℕ → E := fun N ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range (N - 1),
    (w (((k + 1 : ℕ) : ℝ) / N) - w ((k : ℝ) / N)) • (((k + 1 : ℕ) : ℝ) • δ (k + 1))
  have hterm2 : Tendsto R atTop (𝓝 0) := by
    have hces : Tendsto (fun N : ℕ ↦ M₁ * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ‖δ m‖))
        atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := M₁)).mul hδ_lim.norm.cesaro
    refine squeeze_zero_norm' ?_ hces
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum_le :
        ‖∑ k ∈ Finset.range (N - 1),
            (w (((k + 1 : ℕ) : ℝ) / N) - w ((k : ℝ) / N)) • (((k + 1 : ℕ) : ℝ) • δ (k + 1))‖ ≤
          ∑ k ∈ Finset.range (N - 1), M₁ * ‖δ (k + 1)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_lt : k < N - 1 := Finset.mem_range.mp hk
      have hk_mem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr (by omega))⟩
      have hk1_mem : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr (by omega))⟩
      have hmvt : |w (((k + 1 : ℕ) : ℝ) / N) - w ((k : ℝ) / N)| ≤ M₁ * (N : ℝ)⁻¹ := by
        have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
          hw_diff hM₁_bound hk_mem hk1_mem
        have hstep : ‖((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N‖ = (N : ℝ)⁻¹ := by
          rw [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
            one_div, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
        simpa only [Real.norm_eq_abs, hstep] using h
      rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      have hkn : ((k + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hN_pos]
        exact_mod_cast (by omega : k + 1 ≤ N)
      calc |w (((k + 1 : ℕ) : ℝ) / N) - w ((k : ℝ) / N)| * (((k + 1 : ℕ) : ℝ) * ‖δ (k + 1)‖)
          ≤ (M₁ * (N : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * ‖δ (k + 1)‖) := by gcongr
        _ = M₁ * (((k + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹) * ‖δ (k + 1)‖ := by ring
        _ ≤ M₁ * 1 * ‖δ (k + 1)‖ := by gcongr
        _ = M₁ * ‖δ (k + 1)‖ := by ring
    have hshift : ∑ k ∈ Finset.range (N - 1), ‖δ (k + 1)‖ ≤ ∑ m ∈ Finset.range N, ‖δ m‖ := by
      have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
      nth_rw 2 [← hN_eq]
      rw [Finset.sum_range_succ']
      exact le_add_of_nonneg_right (norm_nonneg _)
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (N - 1),
            (w (((k + 1 : ℕ) : ℝ) / N) - w ((k : ℝ) / N)) • (((k + 1 : ℕ) : ℝ) • δ (k + 1))‖
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range (N - 1), M₁ * ‖δ (k + 1)‖ := by gcongr
      _ = M₁ * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range (N - 1), ‖δ (k + 1)‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ M₁ * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ‖δ m‖) := by gcongr
  have hdiff_lim : Tendsto (fun N : ℕ ↦ w (((N - 1 : ℕ) : ℝ) / N) • δ N - R N) atTop (𝓝 0) := by
    simpa only [sub_zero] using hterm1.sub hterm2
  refine hdiff_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  symm
  rw [Finset.sum_range_by_parts (fun k ↦ w ((k : ℝ) / N)) u N, smul_sub]
  change (N : ℝ)⁻¹ • (w (((N - 1 : ℕ) : ℝ) / N) • ∑ k ∈ Finset.range N, u k) -
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range (N - 1),
        (w (((k + 1 : ℕ) : ℝ) / N) - w ((k : ℝ) / N)) • ∑ j ∈ Finset.range (k + 1), u j = _
  rw [hU_eq N, smul_smul, smul_smul, mul_comm (N : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hN_real,
    mul_one]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hU_eq (k + 1)]

/-- **Deterministic Abel–Cesàro transfer**: if the unweighted Birkhoff averages of $g : X \to E$
along the forward orbit of $x$ under $f$ converge to $L \in E$, and $w : \mathbb{R} \to \mathbb{R}$
is $C^1$ on $[0, 1]$ with $\int_0^1 w(t)\,\mathrm{d}t \ne 0$, then the $w$-weighted Birkhoff
averages converge to $L$ as well. -/
theorem tendsto_weightedBirkhoffAverage_of_tendsto_birkhoffAverage
    {X E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1))
    (hw_int : (∫ t in (0 : ℝ)..1, w t) ≠ 0)
    {f : X → X} {g : X → E} {x : X} {L : E}
    (hx : Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 L)) :
    Tendsto (fun N ↦ weightedBirkhoffAverage w f g N x) atTop (𝓝 L) := by
  let S : ℕ → E := fun N ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, w ((k : ℝ) / N) • (g (f^[k] x) - L)
  have hS_lim : Tendsto S atTop (𝓝 0) := tendsto_inv_smul_weightedBirkhoffSum_sub_tendsto_zero hw hx
  let I : ℝ := ∫ t in (0 : ℝ)..1, w t
  have hW_lim : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ * weightSum w N)⁻¹) atTop (𝓝 I⁻¹) :=
    (tendsto_inv_mul_weightSum_integral hw.continuousOn).inv₀ hw_int
  have hdiff_tendsto : Tendsto (fun N ↦ weightedBirkhoffAverage w f g N x - L) atTop (𝓝 0) := by
    have hprod : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ * weightSum w N)⁻¹ • S N) atTop (𝓝 0) := by
      simpa only [smul_zero] using hW_lim.smul hS_lim
    refine hprod.congr' ?_
    have hW_ne : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * weightSum w N ≠ 0 :=
      (tendsto_inv_mul_weightSum_integral hw.continuousOn).eventually_ne hw_int
    filter_upwards [hW_ne, eventually_ge_atTop 1] with N hWN hN
    have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    have hwN_ne : weightSum w N ≠ 0 := right_ne_zero_of_mul hWN
    have hsum_L : weightedBirkhoffSum w f g N x - weightSum w N • L =
        ∑ k ∈ Finset.range N, w ((k : ℝ) / N) • (g (f^[k] x) - L) := by
      rw [weightedBirkhoffSum_def, weightSum_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smul_sub]
    calc ((N : ℝ)⁻¹ * weightSum w N)⁻¹ • S N
        = ((weightSum w N)⁻¹ * (N : ℝ)) • S N := by
          rw [mul_inv, inv_inv, mul_comm (weightSum w N)⁻¹ (N : ℝ)]
      _ = (weightSum w N)⁻¹ • ∑ k ∈ Finset.range N, w ((k : ℝ) / N) • (g (f^[k] x) - L) := by
          dsimp only [S]
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ hN_real, mul_one]
      _ = (weightSum w N)⁻¹ • (weightedBirkhoffSum w f g N x - weightSum w N • L) := by
          rw [hsum_L]
      _ = weightedBirkhoffAverage w f g N x - L := by
          rw [smul_sub, ← weightedBirkhoffAverage_def, inv_smul_smul₀ hwN_ne]
  simpa only [sub_add_cancel, zero_add] using hdiff_tendsto.add (tendsto_const_nhds (x := L))

/-- **Weighted Birkhoff Pointwise Ergodic Theorem**: for an ergodic transformation $f : \Omega \to
\Omega$ of a probability space $(\Omega, \mathcal{F}, \mu)$, a Bochner-integrable observable
$g : \Omega \to E$ valued in a real Banach space $E$, and any $C^1$ weight $w$ on $[0, 1]$ with
$\int_0^1 w(x)\,\mathrm{d}x = 1$, the $w$-weighted Birkhoff averages
`PaperLib.Dynamics.weightedBirkhoffAverage w f g N x` converge $\mu$-almost everywhere to
$\int_\Omega g\,\mathrm{d}\mu$. -/
theorem ae_tendsto_weightedBirkhoffAverage_integral
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → Ω} (hT : Ergodic f μ) {g : Ω → E} (hg : Integrable g μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1))
    (hw_int : (∫ x in (0 : ℝ)..1, w x) = 1) :
    ∀ᵐ x ∂μ, Tendsto (fun N ↦ weightedBirkhoffAverage w f g N x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  filter_upwards [hT.ae_tendsto_bochner_birkhoffAverage_integral hg] with x hx
  exact tendsto_weightedBirkhoffAverage_of_tendsto_birkhoffAverage hw (by simp [hw_int]) hx

/-- **Weighted Birkhoff Pointwise Ergodic Theorem (Smooth Bump Specialization)**: for an ergodic
probability-preserving transformation $f : \Omega \to \Omega$, a Bochner-integrable Banach-space
observable $g : \Omega \to E$, and any smooth bump weight $w$
(`PaperLib.Dynamics.IsSmoothBumpWeight w`), the $w$-weighted Birkhoff averages converge
$\mu$-almost everywhere to $\int_\Omega g\,\mathrm{d}\mu$. -/
theorem ae_tendsto_weightedBirkhoffAverage_of_isSmoothBumpWeight
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → Ω} (hT : Ergodic f μ) {g : Ω → E} (hg : Integrable g μ)
    {w : ℝ → ℝ} (hw : IsSmoothBumpWeight w) :
    ∀ᵐ x ∂μ, Tendsto (fun N ↦ weightedBirkhoffAverage w f g N x) atTop (𝓝 (∫ y, g y ∂μ)) :=
  ae_tendsto_weightedBirkhoffAverage_integral hT hg
    (hw.contDiffOn.of_le (mod_cast le_top)) hw.integral_eq_one

end WeightedErgodic

/-! ### 6. Concrete Positive, Non-Ergodic, and Boundary-Vanishing Witnesses -/

section Witnesses

/-- Under the ergodic swap $T(x) = 1 - x$ on `Fin 2` with the canonical exponential bump weight
`expBumpWeight`, the weighted Birkhoff averages of `bochnerFinTwoObs` converge at every
$x \in \mathrm{Fin}\,2$ to $(1/2, 1/2)$. -/
theorem tendsto_weightedBirkhoffAverage_swap_bochnerFinTwoObs (x : Fin 2) :
    Tendsto (fun N ↦ weightedBirkhoffAverage expBumpWeight (fun y : Fin 2 ↦ 1 - y)
      bochnerFinTwoObs N x) atTop (𝓝 (WithLp.toLp 2 ![1 / 2, 1 / 2])) :=
  tendsto_weightedBirkhoffAverage_of_tendsto_birkhoffAverage
    (isSmoothBumpWeight_expBumpWeight.contDiffOn.of_le (mod_cast le_top))
    (by simp [isSmoothBumpWeight_expBumpWeight.integral_eq_one])
    (tendsto_birkhoffAverage_swap_bochnerFinTwoObs x)

/-- Under the ergodic swap $T(x) = 1 - x$ on `(Fin 2, uniformFinTwoMeasure)` with
`expBumpWeight`, the weighted Birkhoff averages of `bochnerFinTwoObs` converge almost everywhere
to $\int \mathrm{bochnerFinTwoObs}\,\mathrm{d}\mu$. -/
theorem ae_tendsto_weightedBirkhoffAverage_swap_bochnerFinTwoObs :
    ∀ᵐ x ∂uniformFinTwoMeasure,
      Tendsto (fun N ↦ weightedBirkhoffAverage expBumpWeight (fun y : Fin 2 ↦ 1 - y)
        bochnerFinTwoObs N x) atTop (𝓝 (∫ y, bochnerFinTwoObs y ∂uniformFinTwoMeasure)) :=
  ae_tendsto_weightedBirkhoffAverage_of_isSmoothBumpWeight ergodic_swap_uniformFinTwoMeasure
    Integrable.of_finite isSmoothBumpWeight_expBumpWeight

/-- Under the non-ergodic identity map $\mathrm{id} : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$ with
`expBumpWeight`, every weighted Birkhoff average of length $N \ge 2$ recovers `bochnerFinTwoObs`
pointwise. -/
theorem weightedBirkhoffAverage_id_bochnerFinTwoObs {N : ℕ} (hN : 2 ≤ N) (x : Fin 2) :
    weightedBirkhoffAverage expBumpWeight (id : Fin 2 → Fin 2) bochnerFinTwoObs N x =
      bochnerFinTwoObs x :=
  weightedBirkhoffAverage_eq_of_isFixedPt (Function.isFixedPt_id x) expBumpWeight bochnerFinTwoObs
    (pos_weightSum_expBumpWeight hN).ne'

/-- Under the non-ergodic identity map on `Fin 2`, the `expBumpWeight`-weighted Birkhoff averages
of `bochnerFinTwoObs` at $x$ converge to `bochnerFinTwoObs x`. -/
theorem tendsto_weightedBirkhoffAverage_id_bochnerFinTwoObs (x : Fin 2) :
    Tendsto (fun N ↦ weightedBirkhoffAverage expBumpWeight (id : Fin 2 → Fin 2)
      bochnerFinTwoObs N x) atTop (𝓝 (bochnerFinTwoObs x)) :=
  tendsto_const_nhds.congr' <|
    (eventually_ge_atTop 2).mono fun _ hN ↦
      (weightedBirkhoffAverage_id_bochnerFinTwoObs hN x).symm

/-- Negative non-ergodic witness: the `expBumpWeight`-weighted Birkhoff averages of
`bochnerFinTwoObs` under `id` do NOT converge `uniformFinTwoMeasure`-almost everywhere to
$\int \mathrm{bochnerFinTwoObs}\,\mathrm{d}\mu$. -/
theorem not_ae_tendsto_weightedBirkhoffAverage_id_bochnerFinTwoObs :
    ¬ ∀ᵐ x ∂uniformFinTwoMeasure,
        Tendsto (fun N ↦ weightedBirkhoffAverage expBumpWeight (id : Fin 2 → Fin 2)
          bochnerFinTwoObs N x) atTop (𝓝 (∫ y, bochnerFinTwoObs y ∂uniformFinTwoMeasure)) := by
  intro hae
  have h0_conv : Tendsto (fun N ↦ weightedBirkhoffAverage expBumpWeight (id : Fin 2 → Fin 2)
      bochnerFinTwoObs N 0) atTop (𝓝 (∫ y, bochnerFinTwoObs y ∂uniformFinTwoMeasure)) := by
    by_contra hnot
    have hsub : ({(0 : Fin 2)} : Set (Fin 2)) ⊆
        {x : Fin 2 | ¬ Tendsto (fun N ↦ weightedBirkhoffAverage expBumpWeight
          (id : Fin 2 → Fin 2) bochnerFinTwoObs N x) atTop
          (𝓝 (∫ y, bochnerFinTwoObs y ∂uniformFinTwoMeasure))} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hnot
    have hle := measure_mono hsub (μ := uniformFinTwoMeasure)
    rw [ae_iff.mp hae, uniformFinTwoMeasure_singleton, nonpos_iff_eq_zero] at hle
    exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hle
  have heq : bochnerFinTwoObs 0 = ∫ y, bochnerFinTwoObs y ∂uniformFinTwoMeasure :=
    tendsto_nhds_unique (tendsto_weightedBirkhoffAverage_id_bochnerFinTwoObs 0) h0_conv
  rw [integral_bochnerFinTwoObs_uniformFinTwoMeasure, bochnerFinTwoObs_zero] at heq
  have hcoord : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
      (WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)).ofLp 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  norm_num at hcoord

/-- Negative smooth-bump witness: the constant unit weight `fun _ ↦ 1` is $C^\infty$, nonnegative,
and integrates to `1` on `[0, 1]`, yet fails `PaperLib.Dynamics.IsSmoothBumpWeight` because it
does not vanish at the endpoints. -/
theorem not_isSmoothBumpWeight_const_one : ¬ IsSmoothBumpWeight (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro hw
  have h0 : (1 : ℝ) = 0 := hw.zero_eq
  norm_num at h0

end Witnesses

end PaperLib.Dynamics
