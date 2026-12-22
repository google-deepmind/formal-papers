module

public import PaperLib.Dynamics.IteratedFunctionSystem.Nonautonomous.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Bowen's Dimension Formula for Non-Autonomous Conformal Iterated Function Systems

This module establishes thermodynamic properties of extended-real lower topological pressure,
proves Rempe-Gillen and Urbański's Bowen formula for the Hausdorff dimension of the limit set of a
non-autonomous conformal iterated function system (`Dynamics.IsNonautonomousCIFS`) under
subexponential alphabet growth (`Dynamics.HasSubexponentialGrowth`), and constructs concrete
`[Nontrivial]` witnesses demonstrating both non-vacuity and sharpness of the Open Set Condition:

1. **Lower topological pressure and Bowen dimension**:
   strict positivity of partition sums, quantitative strict decrease
   `nonautoLowerPressure Ω I Φ t₂ + ((t₂ - t₁) * log (1 / s)) ≤ nonautoLowerPressure Ω I Φ t₁`,
   `nonautoLowerPressure Ω I Φ 2 ≤ 0`, negativity for `t > 2`, and `0 ≤ nonautoBowenDim Ω I Φ ≤ 2`.
2. **Upper bound (`Dynamics.dimH_nonautoLimitSet_le`)**: covering `nonautoLimitSet Ω I Φ` by
   level-`n` cylinder images `F_w '' Ω` along negative-pressure levels proves
   `dimH (nonautoLimitSet Ω I Φ) ≤ ENNReal.ofReal (nonautoBowenDim Ω I Φ)`.
3. **Convex-cone bounded multiplicity and weak-* Gibbs measure (`Dynamics.le_dimH_nonautoLimitSet`,
   `Dynamics.dimH_nonautoLimitSet_eq`)**: convex-cone ball containment inside `Ω ∩ Metric.ball z δ`
   bounds level-`n` ball overlaps uniformly by `M₀`, Prokhorov compactness on
   `ProbabilityMeasure (∀ n: ℕ, Fin (I n).card)` produces a weak-* Gibbs cluster measure, and the
   pointwise mass distribution principle gives Bowen's dimension formula.
4. **Concrete `[Nontrivial]` witnesses**: planar
   middle-third Cantor branches `{z / 3, z / 3 + 2 / 3}` on `Metric.ball (1 / 2: ℂ) 1` with
   Hausdorff dimension `log 2 / log 3`, and coinciding branches `{z / 3, z / 3}` on
   `Metric.ball (0: ℂ) 1` showing Bowen's formula fails when the Open Set Condition is dropped.

## Main declarations

- `Dynamics.IsNonautonomousCIFS.nonautoPartitionSum_pos`,
  `Dynamics.IsNonautonomousCIFS.nonautoLowerPressure_add_le`, `nonautoLowerPressure_anti`,
  `nonautoLowerPressure_two_le_zero`, `nonautoLowerPressure_lt_zero_of_two_lt`,
  `nonautoBowenDim_nonneg`, `nonautoBowenDim_le_two`, `nonautoBowenDim_mem_Icc`.
- `Dynamics.dimH_nonautoLimitSet_le`, `Dynamics.IsNonautonomousCIFS.exists_card_inter_ball_le`,
  `Dynamics.le_dimH_nonautoLimitSet`, `Dynamics.dimH_nonautoLimitSet_eq`.
- `Dynamics.cantorComplexDomain`, `Dynamics.cantorComplexMap`,
  `Dynamics.isNonautonomousCIFS_cantorComplexMap`, `Dynamics.exists_isNonautonomousCIFS`,
  `Dynamics.nonautoLowerPressure_cantorComplexMap`, `Dynamics.nonautoBowenDim_cantorComplexMap`,
  `Dynamics.dimH_nonautoLimitSet_cantorComplexMap`, `Dynamics.duplicateCantorMap`,
  `Dynamics.not_isNonautonomousCIFS_duplicateCantorMap`, `Dynamics.exists_not_isNonautonomousCIFS`,
  `Dynamics.nonautoBowenDim_duplicateCantorMap`, `Dynamics.dimH_nonautoLimitSet_duplicateCantorMap`,
  `Dynamics.dimH_nonautoLimitSet_ne_ofReal_nonautoBowenDim_duplicateCantorMap`.

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### 1. Lower Topological Pressure Slope and Bowen Dimension Bounds -/

section Pressure

variable {ι : Type*}

/-- At `t = 0`, `nonautoPartitionSum Ω I Φ 0 n = (nonautoWords I n).card`. -/
@[simp]
theorem nonautoPartitionSum_zero_exponent (Ω : Set ℂ) (I : ℕ → Finset ι) (Φ : ℕ → ι → ℂ → ℂ)
    (n : ℕ) : nonautoPartitionSum Ω I Φ 0 n = ((nonautoWords I n).card : ℝ) := by
  simp [nonautoPartitionSum_def]

private noncomputable def erealAddConstOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := x + (c : EReal)
  invFun x := x + -(c : EReal)
  left_inv x := by
    cases x using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => dsimp only; rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  right_inv x := by
    cases x using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => dsimp only; rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  map_rel_iff' {x y} := by
    cases x using EReal.rec with
    | bot => simp
    | top => cases y using EReal.rec <;> simp
    | coe a =>
      cases y using EReal.rec with
      | bot => simp
      | top => simp
      | coe b =>
        change (a : EReal) + (c : EReal) ≤ (b : EReal) + (c : EReal) ↔ (a : EReal) ≤ (b : EReal)
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        exact add_le_add_iff_right c

namespace IsNonautonomousCIFS

variable {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}

/-- Strict positivity `0 < nonautoPartitionSum Ω I Φ t n` when each `I k` is nonempty. -/
theorem nonautoPartitionSum_pos (h : IsNonautonomousCIFS Ω I Φ) (hne : ∀ n, (I n).Nonempty)
    (t : ℝ) (n : ℕ) : 0 < nonautoPartitionSum Ω I Φ t n := by
  rw [nonautoPartitionSum_def]
  exact Finset.sum_pos (fun w hw ↦ Real.rpow_pos_of_pos (h.nonautoSupDerivNorm_pos hw) t)
    (nonautoWords_nonempty fun k ↦ hne k)

/-- Nonnegativity `0 ≤ nonautoLowerPressure Ω I Φ 0` when each `I n` is nonempty. -/
theorem zero_le_nonautoLowerPressure_zero (h : IsNonautonomousCIFS Ω I Φ)
    (hne : ∀ n, (I n).Nonempty) : 0 ≤ nonautoLowerPressure Ω I Φ 0 := by
  refine coe_le_nonautoLowerPressure_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
  exact div_nonneg (Real.log_nonneg (by
    have hpos := h.nonautoPartitionSum_pos hne 0 (n + 1)
    rw [nonautoPartitionSum_zero_exponent] at hpos ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos))) (by positivity)

/-- **Quantitative strict slope of lower topological pressure**: for `t₁ ≤ t₂` and any uniform
contraction constant `s ∈ (0, 1)` of `(Ω, I, Φ)` with `∀ n, (I n).Nonempty`,
`nonautoLowerPressure Ω I Φ t₂ + ((t₂ - t₁) * log (1 / s)) ≤ nonautoLowerPressure Ω I Φ t₁`. -/
theorem nonautoLowerPressure_add_le (h : IsNonautonomousCIFS Ω I Φ) (hne : ∀ n, (I n).Nonempty)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ k, ∀ i ∈ I k, ∀ z ∈ Ω, ‖deriv (Φ k i) z‖ ≤ s)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    nonautoLowerPressure Ω I Φ t₂ + (((t₂ - t₁) * Real.log (1 / s) : ℝ) : EReal) ≤
      nonautoLowerPressure Ω I Φ t₁ := by
  let c : ℝ := (t₂ - t₁) * Real.log (1 / s)
  have hpt : ∀ n : ℕ,
      Real.log (nonautoPartitionSum Ω I Φ t₂ (n + 1)) / ((n + 1 : ℕ) : ℝ) + c ≤
        Real.log (nonautoPartitionSum Ω I Φ t₁ (n + 1)) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    have hZ_le : nonautoPartitionSum Ω I Φ t₂ (n + 1) ≤
        (s ^ (n + 1)) ^ (t₂ - t₁) * nonautoPartitionSum Ω I Φ t₁ (n + 1) := by
      rw [nonautoPartitionSum_def, nonautoPartitionSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hw_pos : 0 < nonautoSupDerivNorm Ω Φ w := h.nonautoSupDerivNorm_pos hw
      calc nonautoSupDerivNorm Ω Φ w ^ t₂
          = nonautoSupDerivNorm Ω Φ w ^ (t₂ - t₁) * nonautoSupDerivNorm Ω Φ w ^ t₁ := by
              rw [← Real.rpow_add hw_pos, sub_add_cancel]
        _ ≤ (s ^ (n + 1)) ^ (t₂ - t₁) * nonautoSupDerivNorm Ω Φ w ^ t₁ :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hw_pos.le
                (h.nonautoSupDerivNorm_le_pow hs.1.le hcontr hw) (sub_nonneg.mpr ht))
              (Real.rpow_pos_of_pos hw_pos t₁).le
    have hZ₁_pos : 0 < nonautoPartitionSum Ω I Φ t₁ (n + 1) :=
      h.nonautoPartitionSum_pos hne t₁ (n + 1)
    have hZ₂_pos : 0 < nonautoPartitionSum Ω I Φ t₂ (n + 1) :=
      h.nonautoPartitionSum_pos hne t₂ (n + 1)
    have hspow_pos : 0 < (s ^ (n + 1)) ^ (t₂ - t₁) :=
      Real.rpow_pos_of_pos (pow_pos hs.1 (n + 1)) _
    have hlog_le := Real.log_le_log hZ₂_pos hZ_le
    rw [Real.log_mul hspow_pos.ne' hZ₁_pos.ne', Real.log_rpow (pow_pos hs.1 (n + 1)),
      Real.log_pow] at hlog_le
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hlog_le hn1_pos.le
    rw [add_div, mul_comm (t₂ - t₁), mul_assoc, mul_div_cancel_left₀ _ hn1_pos.ne'] at hdiv
    have hlog_inv : Real.log (1 / s) = -Real.log s := by rw [one_div, Real.log_inv]
    dsimp only [c]
    rw [hlog_inv]
    linarith
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  cases y using EReal.rec with
  | bot => exact bot_le
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    have hy' : ((r - c : ℝ) : EReal) < nonautoLowerPressure Ω I Φ t₂ := by
      have hiso := (erealAddConstOrderIso c).symm.strictMono hy
      have hlhs : (erealAddConstOrderIso c).symm (r : EReal) = ((r - c : ℝ) : EReal) := by
        change (r : EReal) + -(c : EReal) = ((r - c : ℝ) : EReal)
        rw [← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
      have hrhs : (erealAddConstOrderIso c).symm
          (nonautoLowerPressure Ω I Φ t₂ + (c : EReal)) = nonautoLowerPressure Ω I Φ t₂ :=
        (erealAddConstOrderIso c).left_inv _
      rwa [hlhs, hrhs] at hiso
    rw [nonautoLowerPressure_def] at hy'
    have hev := Filter.eventually_lt_of_lt_liminf hy'
    exact coe_le_nonautoLowerPressure_of_eventually_le (hev.mono fun n hn ↦ by
      have hlt : r - c <
          Real.log (nonautoPartitionSum Ω I Φ t₂ (n + 1)) / ((n + 1 : ℕ) : ℝ) :=
        EReal.coe_lt_coe_iff.mp hn
      linarith [hpt n])

/-- Antitonicity of `Dynamics.nonautoLowerPressure` on `ℝ`. -/
theorem nonautoLowerPressure_anti (h : IsNonautonomousCIFS Ω I Φ) (hne : ∀ n, (I n).Nonempty) :
    Antitone (nonautoLowerPressure Ω I Φ) := by
  intro t₁ t₂ ht
  obtain ⟨s, hs, hcontr⟩ := h.exists_contraction
  have hc_nonneg : (0 : ℝ) ≤ (t₂ - t₁) * Real.log (1 / s) :=
    mul_nonneg (sub_nonneg.mpr ht)
      (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hs.1).mpr hs.2.le))
  calc nonautoLowerPressure Ω I Φ t₂
      = nonautoLowerPressure Ω I Φ t₂ + ((0 : ℝ) : EReal) := by simp
    _ ≤ nonautoLowerPressure Ω I Φ t₂ + (((t₂ - t₁) * Real.log (1 / s) : ℝ) : EReal) := by
        gcongr
    _ ≤ nonautoLowerPressure Ω I Φ t₁ := h.nonautoLowerPressure_add_le hne hs hcontr ht

/-- At `t = 2`, the area packing inequality forces `nonautoLowerPressure Ω I Φ 2 ≤ 0`. -/
theorem nonautoLowerPressure_two_le_zero (h : IsNonautonomousCIFS Ω I Φ)
    (hne : ∀ n, (I n).Nonempty) : nonautoLowerPressure Ω I Φ 2 ≤ 0 := by
  obtain ⟨K, hK1, hK⟩ := h.exists_distortion
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (K ^ 2) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
    have htend' : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (K ^ 2) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    exact htend'.congr' (Filter.Eventually.of_forall fun _ ↦ by push_cast; rfl)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  cases y using EReal.rec with
  | bot => exact False.elim (not_lt_bot hy)
  | top => exact le_top
  | coe ε =>
    have hε : 0 < ε := EReal.coe_pos.mp hy
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ((Real.log (nonautoPartitionSum Ω I Φ 2 (n + 1)) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤
          (ε : EReal) := by
      filter_upwards [(Metric.tendsto_atTop.mp htend) ε hε |> fun ⟨N, hN⟩ ↦
        Filter.eventually_ge_atTop N |> Filter.Eventually.mono <| hN] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
        (Real.log_nonneg (by nlinarith)) (by positivity))] at hn
      exact EReal.coe_le_coe_iff.mpr <| (div_le_div_of_nonneg_right
        (Real.log_le_log (h.nonautoPartitionSum_pos hne 2 _)
          (h.nonautoPartitionSum_two_le hK1 hK (n + 1))) (by positivity)).trans hn.le
    rw [nonautoLowerPressure_def]
    exact Filter.liminf_le_of_frequently_le' hev.frequently

/-- Strict negativity `nonautoLowerPressure Ω I Φ t < 0` for every `t > 2`. -/
theorem nonautoLowerPressure_lt_zero_of_two_lt (h : IsNonautonomousCIFS Ω I Φ)
    (hne : ∀ n, (I n).Nonempty) {t : ℝ} (ht : 2 < t) :
    nonautoLowerPressure Ω I Φ t < 0 := by
  obtain ⟨s, hs, hcontr⟩ := h.exists_contraction
  let δ : ℝ := (t - 2) * Real.log (1 / s)
  have hδ_pos : 0 < δ :=
    mul_pos (sub_pos.mpr ht)
      (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hs.1).mpr hs.2))
  have hle : nonautoLowerPressure Ω I Φ t + (δ : EReal) ≤ 0 :=
    (h.nonautoLowerPressure_add_le hne hs hcontr ht.le).trans
      (h.nonautoLowerPressure_two_le_zero hne)
  have hle' : nonautoLowerPressure Ω I Φ t ≤ ((-δ : ℝ) : EReal) := by
    have hm := (erealAddConstOrderIso δ).symm.monotone hle
    have hlhs : (erealAddConstOrderIso δ).symm (nonautoLowerPressure Ω I Φ t + (δ : EReal)) =
        nonautoLowerPressure Ω I Φ t := (erealAddConstOrderIso δ).left_inv _
    have hrhs : (erealAddConstOrderIso δ).symm (0 : EReal) = ((-δ : ℝ) : EReal) := by
      change ((0 : ℝ) : EReal) + -(δ : EReal) = ((-δ : ℝ) : EReal)
      rw [← EReal.coe_neg, ← EReal.coe_add, zero_add]
    rwa [hlhs, hrhs] at hm
  exact hle'.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- Nonnegativity `0 ≤ nonautoBowenDim Ω I Φ`. -/
theorem nonautoBowenDim_nonneg (h : IsNonautonomousCIFS Ω I Φ) (hne : ∀ n, (I n).Nonempty) :
    0 ≤ nonautoBowenDim Ω I Φ := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ nonautoLowerPressure Ω I Φ t < 0}
  rw [nonautoBowenDim_def]
  exact le_csInf (s := S)
    ⟨3, by norm_num, h.nonautoLowerPressure_lt_zero_of_two_lt hne (by norm_num)⟩ fun _ ht ↦ ht.1

/-- Planar dimension bound `nonautoBowenDim Ω I Φ ≤ 2`. -/
theorem nonautoBowenDim_le_two (h : IsNonautonomousCIFS Ω I Φ) (hne : ∀ n, (I n).Nonempty) :
    nonautoBowenDim Ω I Φ ≤ 2 := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ nonautoLowerPressure Ω I Φ t < 0}
  rw [nonautoBowenDim_def]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hmem : 2 + ε / 2 ∈ S :=
    ⟨by linarith, h.nonautoLowerPressure_lt_zero_of_two_lt hne (by linarith)⟩
  linarith [csInf_le (⟨0, fun _ ht ↦ ht.1⟩ : BddBelow S) hmem]

/-- Interval membership `nonautoBowenDim Ω I Φ ∈ Set.Icc 0 2`. -/
theorem nonautoBowenDim_mem_Icc (h : IsNonautonomousCIFS Ω I Φ) (hne : ∀ n, (I n).Nonempty) :
    nonautoBowenDim Ω I Φ ∈ Set.Icc 0 2 :=
  ⟨h.nonautoBowenDim_nonneg hne, h.nonautoBowenDim_le_two hne⟩

/-- Above `nonautoBowenDim Ω I Φ`, the lower pressure is strictly negative. -/
theorem nonautoLowerPressure_lt_zero_of_nonautoBowenDim_lt (h : IsNonautonomousCIFS Ω I Φ)
    (hne : ∀ n, (I n).Nonempty) {t : ℝ} (ht : nonautoBowenDim Ω I Φ < t) :
    nonautoLowerPressure Ω I Φ t < 0 := by
  let S : Set ℝ := {u : ℝ | 0 ≤ u ∧ nonautoLowerPressure Ω I Φ u < 0}
  rw [nonautoBowenDim_def] at ht
  obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := exists_lt_of_csInf_lt (s := S)
    ⟨3, by norm_num, h.nonautoLowerPressure_lt_zero_of_two_lt hne (by norm_num)⟩ ht
  exact (h.nonautoLowerPressure_anti hne ht₀_lt.le).trans_lt ht₀_mem.2

/-- For `0 ≤ t < nonautoBowenDim Ω I Φ`, `0 ≤ nonautoLowerPressure Ω I Φ t`. -/
theorem zero_le_nonautoLowerPressure_of_lt_nonautoBowenDim {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < nonautoBowenDim Ω I Φ) : 0 ≤ nonautoLowerPressure Ω I Φ t := by
  let S : Set ℝ := {u : ℝ | 0 ≤ u ∧ nonautoLowerPressure Ω I Φ u < 0}
  by_contra hlt; push Not at hlt; rw [nonautoBowenDim_def] at ht
  exact ht.not_ge (csInf_le (⟨0, fun _ hu ↦ hu.1⟩ : BddBelow S) ⟨ht0, hlt⟩)

/-- Strict positivity `0 < nonautoLowerPressure Ω I Φ t'` for every `0 ≤ t' < nonautoBowenDim`. -/
theorem pos_nonautoLowerPressure_of_lt_nonautoBowenDim (h : IsNonautonomousCIFS Ω I Φ)
    (hne : ∀ n, (I n).Nonempty) {t' : ℝ} (ht'0 : 0 ≤ t') (ht' : t' < nonautoBowenDim Ω I Φ) :
    0 < nonautoLowerPressure Ω I Φ t' := by
  obtain ⟨s, hs, hcontr⟩ := h.exists_contraction
  let t₀ : ℝ := (t' + nonautoBowenDim Ω I Φ) / 2
  have ht₀_eq : t₀ = (t' + nonautoBowenDim Ω I Φ) / 2 := rfl
  have ht₀_ge : 0 ≤ nonautoLowerPressure Ω I Φ t₀ :=
    zero_le_nonautoLowerPressure_of_lt_nonautoBowenDim (by linarith) (by linarith)
  let c : ℝ := (t₀ - t') * Real.log (1 / s)
  have hc_pos : 0 < c :=
    mul_pos (by linarith) (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hs.1).mpr hs.2))
  exact (EReal.coe_pos.mpr hc_pos).trans_le <|
    ((by simp : (c : EReal) = 0 + (c : EReal)).le.trans
      ((erealAddConstOrderIso c).monotone ht₀_ge)).trans
      (h.nonautoLowerPressure_add_le hne hs hcontr (by linarith))

/-- For `0 ≤ t' < nonautoBowenDim Ω I Φ`, there exists `N₀ ≥ 1` such that
`1 ≤ nonautoPartitionSum Ω I Φ t' n` for all `n ≥ N₀`. -/
theorem exists_one_le_nonautoPartitionSum_of_lt_nonautoBowenDim (h : IsNonautonomousCIFS Ω I Φ)
    (hne : ∀ n, (I n).Nonempty) {t' : ℝ} (ht'0 : 0 ≤ t') (ht' : t' < nonautoBowenDim Ω I Φ) :
    ∃ N₀ ≥ 1, ∀ n ≥ N₀, 1 ≤ nonautoPartitionSum Ω I Φ t' n := by
  have hpos := h.pos_nonautoLowerPressure_of_lt_nonautoBowenDim hne ht'0 ht'
  rw [nonautoLowerPressure_def] at hpos
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hpos)
  refine ⟨M + 1, Nat.le_add_left 1 M, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
  have hlt : 0 < Real.log (nonautoPartitionSum Ω I Φ t' (m + 1)) / ((m + 1 : ℕ) : ℝ) :=
    EReal.coe_pos.mp (hM m (by omega))
  have hlog_pos : 0 < Real.log (nonautoPartitionSum Ω I Φ t' (m + 1)) :=
    (div_pos_iff_of_pos_right (by positivity)).mp hlt
  by_contra hlt1
  push Not at hlt1
  exact hlog_pos.not_ge
    (Real.log_nonpos (h.nonautoPartitionSum_pos hne t' (m + 1)).le hlt1.le)

end IsNonautonomousCIFS

end Pressure

/-! ### 2. Hausdorff Dimension Upper Bound -/

section UpperBound

variable {ι : Type*}

/-- **Upper bound in Bowen's formula**: for any non-autonomous CIFS `(Ω, I, Φ)` with nonempty level
alphabets, `dimH (nonautoLimitSet Ω I Φ) ≤ ENNReal.ofReal (nonautoBowenDim Ω I Φ)`. -/
theorem dimH_nonautoLimitSet_le {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}
    (hCIFS : IsNonautonomousCIFS Ω I Φ) (hne : ∀ n, (I n).Nonempty) :
    dimH (nonautoLimitSet Ω I Φ) ≤ ENNReal.ofReal (nonautoBowenDim Ω I Φ) := by
  obtain ⟨s, hs, hcontr⟩ := hCIFS.exists_contraction
  have hsB_nn : 0 ≤ nonautoBowenDim Ω I Φ := hCIFS.nonautoBowenDim_nonneg hne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let t' : ℝ := nonautoBowenDim Ω I Φ + (ε : ℝ)
  have ht'_gt : nonautoBowenDim Ω I Φ < t' := lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
  have ht'_nn : 0 ≤ t' := hsB_nn.trans ht'_gt.le
  have hP_neg : nonautoLowerPressure Ω I Φ t' < 0 :=
    hCIFS.nonautoLowerPressure_lt_zero_of_nonautoBowenDim_lt hne ht'_gt
  have hex_c : ∃ c > (0 : ℝ), nonautoLowerPressure Ω I Φ t' < ((-c : ℝ) : EReal) := by
    cases hp : nonautoLowerPressure Ω I Φ t' using EReal.rec with
    | bot => exact ⟨1, one_pos, EReal.bot_lt_coe _⟩
    | top => rw [hp] at hP_neg; exact False.elim (not_top_lt hP_neg)
    | coe v =>
      rw [hp] at hP_neg
      have hv : v < 0 := EReal.coe_neg'.mp hP_neg
      exact ⟨-v / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨c, hc_pos, hc_lt⟩ := hex_c
  rw [nonautoLowerPressure_def] at hc_lt
  have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hc_lt
  let rSeq : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (s ^ (n + 1) * Metric.diam Ω)
  have hr_tend : Filter.Tendsto rSeq Filter.atTop (𝓝 0) := by
    have hreal : Filter.Tendsto (fun n : ℕ ↦ s ^ (n + 1) * Metric.diam Ω) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).comp
        (Filter.tendsto_add_atTop_nat 1)).mul_const (Metric.diam Ω)
    exact ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp hreal)
  let piece : ∀ n : ℕ, ↥(nonautoWords I (n + 1)) → Set ℂ := fun _ w ↦ nonautoComp Φ w.val '' Ω
  have hediam : ∀ᶠ n in Filter.atTop, ∀ w : ↥(nonautoWords I (n + 1)),
      Metric.ediam (piece n w) ≤ rSeq n :=
    Filter.Eventually.of_forall fun _ w ↦
      (hCIFS.ediam_image_nonautoComp_le w.property).trans <| ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_right (hCIFS.nonautoSupDerivNorm_le_pow hs.1.le hcontr w.property)
          Metric.diam_nonneg
  have hcov : ∀ᶠ n in Filter.atTop,
      nonautoLimitSet Ω I Φ ⊆ ⋃ w : ↥(nonautoWords I (n + 1)), piece n w :=
    Filter.Eventually.of_forall fun n _ hz ↦ by
      obtain ⟨w, hw, hzw⟩ := (mem_nonautoLimitSet_iff.mp hz) n
      exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hzw⟩
  have hH_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum t' (nonautoLimitSet Ω I Φ)
    rSeq hr_tend piece hediam hcov
  have hH_zero : μH[t'] (nonautoLimitSet Ω I Φ) = 0 := by
    refine nonpos_iff_eq_zero.mp (hH_le.trans <| ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_)
    rw [zero_add]
    have h1 : Filter.Tendsto (fun n : ℕ ↦ -c * ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ (Metric.diam Ω) ^ t' * Real.exp (-c * ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (𝓝 0) :=
      mul_zero ((Metric.diam Ω) ^ t') ▸ (Real.tendsto_exp_atBot.comp h1).const_mul _
    have hexp_tend : Filter.Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal ((Metric.diam Ω) ^ t' * Real.exp (-c * ((n + 1 : ℕ) : ℝ))))
        Filter.atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp h2)
    have hev_δ := hexp_tend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hδ))
    refine Filter.liminf_le_of_frequently_le'
      ((hfreq.and_eventually hev_δ).mono fun n ⟨hn_l, hn_δ⟩ ↦ ?_)
    have hZ_lt : nonautoPartitionSum Ω I Φ t' (n + 1) ≤ Real.exp (-c * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_log (hCIFS.nonautoPartitionSum_pos hne t' (n + 1))]
      exact Real.exp_le_exp.mpr ((div_lt_iff₀ (by positivity)).mp (EReal.coe_lt_coe_iff.mp hn_l)).le
    have hsum_le : (∑ w : ↥(nonautoWords I (n + 1)), Metric.ediam (piece n w) ^ t') ≤
        ENNReal.ofReal ((Metric.diam Ω) ^ t' * nonautoPartitionSum Ω I Φ t' (n + 1)) := by
      calc ∑ w : ↥(nonautoWords I (n + 1)), Metric.ediam (piece n w) ^ t'
          ≤ ∑ w : ↥(nonautoWords I (n + 1)),
              ENNReal.ofReal (nonautoSupDerivNorm Ω Φ w.val * Metric.diam Ω) ^ t' :=
            Finset.sum_le_sum fun w _ ↦
              ENNReal.rpow_le_rpow (hCIFS.ediam_image_nonautoComp_le w.property) ht'_nn
        _ = ∑ w ∈ nonautoWords I (n + 1),
              ENNReal.ofReal ((Metric.diam Ω) ^ t' * nonautoSupDerivNorm Ω Φ w ^ t') := by
            rw [Finset.sum_coe_sort (nonautoWords I (n + 1))
              (fun w ↦ ENNReal.ofReal (nonautoSupDerivNorm Ω Φ w * Metric.diam Ω) ^ t')]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            rw [ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hw) (Metric.diam_nonneg (s := Ω)))
              ht'_nn, Real.mul_rpow (hCIFS.nonautoSupDerivNorm_nonneg hw) Metric.diam_nonneg,
              mul_comm]
        _ = ENNReal.ofReal ((Metric.diam Ω) ^ t' * nonautoPartitionSum Ω I Φ t' (n + 1)) := by
            rw [nonautoPartitionSum_def, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun w hw ↦
              mul_nonneg (Real.rpow_nonneg Metric.diam_nonneg t')
                (Real.rpow_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hw) t')]
    exact hsum_le.trans <| (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hZ_lt (Real.rpow_nonneg Metric.diam_nonneg t'))).trans hn_δ.le
  have hdim_le : dimH (nonautoLimitSet Ω I Φ) ≤ ENNReal.ofReal t' := by
    rw [ENNReal.ofReal]; refine dimH_le_of_hausdorffMeasure_ne_top (d := Real.toNNReal t') ?_
    rw [Real.coe_toNNReal t' ht'_nn, hH_zero]; exact ENNReal.zero_ne_top
  exact hdim_le.trans_eq <| by
    rw [ENNReal.ofReal_add hsB_nn ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end UpperBound

/-! ### 3. Convex-Cone Multiplicity, Gibbs Measure, and Bowen's Formula -/

section LowerBound

variable {ι : Type*}

private lemma convex_cone_ball_subset {Ω : Set ℂ} (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) {ρ₀ : ℝ}
    (hρ₀_le : ρ₀ ≤ Metric.diam Ω) (hball₀ : Metric.ball z₀ ρ₀ ⊆ Ω)
    {z : ℂ} (hz : z ∈ Ω) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Metric.diam Ω)
    (hD_pos : 0 < Metric.diam Ω) :
    let θ : ℝ := δ / (2 * Metric.diam Ω)
    Metric.ball ((1 - θ) • z + θ • z₀) (θ * ρ₀) ⊆ Ω ∩ Metric.ball z δ := by
  intro θ w hw
  have hθ_eq : θ = δ / (2 * Metric.diam Ω) := rfl
  have hθ_pos : 0 < θ := div_pos hδ_pos (mul_pos two_pos hD_pos)
  have hθ_le_half : θ ≤ 1 / 2 := by
    rw [hθ_eq, div_le_div_iff₀ (mul_pos two_pos hD_pos) two_pos]
    linarith
  have hw_norm : ‖w - ((1 - θ) • z + θ • z₀)‖ < θ * ρ₀ := by
    rwa [Metric.mem_ball, dist_eq_norm] at hw
  refine ⟨?_, ?_⟩
  · let w' : ℂ := z₀ + θ⁻¹ • (w - ((1 - θ) • z + θ • z₀))
    have hw'_ball : w' ∈ Metric.ball z₀ ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [w', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le)]
      exact (inv_mul_lt_iff₀ hθ_pos).mpr hw_norm
    have hcomb : (1 - θ) • z + θ • w' = w := by
      simp only [w', smul_add, smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]; abel
    rw [← hcomb]
    exact hconv hz (hball₀ hw'_ball) (by linarith) hθ_pos.le (by ring)
  · rw [Metric.mem_ball, dist_eq_norm]
    have hzz₀ : ‖z₀ - z‖ ≤ Metric.diam Ω :=
      dist_eq_norm z₀ z ▸ Metric.dist_le_diam_of_mem hbdd hz₀ hz
    rw [show w - z = (w - ((1 - θ) • z + θ • z₀)) + θ • (z₀ - z) by
      simp only [sub_smul, one_smul, smul_sub]; abel]
    calc ‖(w - ((1 - θ) • z + θ • z₀)) + θ • (z₀ - z)‖
        ≤ ‖w - ((1 - θ) • z + θ • z₀)‖ + ‖θ • (z₀ - z)‖ := norm_add_le _ _
      _ < θ * ρ₀ + θ * ‖z₀ - z‖ := by rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]; linarith
      _ ≤ θ * Metric.diam Ω + θ * Metric.diam Ω := by gcongr
      _ = δ := by rw [hθ_eq]; field_simp; ring

/-- **Convex-cone bounded multiplicity**: there exists `M₀ : ℕ` depending only on `(Ω, I, Φ)` such
that for every `x : ℂ`, every `r > 0`, every generation `n : ℕ`, and every `A ⊆ nonautoWords I n`
whose words `u` satisfy `r ≤ nonautoSupDerivNorm Ω Φ u * diam Ω` and
`(nonautoComp Φ u '' Ω ∩ Metric.ball x r).Nonempty`, one has `A.card ≤ M₀`. -/
theorem IsNonautonomousCIFS.exists_card_inter_ball_le {Ω : Set ℂ} {I : ℕ → Finset ι}
    {Φ : ℕ → ι → ℂ → ℂ} (hCIFS : IsNonautonomousCIFS Ω I Φ) :
    ∃ M₀ : ℕ, ∀ (x : ℂ) {r : ℝ}, 0 < r → ∀ (n : ℕ) (A : Finset (Fin n → ι)),
      A ⊆ nonautoWords I n →
      (∀ u ∈ A, r ≤ nonautoSupDerivNorm Ω Φ u * Metric.diam Ω ∧
        (nonautoComp Φ u '' Ω ∩ Metric.ball x r).Nonempty) → A.card ≤ M₀ := by
  classical
  obtain ⟨K, hK1, hK⟩ := hCIFS.exists_distortion
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hD_pos : 0 < Metric.diam Ω := hCIFS.diam_pos
  obtain ⟨z₀, hz₀⟩ := hCIFS.nonempty
  obtain ⟨ρ₁, hρ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hCIFS.isOpen z₀ hz₀
  let ρ₀ : ℝ := min ρ₁ (Metric.diam Ω)
  have hρ₀_pos : 0 < ρ₀ := lt_min hρ₁_pos hD_pos
  have hρ₀_le : ρ₀ ≤ Metric.diam Ω := min_le_right _ _
  have hball₀ : Metric.ball z₀ ρ₀ ⊆ Ω :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (16 * K ^ 2 * (Metric.diam Ω) ^ 2 / ρ₀ ^ 2)
  refine ⟨M₀, fun x r hr_pos n A hA_sub hinter ↦ ?_⟩
  have hunit_pos : 0 < volume (Metric.ball (0 : ℂ) 1) :=
    Metric.measure_ball_pos volume (0 : ℂ) one_pos
  have hunit_top : volume (Metric.ball (0 : ℂ) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hex_ball : ∀ u : Fin n → ι, ∃ B : Set ℂ, u ∈ A → MeasurableSet B ∧ B ⊆ Ω ∧
      nonautoComp Φ u '' B ⊆ Metric.ball x (2 * r) ∧
      ENNReal.ofReal (K⁻¹ ^ 2 * (ρ₀ / (2 * Metric.diam Ω)) ^ 2 * r ^ 2) *
        volume (Metric.ball (0 : ℂ) 1) ≤ volume (nonautoComp Φ u '' B) := by
    intro u
    by_cases hu : u ∈ A
    · have hu_mem : u ∈ nonautoWords I n := hA_sub hu
      obtain ⟨hr_u, _, ⟨y_u, hy_u, rfl⟩, hzu_ball⟩ := hinter u hu
      have hnorm_pos : 0 < nonautoSupDerivNorm Ω Φ u := hCIFS.nonautoSupDerivNorm_pos hu_mem
      let δ_u : ℝ := r / nonautoSupDerivNorm Ω Φ u
      have hδ_pos : 0 < δ_u := div_pos hr_pos hnorm_pos
      have hδ_le : δ_u ≤ Metric.diam Ω :=
        (div_le_iff₀ hnorm_pos).mpr (mul_comm (nonautoSupDerivNorm Ω Φ u) _ ▸ hr_u)
      let θ_u : ℝ := δ_u / (2 * Metric.diam Ω)
      let B : Set ℂ := Metric.ball ((1 - θ_u) • y_u + θ_u • z₀) (θ_u * ρ₀)
      have hB_sub := convex_cone_ball_subset hCIFS.convex hCIFS.isBounded hz₀ hρ₀_le hball₀
        hy_u hδ_pos hδ_le hD_pos
      have hR_pos : 0 < θ_u * ρ₀ := mul_pos (div_pos hδ_pos (mul_pos two_pos hD_pos)) hρ₀_pos
      refine ⟨B, fun _ ↦ ⟨Metric.isOpen_ball.measurableSet, fun w hw ↦ (hB_sub hw).1, ?_, ?_⟩⟩
      · rintro _ ⟨w, hw, rfl⟩
        have hw_δ : ‖w - y_u‖ < δ_u := by simpa [Metric.mem_ball, dist_eq_norm] using (hB_sub hw).2
        have hFw : ‖nonautoComp Φ u w - nonautoComp Φ u y_u‖ < r :=
          (hCIFS.norm_nonautoComp_sub_le hu_mem (hB_sub hw).1 hy_u).trans_lt <|
            (mul_lt_mul_of_pos_left hw_δ hnorm_pos).trans_eq (mul_div_cancel₀ r hnorm_pos.ne')
        rw [Metric.mem_ball, dist_eq_norm] at hzu_ball ⊢
        calc ‖nonautoComp Φ u w - x‖
            = ‖(nonautoComp Φ u w - nonautoComp Φ u y_u) + (nonautoComp Φ u y_u - x)‖ := by abel_nf
          _ ≤ ‖nonautoComp Φ u w - nonautoComp Φ u y_u‖ +
                ‖nonautoComp Φ u y_u - x‖ := norm_add_le _ _
          _ < r + r := add_lt_add hFw hzu_ball
          _ = 2 * r := (two_mul r).symm
      · have hjac := (hCIFS.mul_volume_le_volume_image_nonautoComp hK1 hK hu_mem
          Metric.isOpen_ball.measurableSet (fun w hw ↦ (hB_sub hw).1)).2
        have hvol_B : volume B =
            ENNReal.ofReal ((θ_u * ρ₀) ^ 2) * volume (Metric.ball (0 : ℂ) 1) := by
          simpa [B, Complex.finrank_real_complex] using
            volume.addHaar_ball ((1 - θ_u) • y_u + θ_u • z₀) hR_pos.le
        rw [hvol_B, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hjac
        refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le) hjac
        have h_eq : K⁻¹ ^ 2 * (ρ₀ / (2 * Metric.diam Ω)) ^ 2 * r ^ 2 =
            K⁻¹ ^ 2 * nonautoSupDerivNorm Ω Φ u ^ 2 * (θ_u * ρ₀) ^ 2 := by
          dsimp only [θ_u, δ_u]; field_simp
        exact h_eq.le
    · exact ⟨∅, fun h ↦ False.elim (hu h)⟩
  choose B hB using hex_ball
  have hdisj : (A : Set (Fin n → ι)).PairwiseDisjoint (fun u ↦ nonautoComp Φ u '' B u) :=
    fun u₁ hu₁ u₂ hu₂ hne ↦
      (hCIFS.pairwiseDisjoint_image_nonautoComp n (hA_sub hu₁) (hA_sub hu₂) hne).mono
        (Set.image_mono (hB u₁ hu₁).2.1) (Set.image_mono (hB u₂ hu₂).2.1)
  have hsum_vol : (A.card : ℝ≥0∞) *
      (ENNReal.ofReal (K⁻¹ ^ 2 * (ρ₀ / (2 * Metric.diam Ω)) ^ 2 * r ^ 2) *
        volume (Metric.ball (0 : ℂ) 1)) ≤
      ENNReal.ofReal ((2 * r) ^ 2) * volume (Metric.ball (0 : ℂ) 1) := by
    calc (A.card : ℝ≥0∞) *
          (ENNReal.ofReal (K⁻¹ ^ 2 * (ρ₀ / (2 * Metric.diam Ω)) ^ 2 * r ^ 2) *
            volume (Metric.ball (0 : ℂ) 1))
        = ∑ _u ∈ A, (ENNReal.ofReal (K⁻¹ ^ 2 * (ρ₀ / (2 * Metric.diam Ω)) ^ 2 * r ^ 2) *
            volume (Metric.ball (0 : ℂ) 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ A, volume (nonautoComp Φ u '' B u) :=
          Finset.sum_le_sum fun u hu ↦ (hB u hu).2.2.2
      _ = volume (⋃ u ∈ A, nonautoComp Φ u '' B u) :=
          (measure_biUnion_finset hdisj fun u hu ↦
            (hCIFS.mul_volume_le_volume_image_nonautoComp hK1 hK
              (hA_sub hu) (hB u hu).1 (hB u hu).2.1).1).symm
      _ ≤ volume (Metric.ball x (2 * r)) :=
          measure_mono (Set.iUnion₂_subset fun u hu ↦ (hB u hu).2.2.1)
      _ = ENNReal.ofReal ((2 * r) ^ 2) * volume (Metric.ball (0 : ℂ) 1) := by
          simpa [Complex.finrank_real_complex] using
            volume.addHaar_ball x (mul_pos two_pos hr_pos).le
  rw [← mul_assoc] at hsum_vol
  have hcancel_unit := (ENNReal.mul_le_mul_iff_left hunit_pos.ne' hunit_top).mp hsum_vol
  have hreal : (A.card : ℝ) * (K⁻¹ ^ 2 * (ρ₀ / (2 * Metric.diam Ω)) ^ 2 * r ^ 2) ≤ (2 * r) ^ 2 := by
    have hofReal : ENNReal.ofReal ((A.card : ℝ) *
        (K⁻¹ ^ 2 * (ρ₀ / (2 * Metric.diam Ω)) ^ 2 * r ^ 2)) ≤ ENNReal.ofReal ((2 * r) ^ 2) := by
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hofReal
  have hpos_coeff : 0 < K⁻¹ ^ 2 * (ρ₀ / (2 * Metric.diam Ω)) ^ 2 * r ^ 2 := by positivity
  have hcard_le : (A.card : ℝ) ≤ 16 * K ^ 2 * (Metric.diam Ω) ^ 2 / ρ₀ ^ 2 := by
    rw [← le_div_iff₀ hpos_coeff] at hreal
    refine hreal.trans_eq ?_
    field_simp
    ring
  exact_mod_cast hcard_le.trans hM₀

private lemma measure_clopen_le_of_clusterPt {Sym : Type*} [TopologicalSpace Sym]
    [MeasurableSpace Sym] [BorelSpace Sym]
    {PN : ℕ → ProbabilityMeasure Sym} {P : ProbabilityMeasure Sym}
    (hP : ClusterPt P (Filter.map PN Filter.atTop)) {E : Set Sym} (hE : IsClopen E)
    {B : ℝ} (hB_nn : 0 ≤ B) {N₁ : ℕ}
    (hbound : ∀ N ≥ N₁, ((PN N : Measure Sym) E) ≤ ENNReal.ofReal B) :
    ((P : Measure Sym) E) ≤ ENNReal.ofReal B := by
  let g : BoundedContinuousFunction Sym ℝ :=
    ⟨⟨E.indicator (1 : Sym → ℝ), hE.continuous_indicator continuous_const⟩, 1, fun x y ↦ by
      by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx, hy]⟩
  have hint : ∀ Q : ProbabilityMeasure Sym,
      ∫ x, g x ∂(Q : Measure Sym) = (Q : Measure Sym).real E :=
    fun Q ↦ MeasureTheory.integral_indicator_one hE.isOpen.measurableSet
  let L : Filter (ProbabilityMeasure Sym) := 𝓝 P ⊓ Filter.map PN Filter.atTop
  have _ : L.NeBot := hP
  have htend_int : Filter.Tendsto (fun Q : ProbabilityMeasure Sym ↦ (Q : Measure Sym).real E) L
      (𝓝 ((P : Measure Sym).real E)) := by
    have hid : Filter.Tendsto id L (𝓝 P) := tendsto_id.mono_left inf_le_left
    have ht0 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hid g
    rw [hint P] at ht0
    exact ht0.congr fun Q ↦ hint Q
  have hev_le : ∀ᶠ Q : ProbabilityMeasure Sym in L, (Q : Measure Sym).real E ≤ B :=
    Filter.mem_inf_of_right <| Filter.eventually_map.mpr <|
      (Filter.eventually_ge_atTop N₁).mono fun N hN ↦
        MeasureTheory.measureReal_def _ _ ▸ ENNReal.toReal_le_of_le_ofReal hB_nn (hbound N hN)
  have hreal_le : (P : Measure Sym).real E ≤ B := le_of_tendsto htend_int hev_le
  rw [MeasureTheory.measureReal_def] at hreal_le
  exact (ENNReal.ofReal_toReal (measure_ne_top (P : Measure Sym) E)) ▸
    ENNReal.ofReal_le_ofReal hreal_le

private lemma measure_finset_sum_apply {X α : Type*} [MeasurableSpace X] (s : Finset α)
    (μ : α → Measure X) (S : Set X) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert hat]

private lemma exists_gibbs_measure_ball_le {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}
    (hCIFS : IsNonautonomousCIFS Ω I Φ) (hGrowth : HasSubexponentialGrowth I)
    {t'' : ℝ} (ht''_pos : 0 < t'') (ht''_lt : t'' < nonautoBowenDim Ω I Φ) :
    ∃ (ν : Measure ℂ) (C : ℝ), ν (nonautoLimitSet Ω I Φ) ≠ 0 ∧ 0 < C ∧
      ∀ x : ℂ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ t'') := by
  classical
  let t' : ℝ := (t'' + nonautoBowenDim Ω I Φ) / 2
  have ht'_eq : t' = (t'' + nonautoBowenDim Ω I Φ) / 2 := rfl
  have ht'_pos : 0 < t' := by linarith
  have ht''_t' : t'' < t' := by linarith
  have ht'_sB : t' < nonautoBowenDim Ω I Φ := by linarith
  obtain ⟨K, hK1, hK⟩ := hCIFS.exists_distortion
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨s, hs, hcontr⟩ := hCIFS.exists_contraction
  obtain ⟨N₀, -, hZ_ge_one⟩ :=
    hCIFS.exists_one_le_nonautoPartitionSum_of_lt_nonautoBowenDim hGrowth.nonempty ht'_pos.le ht'_sB
  obtain ⟨M₀, hM₀⟩ := hCIFS.exists_card_inter_ball_le
  let e : ∀ n : ℕ, Fin (I n).card ≃ ↥(I n) := fun n ↦ (I n).equivFin.symm
  let Sym : Type := ∀ n : ℕ, Fin (I n).card
  have hcard_pos : ∀ n : ℕ, 0 < (I n).card := fun n ↦ (hGrowth.nonempty n).card_pos
  have _ : ∀ n : ℕ, Nonempty (Fin (I n).card) := fun n ↦ ⟨⟨0, hcard_pos n⟩⟩
  let σ₀ : Sym := fun n ↦ ⟨0, hcard_pos n⟩
  let cyl : ∀ n : ℕ, (Fin n → ι) → Set Sym :=
    fun n u ↦ {σ : Sym | ∀ k : Fin n, (e k (σ k)).val = u k}
  have hcyl_clopen : ∀ (n : ℕ) (u : Fin n → ι), IsClopen (cyl n u) := fun n u ↦ by
    have heq : cyl n u = ⋂ k : Fin n, (fun σ : Sym ↦ σ k) ⁻¹' {j | (e k j).val = u k} := by
      ext σ; simp [cyl]
    rw [heq]
    exact isClopen_iInter_of_finite fun k ↦
      (isClopen_discrete _).preimage (continuous_apply (A := fun n : ℕ ↦ Fin (I n).card) (k : ℕ))
  let extWord : ∀ N : ℕ, (Fin N → ι) → Sym := fun N w k ↦
    if hk : k < N then
      if hw : w ⟨k, hk⟩ ∈ I k then (e k).symm ⟨w ⟨k, hk⟩, hw⟩ else σ₀ k
    else σ₀ k
  have hext_mem_cyl : ∀ {n N : ℕ} (hnN : n ≤ N) {u : Fin n → ι} {w : Fin N → ι}
      (hw : w ∈ nonautoWords I N),
      extWord N w ∈ cyl n u ↔ (fun k : Fin n ↦ w (Fin.castLE hnN k)) = u := by
    intro n N hnN u w hw
    simp only [cyl, Set.mem_ofPred, funext_iff]
    refine forall_congr' fun k ↦ ?_
    have hkN : (k : ℕ) < N := k.isLt.trans_le hnN
    have hwk : w ⟨k, hkN⟩ ∈ I k := mem_nonautoWords.mp hw ⟨k, hkN⟩
    simp [extWord, hkN, hwk, Fin.castLE]
  let μN : ℕ → Measure Sym := fun N ↦
    ∑ w ∈ nonautoWords I N,
      ENNReal.ofReal (nonautoSupDerivNorm Ω Φ w ^ t' / nonautoPartitionSum Ω I Φ t' N) •
        Measure.dirac (extWord N w)
  have hprob_μN : ∀ N : ℕ, IsProbabilityMeasure (μN N) := fun N ↦ by
    constructor
    have hZ_pos : 0 < nonautoPartitionSum Ω I Φ t' N :=
      hCIFS.nonautoPartitionSum_pos hGrowth.nonempty t' N
    dsimp only [μN]
    rw [measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w hw ↦ div_nonneg
      (Real.rpow_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hw) t') hZ_pos.le),
      ← Finset.sum_div, ← nonautoPartitionSum_def, div_self hZ_pos.ne', ENNReal.ofReal_one]
  let PN : ℕ → ProbabilityMeasure Sym := fun N ↦ ⟨μN N, hprob_μN N⟩
  have hμN_cyl_le : ∀ {n : ℕ}, N₀ ≤ n → ∀ {u : Fin n → ι}, u ∈ nonautoWords I n →
      ∀ {N : ℕ}, n ≤ N →
      μN N (cyl n u) ≤ ENNReal.ofReal (K ^ t' * nonautoSupDerivNorm Ω Φ u ^ t') := by
    intro n hn_ge u hu N hnN
    let m : ℕ := N - n
    have hN_eq : n + m = N := Nat.add_sub_of_le hnN
    let tailWords : Finset (Fin m → ι) := nonautoWords (fun k ↦ I (n + k)) m
    have htail_ne : tailWords.Nonempty := nonautoWords_nonempty fun k ↦ hGrowth.nonempty (n + k)
    let S_tail : ℝ := ∑ v ∈ tailWords, nonautoSupDerivNorm Ω (fun k ↦ Φ (n + k)) v ^ t'
    have hS_pos : 0 < S_tail := Finset.sum_pos
      (fun v hv ↦ Real.rpow_pos_of_pos (hCIFS.nonautoSupDerivNorm_shift_pos hv) t') htail_ne
    let cat : (Fin n → ι) × (Fin m → ι) → (Fin N → ι) :=
      fun p ↦ Fin.append p.1 p.2 ∘ Fin.cast hN_eq.symm
    have hcat_mem : ∀ {u' : Fin n → ι} {v : Fin m → ι},
        u' ∈ nonautoWords I n → v ∈ tailWords → cat (u', v) ∈ nonautoWords I N := by
      intro u' v hu' hv
      have happ := append_mem_nonautoWords.mpr ⟨hu', hv⟩
      exact mem_nonautoWords.mpr fun k ↦ by
        simpa [cat] using mem_nonautoWords.mp happ (Fin.cast hN_eq.symm k)
    have hcat_norm : ∀ (u' : Fin n → ι) (v : Fin m → ι),
        nonautoSupDerivNorm Ω Φ (cat (u', v)) = nonautoSupDerivNorm Ω Φ (Fin.append u' v) := by
      intro u' v
      rw [nonautoSupDerivNorm_def, nonautoSupDerivNorm_def]
      congr 2; ext z; congr 1; congr 1; ext ζ
      exact nonautoComp_congr hN_eq.symm (w₁ := cat (u', v)) (w₂ := Fin.append u' v)
        (fun _ _ ↦ rfl) (fun _ ↦ by simp [cat]) ζ
    have hbij_prod : ∀ g : (Fin N → ι) → ℝ,
        ∑ w ∈ nonautoWords I N, g w =
          ∑ u' ∈ nonautoWords I n, ∑ v ∈ tailWords, g (cat (u', v)) := by
      intro g
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun w _ ↦
        (fun i : Fin n ↦ w (Fin.castLE hnN i),
         fun j : Fin m ↦ w (Fin.cast hN_eq (Fin.natAdd n j)))) ?_ ?_ ?_ ?_
      · intro w hw
        refine Finset.mem_product.mpr ⟨mem_nonautoWords.mpr fun i ↦ ?_,
          mem_nonautoWords.mpr fun j ↦ ?_⟩
        · simpa [Fin.castLE] using mem_nonautoWords.mp hw (Fin.castLE hnN i)
        · simpa using mem_nonautoWords.mp hw (Fin.cast hN_eq (Fin.natAdd n j))
      · intro w₁ _ w₂ _ hpair
        have h1 := congrArg Prod.fst hpair
        have h2 := congrArg Prod.snd hpair
        ext k
        by_cases hk : (k : ℕ) < n
        · exact congrFun h1 ⟨k, hk⟩
        · push Not at hk
          have hj : k.val - n < m := by omega
          have hk_eq : k = Fin.cast hN_eq (Fin.natAdd n ⟨k.val - n, hj⟩) := by
            ext; simp [Nat.add_sub_of_le hk]
          rw [hk_eq]
          exact congrFun h2 ⟨k.val - n, hj⟩
      · rintro ⟨u', v⟩ huv
        obtain ⟨hu', hv⟩ := Finset.mem_product.mp huv
        refine ⟨cat (u', v), hcat_mem hu' hv, Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
        · change Fin.append u' v (Fin.cast hN_eq.symm (Fin.castLE hnN i)) = u' i
          have hi : Fin.cast hN_eq.symm (Fin.castLE hnN i) = Fin.castAdd m i := by ext; rfl
          rw [hi, Fin.append_left]
        · change Fin.append u' v (Fin.cast hN_eq.symm (Fin.cast hN_eq (Fin.natAdd n j))) = v j
          simp
      · intro w _
        congr 1; ext k
        change w k = Fin.append
          (fun i : Fin n ↦ w (Fin.castLE hnN i))
          (fun j : Fin m ↦ w (Fin.cast hN_eq (Fin.natAdd n j))) (Fin.cast hN_eq.symm k)
        by_cases hk : (k : ℕ) < n
        · have hi : Fin.cast hN_eq.symm k = Fin.castAdd m ⟨k.val, hk⟩ := by ext; rfl
          rw [hi, Fin.append_left]; rfl
        · push Not at hk
          have hj : k.val - n < m := by omega
          have hj' : Fin.cast hN_eq.symm k = Fin.natAdd n ⟨k.val - n, hj⟩ := by
            ext; simp [Nat.add_sub_of_le hk]
          rw [hj', Fin.append_right]
          congr 1; ext; simp [Nat.add_sub_of_le hk]
    have hZ_N_ge : K⁻¹ ^ t' * nonautoPartitionSum Ω I Φ t' n * S_tail ≤
        nonautoPartitionSum Ω I Φ t' N := by
      dsimp only [S_tail]
      rw [nonautoPartitionSum_def (n := N), hbij_prod, nonautoPartitionSum_def (n := n),
        mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u' hu' ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [← mul_assoc, hcat_norm u' v]
      have hlo : K⁻¹ * (nonautoSupDerivNorm Ω Φ u' *
          nonautoSupDerivNorm Ω (fun k ↦ Φ (n + k)) v) ≤
          nonautoSupDerivNorm Ω Φ (Fin.append u' v) :=
        (inv_mul_le_iff₀ hK_pos).mpr (hCIFS.le_mul_nonautoSupDerivNorm_append hK1 hK hu' hv)
      have hprod_nn : 0 ≤ K⁻¹ * (nonautoSupDerivNorm Ω Φ u' *
          nonautoSupDerivNorm Ω (fun k ↦ Φ (n + k)) v) :=
        mul_nonneg (inv_nonneg.mpr hK_pos.le)
          (mul_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hu')
            (hCIFS.nonautoSupDerivNorm_shift_pos hv).le)
      calc K⁻¹ ^ t' * nonautoSupDerivNorm Ω Φ u' ^ t' *
            nonautoSupDerivNorm Ω (fun k ↦ Φ (n + k)) v ^ t'
          = (K⁻¹ * (nonautoSupDerivNorm Ω Φ u' *
              nonautoSupDerivNorm Ω (fun k ↦ Φ (n + k)) v)) ^ t' := by
            rw [Real.mul_rpow (inv_nonneg.mpr hK_pos.le)
              (mul_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hu')
                (hCIFS.nonautoSupDerivNorm_shift_pos hv).le),
              Real.mul_rpow (hCIFS.nonautoSupDerivNorm_nonneg hu')
                (hCIFS.nonautoSupDerivNorm_shift_pos hv).le, mul_assoc]
        _ ≤ nonautoSupDerivNorm Ω Φ (Fin.append u' v) ^ t' :=
            Real.rpow_le_rpow hprod_nn hlo ht'_pos.le
    have hZ_N_pos : 0 < nonautoPartitionSum Ω I Φ t' N :=
      hCIFS.nonautoPartitionSum_pos hGrowth.nonempty t' N
    have hμN_eq : μN N (cyl n u) = ENNReal.ofReal
        ((∑ v ∈ tailWords, nonautoSupDerivNorm Ω Φ (cat (u, v)) ^ t') /
          nonautoPartitionSum Ω I Φ t' N) := by
      dsimp only [μN]
      rw [measure_finset_sum_apply]
      simp only [smul_apply, smul_eq_mul]
      have hterm : ∀ w ∈ nonautoWords I N,
          ENNReal.ofReal (nonautoSupDerivNorm Ω Φ w ^ t' / nonautoPartitionSum Ω I Φ t' N) *
            Measure.dirac (extWord N w) (cyl n u) =
          ENNReal.ofReal ((if (fun k : Fin n ↦ w (Fin.castLE hnN k)) = u then
            nonautoSupDerivNorm Ω Φ w ^ t' else 0) / nonautoPartitionSum Ω I Φ t' N) := by
        intro w hw
        rw [Measure.dirac_apply' _ (hcyl_clopen n u).isOpen.measurableSet,
          Set.indicator_apply]
        by_cases hmem : extWord N w ∈ cyl n u
        · have hpref := (hext_mem_cyl hnN hw).mp hmem
          simp [hmem, hpref]
        · have hpref : (fun k : Fin n ↦ w (Fin.castLE hnN k)) ≠ u :=
            fun heq ↦ hmem ((hext_mem_cyl hnN hw).mpr heq)
          simp [hmem, hpref]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun w hw ↦ by
        split_ifs
        · exact div_nonneg (Real.rpow_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hw) t') hZ_N_pos.le
        · simp), ← Finset.sum_div]
      congr 2
      rw [hbij_prod]
      have hprefix_cat : ∀ (u' : Fin n → ι) (v : Fin m → ι),
          (fun k : Fin n ↦ cat (u', v) (Fin.castLE hnN k)) = u' := fun u' v ↦ by
        ext k
        change Fin.append u' v (Fin.cast hN_eq.symm (Fin.castLE hnN k)) = u' k
        have hk_eq : Fin.cast hN_eq.symm (Fin.castLE hnN k) = Fin.castAdd m k := by ext; rfl
        rw [hk_eq, Fin.append_left]
      have hsum_u' : ∀ u' ∈ nonautoWords I n,
          (∑ v ∈ tailWords, if (fun k : Fin n ↦ cat (u', v) (Fin.castLE hnN k)) = u then
            nonautoSupDerivNorm Ω Φ (cat (u', v)) ^ t' else 0) =
          if u' = u then ∑ v ∈ tailWords, nonautoSupDerivNorm Ω Φ (cat (u, v)) ^ t' else 0 := by
        intro u' _
        by_cases hu' : u' = u
        · subst hu'; simp [hprefix_cat]
        · simp [hprefix_cat, hu']
      rw [Finset.sum_congr rfl hsum_u']
      simp [hu]
    rw [hμN_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum_le : (∑ v ∈ tailWords, nonautoSupDerivNorm Ω Φ (cat (u, v)) ^ t') ≤
        nonautoSupDerivNorm Ω Φ u ^ t' * S_tail := by
      dsimp only [S_tail]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [hcat_norm u v, ← Real.mul_rpow (hCIFS.nonautoSupDerivNorm_nonneg hu)
        (hCIFS.nonautoSupDerivNorm_shift_pos hv).le]
      exact Real.rpow_le_rpow
        (hCIFS.nonautoSupDerivNorm_nonneg (append_mem_nonautoWords.mpr ⟨hu, hv⟩))
        (hCIFS.nonautoSupDerivNorm_append_le hu hv) ht'_pos.le
    have hden_pos : 0 < K⁻¹ ^ t' * nonautoPartitionSum Ω I Φ t' n * S_tail :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hK_pos) t')
        (hCIFS.nonautoPartitionSum_pos hGrowth.nonempty t' n)) hS_pos
    calc (∑ v ∈ tailWords, nonautoSupDerivNorm Ω Φ (cat (u, v)) ^ t') /
          nonautoPartitionSum Ω I Φ t' N
        ≤ (nonautoSupDerivNorm Ω Φ u ^ t' * S_tail) /
            (K⁻¹ ^ t' * nonautoPartitionSum Ω I Φ t' n * S_tail) :=
          div_le_div₀ (mul_nonneg (Real.rpow_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hu) t')
            hS_pos.le) hnum_le hden_pos hZ_N_ge
      _ = nonautoSupDerivNorm Ω Φ u ^ t' /
            (K⁻¹ ^ t' * nonautoPartitionSum Ω I Φ t' n) :=
          mul_div_mul_right _ _ hS_pos.ne'
      _ ≤ nonautoSupDerivNorm Ω Φ u ^ t' / (K⁻¹ ^ t' * 1) :=
          div_le_div_of_nonneg_left
            (Real.rpow_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hu) t')
            (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hK_pos) t') one_pos)
            (mul_le_mul_of_nonneg_left (hZ_ge_one n hn_ge)
              (Real.rpow_pos_of_pos (inv_pos.mpr hK_pos) t').le)
      _ = K ^ t' * nonautoSupDerivNorm Ω Φ u ^ t' := by
          rw [mul_one, Real.inv_rpow hK_pos.le, div_inv_eq_mul, mul_comm]
  -- Extract Prokhorov weak-* cluster point `P : ProbabilityMeasure Sym`
  obtain ⟨P, -, hP_cl⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map PN Filter.atTop) (Filter.le_principal_iff.mpr Filter.univ_mem)
  let μ : Measure Sym := (P : Measure Sym)
  have hμ_cyl_le : ∀ {n : ℕ}, N₀ ≤ n → ∀ {u : Fin n → ι}, u ∈ nonautoWords I n →
      μ (cyl n u) ≤ ENNReal.ofReal (K ^ t' * nonautoSupDerivNorm Ω Φ u ^ t') :=
    fun {n} hn {u} hu ↦ measure_clopen_le_of_clusterPt hP_cl (hcyl_clopen n u)
      (mul_nonneg (Real.rpow_nonneg hK_pos.le t')
        (Real.rpow_nonneg (hCIFS.nonautoSupDerivNorm_nonneg hu) t'))
      (N₁ := n) fun N hN ↦ hμN_cyl_le hn hu hN
  -- Push forward `μ` to `ℂ` via the continuous coding map `π'`
  let π' : Sym → ℂ := fun σ ↦ nonautoCodingMap Ω Φ (fun k ↦ e k (σ k))
  have hπ'_cont : Continuous π' := by
    rw [continuous_iff_continuousAt]
    intro σ
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hs_tend : Filter.Tendsto (fun n : ℕ ↦ s ^ n * Metric.diam Ω) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).mul_const (Metric.diam Ω)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs_tend) ε hε
    have hNs := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg hs.1.le N) Metric.diam_nonneg)] at hNs
    let U : Set Sym := ⋂ k : Fin N, (fun τ : Sym ↦ τ k) ⁻¹' {σ k}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦
      (isOpen_discrete {σ k}).preimage
        (continuous_apply (A := fun n : ℕ ↦ Fin (I n).card) (k : ℕ))
    refine Filter.mem_of_superset (hU_open.mem_nhds (Set.mem_iInter.mpr fun _ ↦ rfl))
      fun τ hτ ↦ ?_
    calc dist (π' τ) (π' σ)
        ≤ nonautoSupDerivNorm Ω Φ (fun k : Fin N ↦ (e k (τ k)).val) * Metric.diam Ω :=
          hCIFS.dist_nonautoCodingMap_le fun k ↦ congrArg (e k) (Set.mem_iInter.mp hτ k)
      _ ≤ s ^ N * Metric.diam Ω :=
          mul_le_mul_of_nonneg_right
            (hCIFS.nonautoSupDerivNorm_le_pow hs.1.le hcontr
              (mem_nonautoWords.mpr fun k ↦ (e k (τ k)).property)) Metric.diam_nonneg
      _ < ε := hNs
  let ν : Measure ℂ := μ.map π'
  have hνJ_ne : ν (nonautoLimitSet Ω I Φ) ≠ 0 := by
    rw [Measure.map_apply hπ'_cont.measurable
      hCIFS.isCompact_nonautoLimitSet.isClosed.measurableSet]
    have hpre_univ : π' ⁻¹' nonautoLimitSet Ω I Φ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun σ ↦
        hCIFS.nonautoCodingMap_mem_nonautoLimitSet (fun k ↦ e k (σ k))
    rw [hpre_univ, measure_univ]; exact one_ne_zero
  -- Stopping-cut cover and subexponential summation
  let D : ℝ := Metric.diam Ω
  have hD_pos : 0 < D := hCIFS.diam_pos
  let α : ℝ := Real.log (1 / s)
  have hα_pos : 0 < α := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hs.1).mpr hs.2)
  let ε : ℝ := (t' - t'') * α
  have hε_pos : 0 < ε := mul_pos (sub_pos.mpr ht''_t') hα_pos
  obtain ⟨C₁, hC₁_ge, hI_exp⟩ := hGrowth.exists_card_le_mul_exp hε_pos
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge
  let q : ℝ := Real.exp ε
  have hq_gt_one : 1 < q := Real.one_lt_exp_iff.mpr hε_pos
  let initNorms : Finset ℝ :=
    (Finset.range (N₀ + 1)).biUnion fun n ↦
      (nonautoWords I n).image fun u ↦ nonautoSupDerivNorm Ω Φ u
  have hinit_ne : initNorms.Nonempty :=
    ⟨nonautoSupDerivNorm Ω Φ (Fin.elim0 : Fin 0 → ι), Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀),
        Finset.mem_image.mpr ⟨Fin.elim0, mem_nonautoWords.mpr fun k ↦ k.elim0, rfl⟩⟩⟩
  let rMinInit : ℝ := initNorms.min' hinit_ne
  have hrMinInit_pos : 0 < rMinInit := by
    obtain ⟨m, _, hm_eq⟩ := Finset.mem_biUnion.mp (Finset.min'_mem initNorms hinit_ne)
    obtain ⟨u, hu_mem, hr_eq⟩ := Finset.mem_image.mp hm_eq
    dsimp only [rMinInit]; rw [← hr_eq]; exact hCIFS.nonautoSupDerivNorm_pos hu_mem
  have hrMinInit_le : ∀ {n : ℕ}, n ≤ N₀ → ∀ {u : Fin n → ι}, u ∈ nonautoWords I n →
      rMinInit ≤ nonautoSupDerivNorm Ω Φ u := fun {n} hn {u} hu ↦
    Finset.min'_le initNorms _ <| Finset.mem_biUnion.mpr
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  let rCut : ℝ := min (D / 2) (rMinInit * D)
  have hrCut_pos : 0 < rCut := lt_min (half_pos hD_pos) (mul_pos hrMinInit_pos hD_pos)
  let C_star : ℝ :=
    max 1 ((M₀ : ℝ) * C₁ * (q / (q - 1)) * K ^ t' * D ^ (-t''))
  have hC_star_pos : 0 < C_star := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ν, C_star, hνJ_ne, hC_star_pos, fun x ↦ ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrCut_pos] with r hr_ball hr_pos
  have hr_pos' : 0 < r := hr_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos'] at hr_ball
  have hr_lt_D : r < D := hr_ball.trans_le ((min_le_left _ _).trans (by linarith))
  have hr_lt_init : r < rMinInit * D := hr_ball.trans_le (min_le_right _ _)
  have hlogDr_pos : 0 < Real.log (D / r) :=
    Real.log_pos ((one_lt_div hr_pos').mpr hr_lt_D)
  let L : ℕ := ⌊Real.log (D / r) / α⌋₊
  let A_lvl : ∀ n : ℕ, Finset (Fin n → ι) := fun n ↦
    {u ∈ nonautoWords I n | r ≤ nonautoSupDerivNorm Ω Φ u * D ∧
      (nonautoComp Φ u '' Ω ∩ Metric.ball x r).Nonempty}
  let B_child : ∀ (n : ℕ), (Fin n → ι) → Finset ι := fun n u ↦
    {a ∈ I n | nonautoSupDerivNorm Ω Φ (Fin.snoc u a) * D < r}
  -- Every `σ ∈ π' ⁻¹' Metric.ball x r` falls into a unique stopping cylinder `(n, u, a)`
  have hpre_sub : π' ⁻¹' Metric.ball x r ⊆
      ⋃ n ∈ Finset.Icc N₀ L, ⋃ u ∈ A_lvl n, ⋃ a ∈ B_child n u,
        cyl (n + 1) (Fin.snoc u a) := by
    intro σ hσ_ball
    let uσ : ∀ k : ℕ, Fin k → ι := fun k j ↦ (e j (σ j)).val
    have huσ_mem : ∀ k : ℕ, uσ k ∈ nonautoWords I k :=
      fun k ↦ mem_nonautoWords.mpr fun j ↦ (e j (σ j)).property
    have hex_stop : ∃ k : ℕ, nonautoSupDerivNorm Ω Φ (uσ k) * D < r := by
      have htend : Filter.Tendsto (fun k : ℕ ↦ s ^ k * D) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.1.le hs.2).mul_const D
      obtain ⟨k, hk⟩ := ((Metric.tendsto_atTop.mp htend) r hr_pos').imp fun k hk ↦ hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hs.1.le k) hD_pos.le)] at hk
      exact ⟨k, (mul_le_mul_of_nonneg_right
        (hCIFS.nonautoSupDerivNorm_le_pow hs.1.le hcontr (huσ_mem k)) hD_pos.le).trans_lt hk⟩
    let m : ℕ := Nat.find hex_stop
    have hm_spec : nonautoSupDerivNorm Ω Φ (uσ m) * D < r := Nat.find_spec hex_stop
    have hm_gt_N₀ : N₀ < m := by
      by_contra hle
      push Not at hle
      have hge : rMinInit * D ≤ nonautoSupDerivNorm Ω Φ (uσ m) * D :=
        mul_le_mul_of_nonneg_right (hrMinInit_le hle (huσ_mem m)) hD_pos.le
      linarith
    let n : ℕ := m - 1
    have hm_eq : m = n + 1 := (Nat.succ_pred_eq_of_pos (by omega)).symm
    have hn_ge : N₀ ≤ n := by omega
    have hr_le_un : r ≤ nonautoSupDerivNorm Ω Φ (uσ n) * D := by
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex_stop (by omega : n < m) hlt
    have hn_le_L : n ≤ L := by
      have hpow : r / D ≤ s ^ n :=
        ((div_le_iff₀ hD_pos).mpr hr_le_un).trans
          (hCIFS.nonautoSupDerivNorm_le_pow hs.1.le hcontr (huσ_mem n))
      have hinv_pow : (1 / s) ^ n ≤ D / r := by
        rw [one_div, inv_pow]
        have hsn_pos : 0 < s ^ n := pow_pos hs.1 n
        rw [inv_le_comm₀ hsn_pos (div_pos hD_pos hr_pos'), inv_div]
        exact hpow
      have hlog_le := Real.log_le_log (pow_pos (one_div_pos.mpr hs.1) n) hinv_pow
      rw [Real.log_pow] at hlog_le
      exact Nat.le_floor ((le_div_iff₀ hα_pos).mpr hlog_le)
    have hun_A : uσ n ∈ A_lvl n := by
      refine Finset.mem_filter.mpr ⟨huσ_mem n, hr_le_un, ⟨π' σ, ?_, hσ_ball⟩⟩
      exact hCIFS.nonautoCodingMap_mem_image (fun k ↦ e k (σ k)) n
    let a : ι := (e n (σ n)).val
    have hsnoc_eq : uσ (n + 1) = Fin.snoc (uσ n) a := by
      ext k
      exact Fin.lastCases (by simp [uσ, a]) (fun j ↦ by simp [uσ]) k
    have ha_B : a ∈ B_child n (uσ n) := by
      refine Finset.mem_filter.mpr ⟨(e n (σ n)).property, ?_⟩
      rw [← hsnoc_eq, ← hm_eq]
      exact hm_spec
    have hσ_cyl : σ ∈ cyl (n + 1) (Fin.snoc (uσ n) a) := by
      rw [← hsnoc_eq]
      intro k
      rfl
    exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn_ge, hn_le_L⟩,
      Set.mem_iUnion₂.mpr ⟨uσ n, hun_A, Set.mem_iUnion₂.mpr ⟨a, ha_B, hσ_cyl⟩⟩⟩
  -- Sum the measure bound across `(n, u, a)`
  rw [Measure.map_apply hπ'_cont.measurable Metric.isOpen_ball.measurableSet]
  have hmeas_le : μ (π' ⁻¹' Metric.ball x r) ≤
      ∑ n ∈ Finset.Icc N₀ L, ∑ u ∈ A_lvl n, ∑ a ∈ B_child n u,
        μ (cyl (n + 1) (Fin.snoc u a)) := by
    calc μ (π' ⁻¹' Metric.ball x r)
        ≤ μ (⋃ n ∈ Finset.Icc N₀ L, ⋃ u ∈ A_lvl n, ⋃ a ∈ B_child n u,
            cyl (n + 1) (Fin.snoc u a)) := measure_mono hpre_sub
      _ ≤ ∑ n ∈ Finset.Icc N₀ L, μ (⋃ u ∈ A_lvl n, ⋃ a ∈ B_child n u,
            cyl (n + 1) (Fin.snoc u a)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ n ∈ Finset.Icc N₀ L, ∑ u ∈ A_lvl n, μ (⋃ a ∈ B_child n u,
            cyl (n + 1) (Fin.snoc u a)) :=
          Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _
      _ ≤ ∑ n ∈ Finset.Icc N₀ L, ∑ u ∈ A_lvl n, ∑ a ∈ B_child n u,
            μ (cyl (n + 1) (Fin.snoc u a)) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _
  have hterm_le : ∀ n ∈ Finset.Icc N₀ L, ∀ u ∈ A_lvl n, ∀ a ∈ B_child n u,
      μ (cyl (n + 1) (Fin.snoc u a)) ≤ ENNReal.ofReal (K ^ t' * (r / D) ^ t') := by
    intro n hn u hu a ha
    have hn_ge : N₀ ≤ n + 1 := (Finset.mem_Icc.mp hn).1.trans (Nat.le_succ n)
    have hsnoc_mem : Fin.snoc u a ∈ nonautoWords I (n + 1) :=
      snoc_mem_nonautoWords.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp ha).1⟩
    have hlt_rD : nonautoSupDerivNorm Ω Φ (Fin.snoc u a) ≤ r / D :=
      (le_div_iff₀ hD_pos).mpr (Finset.mem_filter.mp ha).2.le
    exact (hμ_cyl_le hn_ge hsnoc_mem).trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hCIFS.nonautoSupDerivNorm_nonneg hsnoc_mem) hlt_rD ht'_pos.le)
        (Real.rpow_nonneg hK_pos.le t')
  have hsum_real_le : (∑ n ∈ Finset.Icc N₀ L, ∑ u ∈ A_lvl n, ∑ a ∈ B_child n u,
      μ (cyl (n + 1) (Fin.snoc u a))) ≤ ENNReal.ofReal (C_star * r ^ t'') := by
    calc ∑ n ∈ Finset.Icc N₀ L, ∑ u ∈ A_lvl n, ∑ a ∈ B_child n u,
          μ (cyl (n + 1) (Fin.snoc u a))
        ≤ ∑ n ∈ Finset.Icc N₀ L, ∑ u ∈ A_lvl n, ∑ _a ∈ B_child n u,
            ENNReal.ofReal (K ^ t' * (r / D) ^ t') :=
          Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun u hu ↦
            Finset.sum_le_sum fun a ha ↦ hterm_le n hn u hu a ha
      _ ≤ ∑ n ∈ Finset.Icc N₀ L,
            ENNReal.ofReal ((M₀ : ℝ) * ((I n).card : ℝ) * (K ^ t' * (r / D) ^ t')) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hcardA : (A_lvl n).card ≤ M₀ :=
            hM₀ x hr_pos' n (A_lvl n) (Finset.filter_subset _ _)
              fun u hu ↦ (Finset.mem_filter.mp hu).2
          have hB_le : ∀ u ∈ A_lvl n, (B_child n u).card ≤ (I n).card :=
            fun _ _ ↦ Finset.card_filter_le _ _
          calc ∑ u ∈ A_lvl n, ∑ _a ∈ B_child n u, ENNReal.ofReal (K ^ t' * (r / D) ^ t')
              = ∑ u ∈ A_lvl n, ((B_child n u).card : ℝ≥0∞) *
                  ENNReal.ofReal (K ^ t' * (r / D) ^ t') := by
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ _u ∈ A_lvl n, ((I n).card : ℝ≥0∞) *
                  ENNReal.ofReal (K ^ t' * (r / D) ^ t') :=
                Finset.sum_le_sum fun u hu ↦
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB_le u hu)) zero_le
            _ = ((A_lvl n).card : ℝ≥0∞) * (((I n).card : ℝ≥0∞) *
                  ENNReal.ofReal (K ^ t' * (r / D) ^ t')) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (M₀ : ℝ≥0∞) * (((I n).card : ℝ≥0∞) *
                  ENNReal.ofReal (K ^ t' * (r / D) ^ t')) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardA) zero_le
            _ = ENNReal.ofReal ((M₀ : ℝ) * ((I n).card : ℝ) * (K ^ t' * (r / D) ^ t')) := by
                rw [← mul_assoc, ← ENNReal.ofReal_natCast M₀, ← ENNReal.ofReal_natCast (I n).card,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      _ ≤ ∑ n ∈ Finset.range (L + 1),
            ENNReal.ofReal ((M₀ : ℝ) * ((I n).card : ℝ) * (K ^ t' * (r / D) ^ t')) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
            fun _ _ _ ↦ zero_le
      _ = ENNReal.ofReal (∑ n ∈ Finset.range (L + 1),
            (M₀ : ℝ) * ((I n).card : ℝ) * (K ^ t' * (r / D) ^ t')) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (Real.rpow_nonneg hK_pos.le t')
              (Real.rpow_nonneg (div_pos hr_pos' hD_pos).le t'))]
      _ ≤ ENNReal.ofReal (C_star * r ^ t'') := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hgeom : (∑ n ∈ Finset.range (L + 1), q ^ n) ≤ (q / (q - 1)) * q ^ L := by
            rw [geom_sum_eq hq_gt_one.ne' (L + 1)]
            have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt_one
            rw [div_le_iff₀ hq_sub_pos]
            have hmul_eq : q / (q - 1) * q ^ L * (q - 1) = q ^ (L + 1) := by
              rw [mul_comm (q / (q - 1)), mul_assoc, div_mul_cancel₀ q hq_sub_pos.ne', pow_succ]
            linarith
          have hqL_le : q ^ L ≤ (D / r) ^ (t' - t'') := by
            have hqL_eq : q ^ L = Real.exp (ε * (L : ℝ)) := by
              dsimp only [q]; rw [← Real.exp_natCast_mul, mul_comm]
            have hL_le : (L : ℝ) ≤ Real.log (D / r) / α :=
              Nat.floor_le (div_pos hlogDr_pos hα_pos).le
            have hexp_le : ε * (L : ℝ) ≤ (t' - t'') * Real.log (D / r) := by
              calc ε * (L : ℝ)
                  ≤ ((t' - t'') * α) * (Real.log (D / r) / α) :=
                    mul_le_mul_of_nonneg_left hL_le hε_pos.le
                _ = (t' - t'') * Real.log (D / r) := by field_simp
            rw [hqL_eq, Real.rpow_def_of_pos (div_pos hD_pos hr_pos'), mul_comm (Real.log _)]
            exact Real.exp_le_exp.mpr hexp_le
          have hrpow_id : (D / r) ^ (t' - t'') * (r / D) ^ t' = D ^ (-t'') * r ^ t'' := by
            have hrD_pos : 0 < r / D := div_pos hr_pos' hD_pos
            rw [(inv_div r D).symm, Real.inv_rpow hrD_pos.le, ← Real.rpow_neg hrD_pos.le,
              ← Real.rpow_add hrD_pos, show -(t' - t'') + t' = t'' by ring,
              Real.div_rpow hr_pos'.le hD_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hD_pos.le, mul_comm]
          have hsum_q : (∑ n ∈ Finset.range (L + 1),
              (M₀ : ℝ) * ((I n).card : ℝ) * (K ^ t' * (r / D) ^ t')) ≤
              (M₀ : ℝ) * C₁ * K ^ t' * (r / D) ^ t' * ∑ n ∈ Finset.range (L + 1), q ^ n := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have hIn : ((I n).card : ℝ) ≤ C₁ * q ^ n := by
              simpa [q, mul_comm ε, Real.exp_natCast_mul] using hI_exp n
            have hstep_n := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hIn (Nat.cast_nonneg (α := ℝ) M₀))
              (mul_nonneg (Real.rpow_nonneg hK_pos.le t')
                (Real.rpow_nonneg (div_pos hr_pos' hD_pos).le t'))
            linarith [show (M₀ : ℝ) * (C₁ * q ^ n) * (K ^ t' * (r / D) ^ t') =
              (M₀ : ℝ) * C₁ * K ^ t' * (r / D) ^ t' * q ^ n by ring]
          calc ∑ n ∈ Finset.range (L + 1),
                (M₀ : ℝ) * ((I n).card : ℝ) * (K ^ t' * (r / D) ^ t')
              ≤ (M₀ : ℝ) * C₁ * K ^ t' * (r / D) ^ t' * ((q / (q - 1)) * q ^ L) :=
                hsum_q.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
            _ ≤ (M₀ : ℝ) * C₁ * K ^ t' * (r / D) ^ t' *
                  ((q / (q - 1)) * (D / r) ^ (t' - t'')) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqL_le
                  (div_nonneg (Real.exp_pos _).le (sub_pos.mpr hq_gt_one).le)) (by positivity)
            _ = ((M₀ : ℝ) * C₁ * (q / (q - 1)) * K ^ t' * D ^ (-t'')) * r ^ t'' := by
                have := hrpow_id; linear_combination
                  ((M₀ : ℝ) * C₁ * (q / (q - 1)) * K ^ t') * this
            _ ≤ C_star * r ^ t'' :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr_pos'.le t'')
  exact hmeas_le.trans hsum_real_le

/-- **Lower bound in Bowen's formula**: for any non-autonomous CIFS `(Ω, I, Φ)` whose alphabet
sequence has subexponential growth,
`ENNReal.ofReal (nonautoBowenDim Ω I Φ) ≤ dimH (nonautoLimitSet Ω I Φ)`. -/
theorem le_dimH_nonautoLimitSet {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}
    (hCIFS : IsNonautonomousCIFS Ω I Φ) (hGrowth : HasSubexponentialGrowth I) :
    ENNReal.ofReal (nonautoBowenDim Ω I Φ) ≤ dimH (nonautoLimitSet Ω I Φ) := by
  by_cases hsB_pos : 0 < nonautoBowenDim Ω I Φ
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let t'' : ℝ := nonautoBowenDim Ω I Φ - min (ε : ℝ) (nonautoBowenDim Ω I Φ / 2)
    have ht''_eq : t'' = nonautoBowenDim Ω I Φ - min (ε : ℝ) (nonautoBowenDim Ω I Φ / 2) := rfl
    have hmin_pos : 0 < min (ε : ℝ) (nonautoBowenDim Ω I Φ / 2) :=
      lt_min (NNReal.coe_pos.mpr hε) (half_pos hsB_pos)
    have ht''_pos : 0 < t'' := by
      have hmin_le : min (ε : ℝ) (nonautoBowenDim Ω I Φ / 2) ≤ nonautoBowenDim Ω I Φ / 2 :=
        min_le_right _ _
      linarith
    have ht''_lt : t'' < nonautoBowenDim Ω I Φ := by linarith
    obtain ⟨ν, C, hν_ne, hC_pos, hball⟩ :=
      exists_gibbs_measure_ball_le hCIFS hGrowth ht''_pos ht''_lt
    have hdim_ge : ENNReal.ofReal t'' ≤ dimH (nonautoLimitSet Ω I Φ) :=
      MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hν_ne
        fun x _ ↦ ⟨C, hC_pos, hball x⟩
    have hsB_le : nonautoBowenDim Ω I Φ ≤ t'' + (ε : ℝ) := by
      linarith [min_le_left (ε : ℝ) (nonautoBowenDim Ω I Φ / 2)]
    calc ENNReal.ofReal (nonautoBowenDim Ω I Φ)
        ≤ ENNReal.ofReal (t'' + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hsB_le
      _ = ENNReal.ofReal t'' + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add ht''_pos.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ dimH (nonautoLimitSet Ω I Φ) + (ε : ℝ≥0∞) := add_le_add_left hdim_ge _
  · push Not at hsB_pos; rw [ENNReal.ofReal_of_nonpos hsB_pos]; exact zero_le

/-- **Rempe-Gillen and Urbański's Bowen Formula** for non-autonomous conformal iterated function
systems: under `Dynamics.IsNonautonomousCIFS Ω I Φ` and `Dynamics.HasSubexponentialGrowth I`, the
Hausdorff dimension of `nonautoLimitSet Ω I Φ` equals `ENNReal.ofReal (nonautoBowenDim Ω I Φ)`. -/
theorem dimH_nonautoLimitSet_eq {Ω : Set ℂ} {I : ℕ → Finset ι} {Φ : ℕ → ι → ℂ → ℂ}
    (hCIFS : IsNonautonomousCIFS Ω I Φ) (hGrowth : HasSubexponentialGrowth I) :
    dimH (nonautoLimitSet Ω I Φ) = ENNReal.ofReal (nonautoBowenDim Ω I Φ) :=
  le_antisymm (dimH_nonautoLimitSet_le hCIFS hGrowth.nonempty)
    (le_dimH_nonautoLimitSet hCIFS hGrowth)

end LowerBound

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness of the Open Set Condition -/

section Witnesses

/-- Open complex disk `B(1 / 2, 1) ⊆ ℂ` witnessing the Open Set Condition for the planar
middle-third Cantor branches `{z / 3, z / 3 + 2 / 3}`. -/
noncomputable def cantorComplexDomain : Set ℂ := Metric.ball (1 / 2 : ℂ) 1

/-- Definitional unfolding of `Dynamics.cantorComplexDomain`. -/
theorem cantorComplexDomain_def : cantorComplexDomain = Metric.ball (1 / 2 : ℂ) 1 := rfl

/-- Homogeneous planar middle-third Cantor branch family on `Bool` sending `(n, false, z)` to
`z / 3` and `(n, true, z)` to `z / 3 + 2 / 3`. -/
noncomputable def cantorComplexMap : ℕ → Bool → ℂ → ℂ :=
  fun _ b z ↦ if b then z / 3 + 2 / 3 else z / 3

@[simp, grind =]
theorem cantorComplexMap_apply (n : ℕ) (b : Bool) (z : ℂ) :
    cantorComplexMap n b z = if b then z / 3 + 2 / 3 else z / 3 := rfl

private lemma deriv_cantorComplexMap_step (n : ℕ) (b : Bool) (z : ℂ) :
    deriv (cantorComplexMap n b) z = (1 / 3 : ℂ) := by
  cases b
  · have hfn : cantorComplexMap n false = fun w : ℂ ↦ w * (1 / 3 : ℂ) := by
      ext w; simp [div_eq_mul_inv]
    rw [hfn]; exact ((hasDerivAt_id z).mul_const _).deriv.trans (one_mul _)
  · have hfn : cantorComplexMap n true = fun w : ℂ ↦ w * (1 / 3 : ℂ) + (2 / 3 : ℂ) := by
      ext w; simp [div_eq_mul_inv]
    rw [hfn, deriv_add_const]; exact ((hasDerivAt_id z).mul_const _).deriv.trans (one_mul _)

private lemma differentiable_nonautoComp_cantor :
    ∀ {n : ℕ} (w : Fin n → Bool),
      Differentiable ℂ (nonautoComp cantorComplexMap w) ∧
        ∀ z : ℂ, deriv (nonautoComp cantorComplexMap w) z = (1 / 3 : ℂ) ^ n
  | 0, w => ⟨by simp [nonautoComp_zero], fun z ↦ by simp [nonautoComp_zero]⟩
  | n + 1, w => by
    obtain ⟨hd_t, hder_t⟩ := differentiable_nonautoComp_cantor (fun j : Fin n ↦ w j.succ)
    have hd_step : Differentiable ℂ (cantorComplexMap 0 (w 0)) := by
      cases w 0
      · exact differentiable_id.div_const (3 : ℂ)
      · exact (differentiable_id.div_const (3 : ℂ)).add (differentiable_const _)
    have hcomp : nonautoComp cantorComplexMap w =
        cantorComplexMap 0 (w 0) ∘ nonautoComp cantorComplexMap (fun j ↦ w j.succ) :=
      funext (nonautoComp_succ cantorComplexMap w)
    refine ⟨hcomp ▸ hd_step.comp hd_t, fun z ↦ ?_⟩
    rw [hcomp, deriv_comp z (hd_step _) (hd_t z), deriv_cantorComplexMap_step, hder_t z, pow_succ']

/-- Positive `[Nontrivial]` witness: `(cantorComplexDomain, fun _ ↦ Finset.univ, cantorComplexMap)`
is a non-autonomous conformal iterated function system over `Bool`. -/
theorem isNonautonomousCIFS_cantorComplexMap :
    IsNonautonomousCIFS cantorComplexDomain (fun _ ↦ (Finset.univ : Finset Bool))
      cantorComplexMap := by
  rw [isNonautonomousCIFS_iff, cantorComplexDomain_def]
  refine ⟨Metric.isOpen_ball, ⟨(1 / 2 : ℂ), Metric.mem_ball_self one_pos⟩,
    Metric.isBounded_ball, convex_ball (1 / 2 : ℂ) 1, ?_, ?_, ?_, ?_⟩
  · intro n b _
    have hcont : Continuous (cantorComplexMap n b) := by
      cases b
      · exact continuous_id.div_const 3
      · exact (continuous_id.div_const 3).add continuous_const
    refine ⟨?_, ?_, closure_image_subset_of_continuousOn_closure Metric.isBounded_ball
      hcont.continuousOn fun z hz ↦ ?_⟩
    · cases b
      · exact (differentiable_id.div_const (3 : ℂ)).differentiableOn
      · exact ((differentiable_id.div_const (3 : ℂ)).add (differentiable_const _)).differentiableOn
    · intro z₁ _ z₂ _ heq
      cases b <;> simp only [cantorComplexMap_apply, Bool.false_eq_true, ↓reduceIte] at heq
      · exact (div_left_inj₀ (by norm_num : (3 : ℂ) ≠ 0)).mp heq
      · exact (div_left_inj₀ (by norm_num : (3 : ℂ) ≠ 0)).mp (add_right_cancel heq)
    · have hz_cb := Metric.mem_closedBall.mp (closure_ball_subset_closedBall hz)
      rw [dist_eq_norm] at hz_cb
      rw [Metric.mem_ball, dist_eq_norm]
      cases b
      · simp only [cantorComplexMap_apply, Bool.false_eq_true, ↓reduceIte]
        rw [show z / 3 - (1 / 2 : ℂ) = (z - 1 / 2) / 3 - (1 / 3 : ℂ) by ring]
        have htri := norm_sub_le ((z - 1 / 2) / 3) (1 / 3 : ℂ)
        simp only [norm_div, Complex.norm_ofNat, norm_one] at htri; linarith
      · simp only [cantorComplexMap_apply, ↓reduceIte]
        rw [show z / 3 + 2 / 3 - (1 / 2 : ℂ) = (z - 1 / 2) / 3 + (1 / 3 : ℂ) by ring]
        have htri := norm_add_le ((z - 1 / 2) / 3) (1 / 3 : ℂ)
        simp only [norm_div, Complex.norm_ofNat, norm_one] at htri; linarith
  · intro n b₁ _ b₂ _ hne
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
    cases b₁ <;> cases b₂
    · exact hne rfl
    · simp only [cantorComplexMap_apply, Bool.false_eq_true, ↓reduceIte] at heq
      have hdiff : (z₁ - 1 / 2) - (z₂ - 1 / 2) = (2 : ℂ) := by linear_combination -3 * heq
      have h2 : (2 : ℝ) = ‖(z₁ - 1 / 2) - (z₂ - 1 / 2)‖ := by rw [hdiff]; norm_num
      linarith [norm_sub_le (z₁ - 1 / 2) (z₂ - 1 / 2)]
    · simp only [cantorComplexMap_apply, Bool.false_eq_true, ↓reduceIte] at heq
      have hdiff : (z₂ - 1 / 2) - (z₁ - 1 / 2) = (2 : ℂ) := by linear_combination 3 * heq
      have h2 : (2 : ℝ) = ‖(z₂ - 1 / 2) - (z₁ - 1 / 2)‖ := by rw [hdiff]; norm_num
      linarith [norm_sub_le (z₂ - 1 / 2) (z₁ - 1 / 2)]
    · exact hne rfl
  · refine ⟨1, le_rfl, fun _ _ w _ z₁ _ z₂ _ ↦ ?_⟩
    rw [(differentiable_nonautoComp_cantor w).2 z₁,
      (differentiable_nonautoComp_cantor w).2 z₂, one_mul]
  · refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, fun _ _ _ _ _ ↦ ?_⟩
    rw [deriv_cantorComplexMap_step]; simp

/-- Non-vacuity witness for `Dynamics.IsNonautonomousCIFS` on `[Nontrivial]` `Bool`. -/
theorem exists_isNonautonomousCIFS :
    ∃ (Ω : Set ℂ) (I : ℕ → Finset Bool) (Φ : ℕ → Bool → ℂ → ℂ),
      IsNonautonomousCIFS Ω I Φ ∧ HasSubexponentialGrowth I :=
  ⟨cantorComplexDomain, fun _ ↦ Finset.univ, cantorComplexMap,
    isNonautonomousCIFS_cantorComplexMap, hasSubexponentialGrowth_const Finset.univ_nonempty⟩

private lemma nonautoSupDerivNorm_cantor {Ω : Set ℂ} (hΩ : Ω.Nonempty) {n : ℕ} (w : Fin n → Bool) :
    nonautoSupDerivNorm Ω cantorComplexMap w = (1 / 3 : ℝ) ^ n := by
  obtain ⟨z₀, hz₀⟩ := hΩ
  rw [nonautoSupDerivNorm_def]
  have himg : ((fun z ↦ ‖deriv (nonautoComp cantorComplexMap w) z‖) '' Ω) =
      {((1 / 3 : ℝ) ^ n)} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨z₀, hz₀, ?_⟩, fun r ⟨z, _, hr⟩ ↦ ?_⟩
    · dsimp only; rw [(differentiable_nonautoComp_cantor w).2 z₀, norm_pow]; simp
    · dsimp only at hr; rw [← hr, (differentiable_nonautoComp_cantor w).2 z, norm_pow]; simp
  rw [himg, csSup_singleton]

private lemma nonautoPartitionSum_cantor {Ω : Set ℂ} (hΩ : Ω.Nonempty) (t : ℝ) (n : ℕ) :
    nonautoPartitionSum Ω (fun _ ↦ (Finset.univ : Finset Bool)) cantorComplexMap t n =
      (2 * (3 : ℝ) ^ (-t)) ^ n := by
  rw [nonautoPartitionSum_def]
  have hterm : ∀ w ∈ nonautoWords (fun _ ↦ (Finset.univ : Finset Bool)) n,
      nonautoSupDerivNorm Ω cantorComplexMap w ^ t = ((3 : ℝ) ^ (-t)) ^ n := fun w _ ↦ by
    rw [nonautoSupDerivNorm_cantor hΩ w, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm (n : ℝ) t, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    congr 1
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_nonautoWords]
  simp [nsmul_eq_mul, mul_pow]

/-- Exact lower topological pressure `log 2 - t * log 3` of the planar middle-third Cantor CIFS. -/
theorem nonautoLowerPressure_cantorComplexMap (t : ℝ) :
    nonautoLowerPressure cantorComplexDomain (fun _ ↦ (Finset.univ : Finset Bool))
      cantorComplexMap t = ((Real.log 2 - t * Real.log 3 : ℝ) : EReal) := by
  have hΩ : cantorComplexDomain.Nonempty :=
    ⟨(1 / 2 : ℂ), by rw [cantorComplexDomain_def]; exact Metric.mem_ball_self one_pos⟩
  have hconst : (fun n : ℕ ↦
      ((Real.log (nonautoPartitionSum cantorComplexDomain (fun _ ↦ (Finset.univ : Finset Bool))
        cantorComplexMap t (n + 1)) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) =
      fun _ ↦ ((Real.log 2 - t * Real.log 3 : ℝ) : EReal) := by
    ext n
    congr 1
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hbase_pos : 0 < (3 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
    rw [nonautoPartitionSum_cantor hΩ t (n + 1), Real.log_pow, mul_div_cancel_left₀ _ hn1,
      Real.log_mul two_ne_zero hbase_pos.ne', Real.log_rpow (by norm_num)]
    ring
  rw [nonautoLowerPressure_def, hconst, Filter.liminf_const]

/-- Exact Bowen dimension `log 2 / log 3` of the planar middle-third Cantor CIFS. -/
theorem nonautoBowenDim_cantorComplexMap :
    nonautoBowenDim cantorComplexDomain (fun _ ↦ (Finset.univ : Finset Bool))
      cantorComplexMap = Real.log 2 / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hset : {t : ℝ | 0 ≤ t ∧
      nonautoLowerPressure cantorComplexDomain (fun _ ↦ (Finset.univ : Finset Bool))
        cantorComplexMap t < 0} = Set.Ioi (Real.log 2 / Real.log 3) := by
    ext t
    rw [Set.mem_ofPred, Set.mem_Ioi, nonautoLowerPressure_cantorComplexMap,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
    exact ⟨fun ⟨_, hlt⟩ ↦ (div_lt_iff₀ hlog3).mpr (by linarith), fun hgt ↦
      ⟨(div_pos hlog2 hlog3).le.trans hgt.le, by linarith [(div_lt_iff₀ hlog3).mp hgt]⟩⟩
  rw [nonautoBowenDim_def, hset, csInf_Ioi]

/-- Exact Hausdorff dimension `ENNReal.ofReal (log 2 / log 3)` of the planar middle-third Cantor
limit set via Bowen's formula (`Dynamics.dimH_nonautoLimitSet_eq`). -/
theorem dimH_nonautoLimitSet_cantorComplexMap :
    dimH (nonautoLimitSet cantorComplexDomain (fun _ ↦ (Finset.univ : Finset Bool))
      cantorComplexMap) = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [dimH_nonautoLimitSet_eq isNonautonomousCIFS_cantorComplexMap
    (hasSubexponentialGrowth_const Finset.univ_nonempty), nonautoBowenDim_cantorComplexMap]

/-- Duplicate contraction family `(n, b, z) ↦ z / 3` on `Bool`, satisfying all regularity,
contraction, distortion, and subexponential-growth hypotheses on `Metric.ball (0 : ℂ) 1` while
violating the Open Set Condition. -/
noncomputable def duplicateCantorMap : ℕ → Bool → ℂ → ℂ :=
  fun _ _ z ↦ z / 3

@[simp, grind =]
theorem duplicateCantorMap_apply (n : ℕ) (b : Bool) (z : ℂ) :
    duplicateCantorMap n b z = z / 3 :=
  rfl

/-- Negative `[Nontrivial]` witness: `duplicateCantorMap` on `Metric.ball (0 : ℂ) 1` fails
`Dynamics.IsNonautonomousCIFS` because its two branches have identical images. -/
theorem not_isNonautonomousCIFS_duplicateCantorMap :
    ¬ IsNonautonomousCIFS (Metric.ball (0 : ℂ) 1) (fun _ ↦ (Finset.univ : Finset Bool))
      duplicateCantorMap := by
  intro h
  have hdisj := h.pairwiseDisjoint_step 0 (Finset.mem_univ false) (Finset.mem_univ true)
    Bool.false_ne_true
  have hmem : (0 : ℂ) ∈ duplicateCantorMap 0 false '' Metric.ball (0 : ℂ) 1 :=
    ⟨0, Metric.mem_ball_self one_pos, by simp⟩
  have hmem' : (0 : ℂ) ∈ duplicateCantorMap 0 true '' Metric.ball (0 : ℂ) 1 :=
    ⟨0, Metric.mem_ball_self one_pos, by simp⟩
  exact Set.disjoint_left.mp hdisj hmem hmem'

/-- Non-tautology witness for `Dynamics.IsNonautonomousCIFS` on `[Nontrivial]` `Bool`. -/
theorem exists_not_isNonautonomousCIFS :
    ∃ (Ω : Set ℂ) (I : ℕ → Finset Bool) (Φ : ℕ → Bool → ℂ → ℂ),
      ¬ IsNonautonomousCIFS Ω I Φ :=
  ⟨Metric.ball (0 : ℂ) 1, fun _ ↦ Finset.univ, duplicateCantorMap,
    not_isNonautonomousCIFS_duplicateCantorMap⟩

private lemma nonautoComp_duplicateCantorMap {n : ℕ} (w : Fin n → Bool) (z : ℂ) :
    nonautoComp duplicateCantorMap w z = z * (1 / 3 : ℂ) ^ n := by
  induction n with
  | zero => simp [nonautoComp_zero]
  | succ m ih =>
    change duplicateCantorMap 0 (w 0) (nonautoComp duplicateCantorMap (fun j ↦ w j.succ) z) = _
    rw [ih (fun j ↦ w j.succ), duplicateCantorMap_apply]; ring

/-- The Bowen dimension of `duplicateCantorMap` on `Metric.ball (0 : ℂ) 1` equals
`log 2 / log 3 > 0`. -/
theorem nonautoBowenDim_duplicateCantorMap :
    nonautoBowenDim (Metric.ball (0 : ℂ) 1) (fun _ ↦ (Finset.univ : Finset Bool))
      duplicateCantorMap = Real.log 2 / Real.log 3 := by
  have hnorm : ∀ {n : ℕ} (w : Fin n → Bool),
      nonautoSupDerivNorm (Metric.ball (0 : ℂ) 1) duplicateCantorMap w = (1 / 3 : ℝ) ^ n := by
    intro n w
    rw [nonautoSupDerivNorm_def]
    have hfun : nonautoComp duplicateCantorMap w = fun z : ℂ ↦ z * (1 / 3 : ℂ) ^ n :=
      funext (nonautoComp_duplicateCantorMap w)
    have hder : ∀ z : ℂ, deriv (fun ζ : ℂ ↦ ζ * (1 / 3 : ℂ) ^ n) z = (1 / 3 : ℂ) ^ n :=
      fun z ↦ ((hasDerivAt_id z).mul_const _).deriv.trans (one_mul _)
    have himg : ((fun z ↦ ‖deriv (nonautoComp duplicateCantorMap w) z‖) ''
        Metric.ball (0 : ℂ) 1) = {((1 / 3 : ℝ) ^ n)} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, Metric.mem_ball_self one_pos, ?_⟩,
        fun r ⟨z, _, hr⟩ ↦ ?_⟩
      · dsimp only; rw [hfun, hder 0, norm_pow]; simp
      · dsimp only at hr; rw [← hr, hfun, hder z, norm_pow]; simp
    rw [himg, csSup_singleton]
  have hΩ : cantorComplexDomain.Nonempty :=
    ⟨(1 / 2 : ℂ), by rw [cantorComplexDomain_def]; exact Metric.mem_ball_self one_pos⟩
  have hZ : ∀ (t : ℝ) (n : ℕ),
      nonautoPartitionSum (Metric.ball (0 : ℂ) 1) (fun _ ↦ (Finset.univ : Finset Bool))
        duplicateCantorMap t n =
      nonautoPartitionSum cantorComplexDomain (fun _ ↦ (Finset.univ : Finset Bool))
        cantorComplexMap t n := fun t n ↦ by
    rw [nonautoPartitionSum_def, nonautoPartitionSum_def]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hnorm w, nonautoSupDerivNorm_cantor hΩ w]
  rw [nonautoBowenDim_def, ← nonautoBowenDim_cantorComplexMap, nonautoBowenDim_def]
  simp only [nonautoLowerPressure_def, hZ]

/-- The limit set of `duplicateCantorMap` on `Metric.ball (0 : ℂ) 1` collapses to `{(0 : ℂ)}` and
therefore has Hausdorff dimension `0`. -/
theorem dimH_nonautoLimitSet_duplicateCantorMap :
    dimH (nonautoLimitSet (Metric.ball (0 : ℂ) 1) (fun _ ↦ (Finset.univ : Finset Bool))
      duplicateCantorMap) = 0 := by
  refine Set.Subsingleton.dimH_zero fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hz_zero : ∀ z ∈ nonautoLimitSet (Metric.ball (0 : ℂ) 1)
      (fun _ ↦ (Finset.univ : Finset Bool)) duplicateCantorMap, z = 0 := fun z hz ↦ by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)) fun n ↦ ?_)
    obtain ⟨w, _, x, hx, rfl⟩ := (mem_nonautoLimitSet_iff.mp hz) n
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [nonautoComp_duplicateCantorMap, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right hx.le (pow_nonneg (norm_nonneg _) _)).trans_eq (by simp)
  rw [hz_zero z₁ hz₁, hz_zero z₂ hz₂]

/-- **Hypothesis sharpness of the Open Set Condition**: when OSC is dropped (`duplicateCantorMap`),
`dimH (nonautoLimitSet ...) = 0 ≠ ENNReal.ofReal (nonautoBowenDim ...)`. -/
theorem dimH_nonautoLimitSet_ne_ofReal_nonautoBowenDim_duplicateCantorMap :
    dimH (nonautoLimitSet (Metric.ball (0 : ℂ) 1) (fun _ ↦ (Finset.univ : Finset Bool))
      duplicateCantorMap) ≠
      ENNReal.ofReal (nonautoBowenDim (Metric.ball (0 : ℂ) 1)
        (fun _ ↦ (Finset.univ : Finset Bool)) duplicateCantorMap) := by
  rw [dimH_nonautoLimitSet_duplicateCantorMap, nonautoBowenDim_duplicateCantorMap]
  exact (ENNReal.ofReal_pos.mpr
    (div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num)))).ne

end Witnesses

end Dynamics
