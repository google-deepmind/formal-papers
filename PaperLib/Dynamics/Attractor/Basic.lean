module

public import PaperLib.Dynamics.Attractor.Defs

import PaperLib.Dynamics.Interval.Sharkovskii.Coppel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Real

/-!
# Sub-Cascade Attractors and Piecewise-Linear Sharpness (under standard Lean axioms)

This module (under standard Lean axioms) proves unconditional base cases for the logistic
period-doubling cascade on
$[0, 3]$ and $(3, 1 + \sqrt{6})$ together with a hypothesis-sharpness counterexample for the
piecewise-linear tent family:

1. **Fixed-point sub-cascade on $[0, 3]$ and hyperbolic density on $[0, 3]$**:
   - Exact quartic factorization of $L_r^{[2]}(x) - x$ and Coppel's theorem consequence
     `Dynamics.periodicPts_logisticMap_inter_Icc_eq_fixedPoints` ($0 \le r \le 3$);
   - Existence and Hausdorff continuity of `{Dynamics.logisticSubthreeFixedPt r}` across all of
     $[0, 3]$ (including the non-hyperbolic transcritical parameter $r = 1$ and cubic
     period-doubling parameter $r = 3$), establishing
     `Set.Icc 0 3 ⊆ Dynamics.logisticPeriodicParamSet` and
     `Set.Icc 0 3 ⊆ closure Dynamics.logisticHyperbolicParamSet`.
2. **Hyperbolic period-$2$ attractor on $(3, 1 + \sqrt{6})$**:
   `Dynamics.isLogisticStablePeriodicAttractor_periodTwo`.
3. **Piecewise-linear tent sharpness**:
   `Dynamics.not_isDiscreteAttractorOn_tentMapFamily_of_finite`, proving that for every $s > 1$ and
   every finite $A \subseteq \mathbb{R}$, `Dynamics.tentMapFamily s` admits no finite
   `Dynamics.IsDiscreteAttractorOn (Set.Icc 0 1)` attractor.

## Main declarations

- `Dynamics.logisticMap_iterate_two_sub_eq`,
  `Dynamics.periodicPts_logisticMap_inter_Icc_eq_fixedPoints`.
- `Dynamics.logisticSubthreeFixedPt`, `Dynamics.logisticSubthreeFixedPt_def`,
  `Dynamics.isLogisticStablePeriodicAttractor_subthree`,
  `Dynamics.Icc_zero_three_subset_logisticPeriodicParamSet`,
  `Dynamics.Icc_zero_three_subset_closure_logisticHyperbolicParamSet`,
  `Dynamics.continuousOn_hausdorffDist_logisticSubthreeFixedPt`.
- `Dynamics.isLogisticStablePeriodicAttractor_periodTwo`.
- `Dynamics.not_isDiscreteAttractorOn_tentMapFamily_of_finite`.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped Topology

namespace Dynamics

/-- Exact quartic factorization of $L_r^{[2]}(x) - x$:
$L_r(L_r(x)) - x = -x (r x - (r - 1)) (r^2 x^2 - r(r + 1) x + (r + 1))$. -/
theorem logisticMap_iterate_two_sub_eq (r x : ℝ) :
    (logisticMap r)^[2] x - x =
      -x * (r * x - (r - 1)) * (r ^ 2 * x ^ 2 - r * (r + 1) * x + (r + 1)) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, logisticMap_apply]
  ring

/-- **Absence of minimal period $\ge 2$ on $[0, 3]$**: for every $r \in [0, 3]$, every periodic
point of `Dynamics.logisticMap r` in $[0, 1]$ is a fixed point (proved via Coppel's theorem and
the nonnegativity of the period-$2$ quadratic factor). -/
theorem periodicPts_logisticMap_inter_Icc_eq_fixedPoints {r : ℝ}
    (hr0 : 0 ≤ r) (hr3 : r ≤ 3) :
    periodicPts (logisticMap r) ∩ Set.Icc 0 1 = fixedPoints (logisticMap r) ∩ Set.Icc 0 1 := by
  refine (PaperLib.Dynamics.periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq zero_le_one
    (continuous_logisticMap r).continuousOn
    (mapsTo_logisticMap_unitInterval hr0 (by linarith))).mpr ?_
  refine Subset.antisymm ?_ (fun x ⟨hfx, hx⟩ ↦ ⟨hfx.iterate 2, hx⟩)
  rintro x ⟨hfx2, hx⟩
  refine ⟨?_, hx⟩
  have hzero : (logisticMap r)^[2] x - x = 0 := sub_eq_zero.mpr hfx2
  rw [logisticMap_iterate_two_sub_eq] at hzero
  have hquad_pos : ∀ y : ℝ, r < 3 → 0 < r ^ 2 * y ^ 2 - r * (r + 1) * y + (r + 1) := by
    intro y hr_lt3
    have hsq : r ^ 2 * y ^ 2 - r * (r + 1) * y + (r + 1) =
        (r * y - (r + 1) / 2) ^ 2 + (r + 1) * (3 - r) / 4 := by ring
    rw [hsq]
    have hpos : 0 < (r + 1) * (3 - r) / 4 := by nlinarith
    nlinarith [sq_nonneg (r * y - (r + 1) / 2)]
  rcases mul_eq_zero.mp hzero with hlin | hquad
  · rcases mul_eq_zero.mp hlin with hx0 | hrx
    · have : x = 0 := by linarith
      subst this; exact logisticMap_zero r
    · change logisticMap r x = x
      rw [logisticMap_apply]
      nlinarith
  · rcases hr3.lt_or_eq with hr_lt3 | rfl
    · exact absurd hquad (hquad_pos x hr_lt3).ne'
    · have hsq3 : (3 : ℝ) ^ 2 * x ^ 2 - 3 * (3 + 1) * x + (3 + 1) = (3 * x - 2) ^ 2 := by ring
      rw [hsq3, sq_eq_zero_iff] at hquad
      have hx_eq : x = 2 / 3 := by linarith
      subst hx_eq
      change logisticMap 3 (2 / 3) = 2 / 3
      norm_num [logisticMap_apply]

/-- The attracting fixed point of `Dynamics.logisticMap r` on $[0, 1]$ for $0 \le r \le 3$:
$0$ for $r \le 1$, and $1 - 1 / r$ for $r > 1$. -/
noncomputable def logisticSubthreeFixedPt (r : ℝ) : ℝ :=
  if r ≤ 1 then 0 else 1 - 1 / r

/-- Definitional equality for `Dynamics.logisticSubthreeFixedPt`. -/
lemma logisticSubthreeFixedPt_def (r : ℝ) :
    logisticSubthreeFixedPt r = if r ≤ 1 then 0 else 1 - 1 / r :=
  rfl

private lemma isDiscreteAttractorOn_logisticMap_three :
    IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap 3) {2 / 3} := by
  have hp_sub : ({2 / 3} : Set ℝ) ⊆ Set.Icc 0 1 := fun y hy ↦ by
    rw [mem_singleton_iff.mp hy]; norm_num
  have hp_inv : logisticMap 3 '' ({2 / 3} : Set ℝ) = {2 / 3} := by
    ext y; simp only [logisticMap_apply, image_singleton, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  have hp_dense : HasDenseForwardOrbitOn (logisticMap 3) {2 / 3} :=
    ⟨2 / 3, mem_singleton _, fun y hy ↦ by
      rw [mem_singleton_iff.mp hy]; exact subset_closure ⟨0, rfl⟩⟩
  refine ⟨hp_sub, isCompact_singleton, hp_inv, hp_dense, 1 / 6, by norm_num, fun x ⟨_, hxc⟩ ↦ ?_⟩
  have hx_close : |x - 2 / 3| ≤ 1 / 6 := by
    rw [Metric.mem_cthickening_iff] at hxc
    have hinf : Metric.infDist x {2 / 3} ≤ 1 / 6 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) hxc
    rwa [Metric.infDist_singleton, Real.dist_eq] at hinf
  have hcubic : ∀ y : ℝ, |y - 2 / 3| ≤ 1 / 6 →
      |(logisticMap 3)^[2] y - 2 / 3| =
        |y - 2 / 3| * (1 - 9 * (y - 2 / 3) ^ 2 * (2 + 3 * (y - 2 / 3))) ∧
        0 < 1 - 9 * (y - 2 / 3) ^ 2 * (2 + 3 * (y - 2 / 3)) ∧
        1 - 9 * (y - 2 / 3) ^ 2 * (2 + 3 * (y - 2 / 3)) ≤ 1 := fun y hy ↦ by
    set u := y - 2 / 3
    have hu : -(1 / 6) ≤ u ∧ u ≤ 1 / 6 := abs_le.mp hy
    have hid : (logisticMap 3)^[2] y - 2 / 3 = u * (1 - 9 * u ^ 2 * (2 + 3 * u)) := by
      have hy_eq : y = u + 2 / 3 := by dsimp [u]; ring
      rw [hy_eq]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, logisticMap_apply]
      ring
    have hpos_fac : 0 < 1 - 9 * u ^ 2 * (2 + 3 * u) := by
      have h1 : 2 + 3 * u ≤ 5 / 2 := by linarith
      have h2 : u ^ 2 ≤ 1 / 36 := by nlinarith
      nlinarith [sq_nonneg u]
    have hle_one : 1 - 9 * u ^ 2 * (2 + 3 * u) ≤ 1 := by
      have h1 : 3 / 2 ≤ 2 + 3 * u := by linarith
      nlinarith [sq_nonneg u]
    rw [hid, abs_mul, abs_of_pos hpos_fac]
    exact ⟨rfl, hpos_fac, hle_one⟩
  have hstay : ∀ m : ℕ, |((logisticMap 3)^[2])^[m] x - 2 / 3| ≤ 1 / 6 := fun m ↦ by
    induction m with
    | zero => exact hx_close
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨heq, _, hle1⟩ := hcubic _ ih
      rw [heq]; exact (mul_le_of_le_one_right (abs_nonneg _) hle1).trans ih
  have hanti : Antitone fun m : ℕ ↦ |((logisticMap 3)^[2])^[m] x - 2 / 3| :=
    antitone_nat_of_succ_le fun m ↦ by
      rw [Function.iterate_succ_apply']
      obtain ⟨heq, _, hle1⟩ := hcubic _ (hstay m)
      rw [heq]; exact mul_le_of_le_one_right (abs_nonneg _) hle1
  let L : ℝ := ⨅ m : ℕ, |((logisticMap 3)^[2])^[m] x - 2 / 3|
  have hL_tend : Tendsto (fun m : ℕ ↦ |((logisticMap 3)^[2])^[m] x - 2 / 3|) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _⟩
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL_tend fun _ ↦ abs_nonneg _
  have hL_zero : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
    have hge_L : ∀ m : ℕ, L ≤ |((logisticMap 3)^[2])^[m] x - 2 / 3| :=
      fun m ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _⟩ m
    have hstep_L : ∀ m : ℕ,
        |((logisticMap 3)^[2])^[m + 1] x - 2 / 3| ≤
          (1 - 27 / 2 * L ^ 2) * |((logisticMap 3)^[2])^[m] x - 2 / 3| := fun m ↦ by
      rw [Function.iterate_succ_apply']
      set y := ((logisticMap 3)^[2])^[m] x
      obtain ⟨heq, _, _⟩ := hcubic y (hstay m)
      rw [heq]
      have hu_ge : L ^ 2 ≤ (y - 2 / 3) ^ 2 := by
        have := hge_L m; nlinarith [abs_nonneg (y - 2 / 3), sq_abs (y - 2 / 3)]
      have hu_bd := abs_le.mp (hstay m)
      have h23 : 3 / 2 ≤ 2 + 3 * (y - 2 / 3) := by linarith
      have hfac : 1 - 9 * (y - 2 / 3) ^ 2 * (2 + 3 * (y - 2 / 3)) ≤ 1 - 27 / 2 * L ^ 2 := by
        nlinarith [sq_nonneg (y - 2 / 3)]
      exact (mul_le_mul_of_nonneg_left hfac (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hlim1 : Tendsto (fun m : ℕ ↦ |((logisticMap 3)^[2])^[m + 1] x - 2 / 3|)
        atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr hL_tend
    have hlim2 : Tendsto
        (fun m : ℕ ↦ (1 - 27 / 2 * L ^ 2) * |((logisticMap 3)^[2])^[m] x - 2 / 3|)
        atTop (𝓝 ((1 - 27 / 2 * L ^ 2) * L)) := hL_tend.const_mul _
    have hle_lim : L ≤ (1 - 27 / 2 * L ^ 2) * L :=
      le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hstep_L)
    nlinarith [pow_pos hL_pos 3]
  rw [hL_zero] at hL_tend
  have heven : Tendsto (fun m : ℕ ↦ (logisticMap 3)^[2 * m] x) atTop (𝓝 (2 / 3)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Function.iterate_mul, Real.dist_eq] using hL_tend
  have hodd : Tendsto (fun m : ℕ ↦ (logisticMap 3)^[2 * m + 1] x) atTop (𝓝 (2 / 3)) := by
    have h1 : Tendsto (fun m : ℕ ↦ logisticMap 3 ((logisticMap 3)^[2 * m] x)) atTop
        (𝓝 (logisticMap 3 (2 / 3))) := ((continuous_logisticMap 3).tendsto _).comp heven
    rw [show logisticMap 3 (2 / 3) = 2 / 3 by norm_num [logisticMap_apply]] at h1
    simpa only [Function.iterate_succ_apply'] using h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp heven) ε hε
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hodd) ε hε
  refine ⟨2 * max M₁ M₂ + 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, Metric.infDist_singleton]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hM₁ m ((le_max_left M₁ M₂).trans (by omega))
  · exact hM₂ m ((le_max_right M₁ M₂).trans (by omega))

/-- Unconditional base case (under standard Lean axioms) across $[0, 3]$: for every $r \in [0, 3]$
  (including the
transcritical parameter $r = 1$ and the non-hyperbolic period-doubling parameter $r = 3$),
`{logisticSubthreeFixedPt r}` is a `Dynamics.IsLogisticStablePeriodicAttractor` on $[0, 1]$. -/
theorem isLogisticStablePeriodicAttractor_subthree {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 3) :
    IsLogisticStablePeriodicAttractor r {logisticSubthreeFixedPt r} := by
  refine ⟨Set.finite_singleton _, ?_⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · have hfp : logisticSubthreeFixedPt r = 0 := by simp [logisticSubthreeFixedPt, hr1]
    rw [hfp]
    refine ⟨by simp [zero_le_one], isCompact_singleton, by simp,
      ⟨0, mem_singleton 0,
        fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact subset_closure ⟨0, rfl⟩⟩,
      1, zero_lt_one, fun x ⟨hxI, _⟩ ↦ ?_⟩
    have hstep : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        logisticMap r y ∈ Set.Icc (0 : ℝ) 1 ∧ logisticMap r y ≤ y - y ^ 2 := by
      intro y hy
      refine ⟨mapsTo_logisticMap_unitInterval hr0 (by linarith) hy, ?_⟩
      rw [logisticMap_apply]
      have h1 : y * (1 - y) ≥ 0 := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
      nlinarith
    have hiter_mem : ∀ n : ℕ, (logisticMap r)^[n] x ∈ Set.Icc (0 : ℝ) 1 :=
      fun n ↦ (mapsTo_logisticMap_unitInterval hr0 (by linarith)).iterate n hxI
    have hanti : Antitone fun n : ℕ ↦ (logisticMap r)^[n] x :=
      antitone_nat_of_succ_le fun n ↦ by
        rw [Function.iterate_succ_apply']
        have hle := (hstep _ (hiter_mem n)).2
        nlinarith [sq_nonneg ((logisticMap r)^[n] x)]
    let L : ℝ := ⨅ n : ℕ, (logisticMap r)^[n] x
    have hL_tend : Tendsto (fun n : ℕ ↦ (logisticMap r)^[n] x) atTop (𝓝 L) :=
      tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.mpr fun n ↦ (hiter_mem n).1⟩
    have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL_tend fun n ↦ (hiter_mem n).1
    have hL_fix : logisticMap r L = L := by
      have h1 : Tendsto (fun n : ℕ ↦ logisticMap r ((logisticMap r)^[n] x)) atTop
          (𝓝 (logisticMap r L)) := ((continuous_logisticMap r).tendsto L).comp hL_tend
      have h2 : Tendsto (fun n : ℕ ↦ logisticMap r ((logisticMap r)^[n] x)) atTop (𝓝 L) := by
        simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hL_tend
      exact tendsto_nhds_unique h1 h2
    have hL_le_one : L ≤ 1 := le_of_tendsto' hL_tend fun n ↦ (hiter_mem n).2
    have hL_zero : L = 0 := by
      have hle := (hstep L ⟨hL_nonneg, hL_le_one⟩).2
      rw [hL_fix] at hle
      nlinarith [sq_nonneg L]
    rw [hL_zero] at hL_tend
    have hinf_eq : (fun n : ℕ ↦ Metric.infDist ((logisticMap r)^[n] x) {0}) =
        fun n : ℕ ↦ (logisticMap r)^[n] x := by
      ext n
      rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg (hiter_mem n).1]
    rwa [hinf_eq]
  · have hfp : logisticSubthreeFixedPt r = 1 - 1 / r := by
      simp [logisticSubthreeFixedPt, not_le.mpr hr1]
    rw [hfp]
    rcases hr3.lt_or_eq with hr_lt3 | rfl
    · have hp_mem : 1 - 1 / r ∈ Set.Icc (0 : ℝ) 1 := by
        have : 0 < 1 / r := by positivity
        have : 1 / r < 1 := (div_lt_one (by linarith)).mpr hr1
        exact ⟨by linarith, by linarith⟩
      have hp_fix : Function.IsPeriodicPt (logisticMap r) 1 (1 - 1 / r) := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, logisticMap_apply]
        have hr_ne : r ≠ 0 := by linarith
        field_simp; ring
      have hp_deriv : |deriv ((logisticMap r)^[1]) (1 - 1 / r)| < 1 := by
        rw [Function.iterate_one, deriv_logisticMap]
        have hr_ne : r ≠ 0 := by linarith
        have heq : r * (1 - 2 * (1 - 1 / r)) = 2 - r := by field_simp; ring
        rw [heq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hset : ((fun j : Fin 1 ↦ (logisticMap r)^[j.val] (1 - 1 / r)) '' Set.univ) =
          {1 - 1 / r} := by
        ext y; simp
      rw [← hset]
      refine isDiscreteAttractorOn_hyperbolic_periodicOrbit (contDiff_logisticMap r) le_rfl
        hp_fix hp_deriv fun j hj ↦ ?_
      obtain rfl : j = 0 := by omega
      exact hp_mem
    · rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
      exact isDiscreteAttractorOn_logisticMap_three

/-- Every parameter in $[0, 3]$ belongs to `Dynamics.logisticPeriodicParamSet`. -/
theorem Icc_zero_three_subset_logisticPeriodicParamSet :
    Set.Icc (0 : ℝ) 3 ⊆ logisticPeriodicParamSet :=
  fun r ⟨hr0, hr3⟩ ↦
    ⟨⟨hr0, by linarith⟩, {logisticSubthreeFixedPt r},
      isLogisticStablePeriodicAttractor_subthree hr0 hr3⟩

/-- Unconditional standard Lean axioms hyperbolic density across $[0, 3]$:
$[0, 1) \cup (1, 3) \subseteq \mathrm{logisticHyperbolicParamSet}$, and hence
`Set.Icc 0 3 ⊆ closure Dynamics.logisticHyperbolicParamSet`. -/
theorem Icc_zero_three_subset_closure_logisticHyperbolicParamSet :
    Set.Icc (0 : ℝ) 3 ⊆ closure logisticHyperbolicParamSet := by
  have hsub1 : Set.Ico (0 : ℝ) 1 ⊆ logisticHyperbolicParamSet := by
    rintro r ⟨hr0, hr1⟩
    refine ⟨⟨hr0, by linarith⟩, 0, ⟨le_rfl, zero_le_one⟩, 1, le_rfl, ?_, ?_⟩
    · simp [Function.IsPeriodicPt, Function.IsFixedPt]
    · rw [Function.iterate_one, deriv_logisticMap]
      have : r * (1 - 2 * (0 : ℝ)) = r := by ring
      rw [this, abs_of_nonneg hr0]
      exact hr1
  have hsub2 : Set.Ioo (1 : ℝ) 3 ⊆ logisticHyperbolicParamSet := by
    rintro r ⟨hr1, hr3⟩
    have hp_mem : 1 - 1 / r ∈ Set.Icc (0 : ℝ) 1 := by
      have : 0 < 1 / r := by positivity
      have : 1 / r < 1 := (div_lt_one (by linarith)).mpr hr1
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨by linarith, by linarith⟩, 1 - 1 / r, hp_mem, 1, le_rfl, ?_, ?_⟩
    · rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, logisticMap_apply]
      have : r ≠ 0 := by linarith
      field_simp; ring
    · rw [Function.iterate_one, deriv_logisticMap]
      have : r ≠ 0 := by linarith
      have heq : r * (1 - 2 * (1 - 1 / r)) = 2 - r := by field_simp; ring
      rw [heq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  intro r ⟨hr0, hr3⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · exact closure_mono hsub1 (by rw [closure_Ico zero_ne_one]; exact ⟨hr0, hr1⟩)
  · exact closure_mono hsub2 (by rw [closure_Ioo (by norm_num)]; exact ⟨hr1.le, hr3⟩)

/-- Hausdorff continuity of the singleton attractor family `r ↦ {logisticSubthreeFixedPt r}` across
$[0, 3]$ (including continuity across the transcritical transition at $r = 1$). -/
theorem continuousOn_hausdorffDist_logisticSubthreeFixedPt :
    ∀ r₀ ∈ Set.Icc (0 : ℝ) 3, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Set.Icc (0 : ℝ) 3,
      |r - r₀| < δ →
        Metric.hausdorffDist ({logisticSubthreeFixedPt r} : Set ℝ)
          ({logisticSubthreeFixedPt r₀} : Set ℝ) < ε := by
  intro r₀ ⟨_, _⟩ ε hε
  rcases lt_trichotomy r₀ 1 with hr₀_lt | rfl | hr₀_gt
  · refine ⟨min ε (1 - r₀), lt_min hε (by linarith), fun r _ hdist ↦ ?_⟩
    have hr_le : r ≤ 1 := by linarith [(abs_lt.mp hdist).2, min_le_right ε (1 - r₀)]
    rw [Metric.hausdorffDist_singleton, Real.dist_eq]
    simp [logisticSubthreeFixedPt, hr_le, hr₀_lt.le, hε]
  · refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), fun r _ hdist ↦ ?_⟩
    rw [Metric.hausdorffDist_singleton, Real.dist_eq]
    rcases le_or_gt r 1 with hr1 | hr1
    · simp [logisticSubthreeFixedPt, hr1, hε]
    · simp only [logisticSubthreeFixedPt, not_le.mpr hr1, ↓reduceIte, le_rfl, sub_zero]
      have hr_pos : 1 / 2 < r := by linarith [(abs_lt.mp hdist).1, min_le_left (1 / 2) (ε / 2)]
      have hrm1 : r - 1 < ε / 2 := by linarith [(abs_lt.mp hdist).2, min_le_right (1 / 2) (ε / 2)]
      have h1div : 1 - 1 / r = (r - 1) / r := by field_simp
      rw [h1div, abs_of_pos (div_pos (by linarith) (by linarith))]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
  · refine ⟨min ((r₀ - 1) / 2) (ε / 2), lt_min (by linarith) (half_pos hε), fun r _ hdist ↦ ?_⟩
    have hr_gt1 : 1 < r := by
      linarith [(abs_lt.mp hdist).1, min_le_left ((r₀ - 1) / 2) (ε / 2)]
    rw [Metric.hausdorffDist_singleton, Real.dist_eq]
    simp only [logisticSubthreeFixedPt, not_le.mpr hr_gt1, not_le.mpr hr₀_gt, ↓reduceIte]
    have hdiff : 1 - 1 / r - (1 - 1 / r₀) = (r - r₀) / (r * r₀) := by
      have : r ≠ 0 := by linarith
      have : r₀ ≠ 0 := by linarith
      field_simp; ring
    have hrr₀_pos : 0 < r * r₀ := mul_pos (by linarith) (by linarith)
    rw [hdiff, abs_div, abs_of_pos hrr₀_pos]
    have hprod_gt1 : 1 < r * r₀ := by nlinarith
    have habs_lt : |r - r₀| < ε := hdist.trans_le ((min_le_right _ _).trans (by linarith))
    exact (div_le_self (abs_nonneg _) hprod_gt1.le).trans_lt habs_lt

/-- Explicit hyperbolic period-$2$ stable periodic attractor on $(3, 1 + \sqrt{6})$: for every
$r \in (3, 1 + \sqrt{6})$, the pair $\{q_-(r), q_+(r)\}$ with
$q_\pm(r) = \frac{r + 1 \pm \sqrt{(r + 1)(r - 3)}}{2 r}$ is a
`Dynamics.IsLogisticStablePeriodicAttractor` of minimal period $2$. -/
theorem isLogisticStablePeriodicAttractor_periodTwo {r : ℝ}
    (hr3 : 3 < r) (hr_hi : r < 1 + Real.sqrt 6) :
    let Δ := Real.sqrt ((r + 1) * (r - 3))
    let qm := (r + 1 - Δ) / (2 * r)
    let qp := (r + 1 + Δ) / (2 * r)
    Function.minimalPeriod (logisticMap r) qm = 2 ∧
      IsLogisticStablePeriodicAttractor r {qm, qp} := by
  intro Δ qm qp
  have hr_pos : 0 < r := by linarith
  have hrad_pos : 0 < (r + 1) * (r - 3) := mul_pos (by linarith) (by linarith)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hrad_pos
  have hΔ_sq : Δ ^ 2 = (r + 1) * (r - 3) := Real.sq_sqrt hrad_pos.le
  have hfqm : logisticMap r qm = qp := by
    rw [logisticMap_apply]
    dsimp only [qm, qp]
    field_simp
    nlinarith [hΔ_sq]
  have hfqp : logisticMap r qp = qm := by
    rw [logisticMap_apply]
    dsimp only [qm, qp]
    field_simp
    nlinarith [hΔ_sq]
  have hper2 : Function.IsPeriodicPt (logisticMap r) 2 qm := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, hfqm, hfqp]
  have hne_qp : qm ≠ qp := by
    dsimp only [qm, qp]
    intro heq
    have := (div_left_inj₀ (by positivity : (2 * r : ℝ) ≠ 0)).mp heq
    linarith
  have hmin2 : Function.minimalPeriod (logisticMap r) qm = 2 := by
    have hdvd : Function.minimalPeriod (logisticMap r) qm ∣ 2 :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper2
    have hpos : 0 < Function.minimalPeriod (logisticMap r) qm :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by norm_num, hper2⟩
    have hle : Function.minimalPeriod (logisticMap r) qm ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hne1 : Function.minimalPeriod (logisticMap r) qm ≠ 1 := fun h1 ↦
      hne_qp ((Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1).symm.trans hfqm)
    omega
  have hΔ_lt : Δ < r - 1 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ r - 1)]
    exact Real.sqrt_lt_sqrt hrad_pos.le (by nlinarith)
  have hqm_Icc : qm ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [qm]
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have hqp_Icc : qp ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [qp]
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have hderiv_lt : |deriv ((logisticMap r)^[2]) qm| < 1 := by
    have hd2 : HasDerivAt ((logisticMap r)^[2])
        (deriv (logisticMap r) (logisticMap r qm) * deriv (logisticMap r) qm) qm := by
      have hfun : (logisticMap r)^[2] = logisticMap r ∘ logisticMap r := rfl
      rw [hfun]
      exact (((contDiff_logisticMap (n := 1) r).differentiable one_ne_zero
        (logisticMap r qm)).hasDerivAt).comp qm
        (((contDiff_logisticMap (n := 1) r).differentiable one_ne_zero qm).hasDerivAt)
    rw [hd2.deriv, hfqm, deriv_logisticMap, deriv_logisticMap]
    have hmul_eq : r * (1 - 2 * qp) * (r * (1 - 2 * qm)) = 4 + 2 * r - r ^ 2 := by
      dsimp only [qm, qp]
      field_simp
      nlinarith [hΔ_sq]
    rw [hmul_eq, abs_lt]
    have hrm1_sq : (r - 1) ^ 2 < 6 := by
      have h2 : r - 1 < Real.sqrt 6 := by linarith
      calc (r - 1) ^ 2 < (Real.sqrt 6) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 6]) h2
        _ = 6 := Real.sq_sqrt (by norm_num)
    exact ⟨by nlinarith, by nlinarith⟩
  have horb_eq : ((fun j : Fin 2 ↦ (logisticMap r)^[j.val] qm) '' Set.univ) = {qm, qp} := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr hfqm
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, hfqm⟩
  refine ⟨hmin2, (Set.finite_singleton qp).insert qm, ?_⟩
  rw [← horb_eq]
  exact isDiscreteAttractorOn_hyperbolic_periodicOrbit (contDiff_logisticMap r) (by norm_num)
    hper2 hderiv_lt fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hqm_Icc
      · rw [Function.iterate_one, hfqm]; exact hqp_Icc

private lemma tentMapFamily_local_expand_of_finite {s : ℝ} (hs_pos : 0 < s)
    {A : Set ℝ} (hfin : A.Finite) :
    ∃ δ₀ > 0, ∀ q ∈ A, ∀ y : ℝ, |y - q| < δ₀ →
      |tentMapFamily s y - tentMapFamily s q| = s * |y - q| := by
  let F_nonhalf : Finset ℝ := hfin.toFinset.filter (fun q ↦ q ≠ 1 / 2)
  let δ₀ : ℝ :=
    if hnh : F_nonhalf.Nonempty then
      min (1 / 4) ((F_nonhalf.inf' hnh fun q ↦ |q - 1 / 2|) / 2)
    else 1 / 4
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with hnh
    · refine lt_min (by norm_num) (half_pos ((Finset.lt_inf'_iff hnh).mpr fun q hq ↦ ?_))
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)
    · norm_num
  refine ⟨δ₀, hδ₀_pos, fun q hqA y hyq ↦ ?_⟩
  by_cases hq_half : q = 1 / 2
  · subst hq_half
    rw [tentMapFamily_half]
    rcases le_total y (1 / 2) with hy_le | hy_ge
    · rw [tentMapFamily_of_le_half hy_le,
        show s * y - s / 2 = -(s * (1 / 2 - y)) by ring, abs_neg,
        abs_mul, abs_of_pos hs_pos, abs_sub_comm]
    · rw [tentMapFamily_of_half_le hy_ge,
        show s * (1 - y) - s / 2 = -(s * (y - 1 / 2)) by ring, abs_neg,
        abs_mul, abs_of_pos hs_pos]
  · have hq_nh : q ∈ F_nonhalf :=
      Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hqA, hq_half⟩
    have hnh : F_nonhalf.Nonempty := ⟨q, hq_nh⟩
    have hδ₀_le : δ₀ ≤ |q - 1 / 2| / 2 := by
      simp only [δ₀, hnh, ↓reduceDIte]
      exact (min_le_right _ _).trans
        (div_le_div_of_nonneg_right (Finset.inf'_le _ hq_nh) zero_le_two)
    rcases lt_or_gt_of_ne hq_half with hq_lt | hq_gt
    · have hy_lt : y ≤ 1 / 2 := by
        have h1 : |q - 1 / 2| = -(q - 1 / 2) := abs_of_neg (sub_neg.mpr hq_lt)
        rw [h1] at hδ₀_le; linarith [(abs_lt.mp hyq).2]
      rw [tentMapFamily_of_le_half hy_lt, tentMapFamily_of_le_half hq_lt.le,
        ← mul_sub, abs_mul, abs_of_pos hs_pos]
    · have hy_gt : 1 / 2 ≤ y := by
        have h1 : |q - 1 / 2| = q - 1 / 2 := abs_of_pos (sub_pos.mpr hq_gt)
        rw [h1] at hδ₀_le; linarith [(abs_lt.mp hyq).1]
      rw [tentMapFamily_of_half_le hy_gt, tentMapFamily_of_half_le hq_gt.le,
        show s * (1 - y) - s * (1 - q) = -(s * (y - q)) by ring,
        abs_neg, abs_mul, abs_of_pos hs_pos]

/-- **Hypothesis-Sharpness Counterexample (Piecewise-Linear Tent Family)**: for every slope
parameter $s > 1$ and every finite subset $A \subseteq \mathbb{R}$, `Dynamics.tentMapFamily s`
does **not** admit $A$ as a domain-restricted discrete metric attractor on $[0, 1]$. Thus the
smooth quadratic / negative-Schwarzian regularity of `Dynamics.logisticMap` cannot be dropped in
favor of piecewise-linear unimodality. -/
theorem not_isDiscreteAttractorOn_tentMapFamily_of_finite {s : ℝ} (hs : 1 < s)
    {A : Set ℝ} (hfin : A.Finite) :
    ¬ IsDiscreteAttractorOn (Set.Icc 0 1) (tentMapFamily s) A := by
  intro hA
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hpre_fin : ∀ S : Set ℝ, S.Finite → (tentMapFamily s ⁻¹' S).Finite := fun S hS ↦ by
    have hsub : tentMapFamily s ⁻¹' S ⊆ (fun y ↦ y / s) '' S ∪ (fun y ↦ 1 - y / s) '' S := by
      intro x hx; rw [mem_preimage] at hx
      rcases le_total x (1 / 2) with hx_le | hx_ge
      · exact Or.inl ⟨tentMapFamily s x, hx, by
          dsimp only; rw [tentMapFamily_of_le_half hx_le, mul_div_cancel_left₀ x hs_pos.ne']⟩
      · exact Or.inr ⟨tentMapFamily s x, hx, by
          dsimp only
          rw [tentMapFamily_of_half_le hx_ge, mul_div_cancel_left₀ (1 - x) hs_pos.ne']; ring⟩
    exact ((hS.image _).union (hS.image _)).subset hsub
  have hiter_pre_fin : ∀ n : ℕ, ((tentMapFamily s)^[n] ⁻¹' A).Finite := fun n ↦ by
    induction n with
    | zero => exact hfin
    | succ n ih => rw [Function.iterate_succ, Set.preimage_comp]; exact hpre_fin _ ih
  let E : Set ℝ := ⋃ n : ℕ, (tentMapFamily s)^[n] ⁻¹' A
  have hE_count : E.Countable := countable_iUnion fun n ↦ (hiter_pre_fin n).countable
  obtain ⟨r, hr_pos, hattr⟩ := hA.exists_cthickening_tendsto
  obtain ⟨a₀, ha₀A⟩ := hA.nonempty
  have ha₀I : a₀ ∈ Set.Icc (0 : ℝ) 1 := hA.subset ha₀A
  let δ_int := min r (1 / 2)
  have hδ_int_pos : 0 < δ_int := lt_min hr_pos (by norm_num)
  let u : ℝ := if a₀ ≤ 1 / 2 then a₀ else a₀ - δ_int
  let v : ℝ := if a₀ ≤ 1 / 2 then a₀ + δ_int else a₀
  have huv_lt : u < v := by dsimp only [u, v]; split_ifs <;> linarith
  have huv_sub : Set.Icc u v ⊆ Set.Icc 0 1 ∩ Metric.cthickening r A := fun x hx ↦ by
    dsimp only [u, v] at hx; split_ifs at hx with ha₀_le
    · refine ⟨⟨ha₀I.1.trans hx.1, hx.2.trans (by linarith [min_le_right r (1 / 2)])⟩,
        Metric.mem_cthickening_of_dist_le x a₀ r A ha₀A ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2, min_le_left r (1 / 2)]
    · refine ⟨⟨by linarith [min_le_right r (1 / 2), hx.1], hx.2.trans ha₀I.2⟩,
        Metric.mem_cthickening_of_dist_le x a₀ r A ha₀A ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.1, min_le_left r (1 / 2)]
  obtain ⟨x, hx_Ioo, hx_notE⟩ := (hE_count.dense_compl ℝ).inter_open_nonempty
    (Set.Ioo u v) isOpen_Ioo ⟨(u + v) / 2, by linarith, by linarith⟩
  have htend : Tendsto (fun n : ℕ ↦ Metric.infDist ((tentMapFamily s)^[n] x) A) atTop (𝓝 0) :=
    hattr x (huv_sub ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩)
  obtain ⟨δ₀, hδ₀_pos, hlocal_exp⟩ := tentMapFamily_local_expand_of_finite hs_pos hfin
  let F : Finset ℝ := hfin.toFinset
  let P : Finset (ℝ × ℝ) := (F ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)
  let δ₁ : ℝ :=
    if hP : P.Nonempty then
      min δ₀ ((P.inf' hP fun p ↦ |p.1 - p.2|) / (2 * (s + 1)))
    else δ₀
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]
    split_ifs with hP
    · refine lt_min hδ₀_pos (div_pos ((Finset.lt_inf'_iff hP).mpr fun p hp ↦ ?_) (by positivity))
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · exact hδ₀_pos
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := by
    dsimp only [δ₁]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) δ₁ hδ₁_pos
  have hstep_inf : ∀ n ≥ N,
      Metric.infDist ((tentMapFamily s)^[n + 1] x) A =
        s * Metric.infDist ((tentMapFamily s)^[n] x) A := by
    intro n hn
    obtain ⟨q, hqA, hnq⟩ := hA.isCompact.exists_infDist_eq_dist hA.nonempty
      ((tentMapFamily s)^[n] x)
    obtain ⟨q', hq'A, hn1q'⟩ := hA.isCompact.exists_infDist_eq_dist hA.nonempty
      ((tentMapFamily s)^[n + 1] x)
    have hinf_n_lt : Metric.infDist ((tentMapFamily s)^[n] x) A < δ₁ := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hN n hn
    have hinf_n1_lt : Metric.infDist ((tentMapFamily s)^[n + 1] x) A < δ₁ := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hN (n + 1) (by omega)
    have hexp := hlocal_exp q hqA ((tentMapFamily s)^[n] x)
      (by rw [← Real.dist_eq, ← hnq]; exact hinf_n_lt.trans_le hδ₁_le_δ₀)
    rw [← Function.iterate_succ_apply' (tentMapFamily s) n x] at hexp
    have hTq_mem : tentMapFamily s q ∈ A := hA.mapsTo hqA
    have hq'_eq : q' = tentMapFamily s q := by
      by_contra hne
      have hp_mem : (q', tentMapFamily s q) ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hq'A, hfin.mem_toFinset.mpr hTq_mem⟩, hne⟩
      have hP : P.Nonempty := ⟨_, hp_mem⟩
      have hδ₁_bound : δ₁ ≤ |q' - tentMapFamily s q| / (2 * (s + 1)) := by
        simp only [δ₁, hP, ↓reduceDIte]
        exact (min_le_right _ _).trans
          (div_le_div_of_nonneg_right (Finset.inf'_le _ hp_mem) (by positivity))
      have htri : |q' - tentMapFamily s q| ≤
          |(tentMapFamily s)^[n + 1] x - q'| +
            |(tentMapFamily s)^[n + 1] x - tentMapFamily s q| := by
        have := abs_add_le (q' - (tentMapFamily s)^[n + 1] x)
          ((tentMapFamily s)^[n + 1] x - tentMapFamily s q)
        rwa [sub_add_sub_cancel, abs_sub_comm q' ((tentMapFamily s)^[n + 1] x)] at this
      have hd1 : |(tentMapFamily s)^[n + 1] x - q'| < δ₁ := by
        rw [← Real.dist_eq, ← hn1q']; exact hinf_n1_lt
      have hd2 : |(tentMapFamily s)^[n + 1] x - tentMapFamily s q| < s * δ₁ := by
        rw [hexp, ← Real.dist_eq, ← hnq]; exact mul_lt_mul_of_pos_left hinf_n_lt hs_pos
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (s + 1))).mp hδ₁_bound
      nlinarith [hδ₁_pos]
    rw [hn1q', hq'_eq, Real.dist_eq, hexp, ← Real.dist_eq, ← hnq]
  have hpow_inf : ∀ m : ℕ,
      Metric.infDist ((tentMapFamily s)^[N + m] x) A =
        s ^ m * Metric.infDist ((tentMapFamily s)^[N] x) A := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, hstep_inf (N + m) (by omega), ih, pow_succ']
      ring
  have hdN_pos : 0 < Metric.infDist ((tentMapFamily s)^[N] x) A :=
    (hA.isClosed.notMem_iff_infDist_pos hA.nonempty).mp fun hmem ↦
      hx_notE (mem_iUnion.mpr ⟨N, hmem⟩)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (δ₁ / Metric.infDist ((tentMapFamily s)^[N] x) A) hs
  have hgt : δ₁ < Metric.infDist ((tentMapFamily s)^[N + m] x) A :=
    hpow_inf m ▸ (div_lt_iff₀ hdN_pos).mp hm
  have hlt : Metric.infDist ((tentMapFamily s)^[N + m] x) A < δ₁ := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hN (N + m) (by omega)
  linarith

end Dynamics
