module

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Ortega–Rheinboldt Root-Convergence Factors and R-Superlinear / R-Linear Rates

Reusable Layer 3 infrastructure for Ortega–Rheinboldt root-convergence rate theory on
pseudometric, metric, and seminormed/normed spaces, avoiding Mathlib's `sInf ∅ = 0` real `limsup`
totalization pitfall on unbounded sequences by valuing the root-convergence factor in `ℝ≥0∞`:

1. **Root-convergence factor and rate predicates**:
   - `Optimization.rootConvergenceFactor`: `limsup_{k → ∞} ofReal (dist (x k) xStar ^ (1 / k))` in
     `ℝ≥0∞`, with constant-sequence evaluation, eventual-equality congruence, distance-comparison
     monotonicity, and guarded real `Filter.limsup` / `Tendsto` bridges.
   - `Optimization.ConvergesRSuperlinearlyTo` (`rootConvergenceFactor = 0`),
     `Optimization.ConvergesRLinearlyWithFactor` (`0 < ρ < 1` with factor `ofReal ρ`), and
     `Optimization.ConvergesStrictlyRLinearlyTo` (`rootConvergenceFactor ∈ (0, 1)`), bridged to
     the geometric-envelope predicate `Optimization.ConvergesRLinearlyTo`
     (`rootConvergenceFactor < 1`).
2. **Equivalences and Ortega–Rheinboldt Q-superlinear majorant theorem**:
   - Convergence (`Tendsto x atTop (𝓝 xStar)`), summability, and metric limit uniqueness whenever
     `rootConvergenceFactor x xStar < 1`.
   - Equivalence of `ConvergesRSuperlinearlyTo x xStar` with `dist (x k) xStar ^ (1 / k) → 0`,
     with `Tendsto x atTop (𝓝 xStar) ∧ limsup_ℝ = 0`, with eventual `r ^ k` bounds for all `r > 0`,
     and with existence of a positive (or nonnegative) Q-superlinear majorant sequence `v → 0`.
3. **Q-to-R bridges and mutual exclusion**:
   - `ConvergesQLinearlyTo.rootConvergenceFactor_le`, `ConvergesQSuperlinearlyTo` implies
     `ConvergesRSuperlinearlyTo`, decomposition of `ConvergesRLinearlyTo` into strict R-linear or
     R-superlinear convergence, and mutual exclusion between positive root factor and
     R-superlinear convergence.
4. **Fixed-stride subsequence geometric lower bounds and periodic contraction factors**:
   - Subsequence geometric lower bound `c * q ^ ℓ ≤ dist (x (m * ℓ)) xStar` forces
     `ofReal (q ^ (1 / m)) ≤ rootConvergenceFactor x xStar` and refutes R-superlinear convergence.
   - Exact root limit and `ConvergesRLinearlyWithFactor` for `m`-step scaled sequences
     `dist (x (k + m)) xStar = q * dist (x k) xStar` with positive initial cycle errors, plus
     seminormed/normed specializations at `0` (including `m = 1` and scalar-multiple periodicity).
5. **Concrete sharpness witnesses on `ℝ`**:
   - Geometric decay `(1 / 2) ^ k` (`ConvergesRLinearlyWithFactor` with factor `1 / 2`).
   - Stalled superlinear sequence `stalledSuperlinearSeq` converging R-superlinearly to `0` while
     failing `ConvergesQLinearlyTo` for every factor `r`.
   - Unbounded sequence `2 ^ (k ^ 2)` with `rootConvergenceFactor = ⊤` despite unguarded real
     `Filter.limsup` evaluating to `sInf ∅ = 0`.

## Main declarations

- `rootConvergenceFactor`, `rootConvergenceFactor_def`, `rootConvergenceFactor_const`,
  `rootConvergenceFactor_congr`, `rootConvergenceFactor_le_of_eventually_dist_le`,
  `rootConvergenceFactor_eq_ofReal_limsup`, `isBoundedUnder_root_of_tendsto`,
  `rootConvergenceFactor_eq_ofReal_limsup_of_tendsto`, `rootConvergenceFactor_eq_of_tendsto_root`.
- `ConvergesRSuperlinearlyTo`, `convergesRSuperlinearlyTo_def`, `convergesRSuperlinearlyTo_iff`,
  `convergesRSuperlinearlyTo_congr`, `convergesRSuperlinearlyTo_const`.
- `ConvergesRLinearlyWithFactor`, `convergesRLinearlyWithFactor_def`,
  `convergesRLinearlyWithFactor_iff`, `convergesRLinearlyWithFactor_congr`,
  `ConvergesRLinearlyWithFactor.factor_unique`.
- `ConvergesStrictlyRLinearlyTo`, `convergesStrictlyRLinearlyTo_def`,
  `convergesStrictlyRLinearlyTo_iff`, `convergesStrictlyRLinearlyTo_congr`,
  `ConvergesRLinearlyWithFactor.convergesStrictlyRLinearlyTo`,
  `convergesStrictlyRLinearlyTo_iff_exists_factor`.
- `rootConvergenceFactor_le_of_eventually_le_mul_pow`,
  `rootConvergenceFactor_le_of_eventually_le_pow`,
  `eventually_dist_le_pow_of_rootConvergenceFactor_lt`,
  `convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one`,
  `rootConvergenceFactor_lt_one_iff_exists_forall_le_mul_pow`,
  `tendsto_of_rootConvergenceFactor_lt_one`, `summable_dist_of_rootConvergenceFactor_lt_one`,
  `ConvergesRSuperlinearlyTo.tendsto`, `ConvergesRLinearlyWithFactor.tendsto`,
  `ConvergesStrictlyRLinearlyTo.tendsto`, `eq_of_rootConvergenceFactor_lt_one`,
  `ConvergesRSuperlinearlyTo.unique_limit`, `ConvergesRLinearlyWithFactor.unique_limit`,
  `ConvergesStrictlyRLinearlyTo.unique_limit`, `convergesRSuperlinearlyTo_iff_tendsto_root_zero`,
  `convergesRSuperlinearlyTo_iff_tendsto_and_limsup_zero`,
  `convergesRSuperlinearlyTo_iff_forall_eventually_le_pow`,
  `convergesRSuperlinearlyTo_iff_exists_qSuperlinear_majorant`,
  `convergesRSuperlinearlyTo_iff_exists_nonneg_qSuperlinear_majorant`.
- `ConvergesQLinearlyTo.rootConvergenceFactor_le`,
  `ConvergesQLinearlyTo.rootConvergenceFactor_lt_one`,
  `rootConvergenceFactor_le_of_limsup_ennreal_dist_div_le`,
  `rootConvergenceFactor_lt_one_of_limsup_ennreal_dist_div_le`,
  `rootConvergenceFactor_le_of_limsup_dist_div_le`,
  `rootConvergenceFactor_lt_one_of_limsup_dist_div_le`,
  `ConvergesQSuperlinearlyTo.convergesRSuperlinearlyTo`,
  `ConvergesRSuperlinearlyTo.convergesRLinearlyTo`,
  `ConvergesStrictlyRLinearlyTo.convergesRLinearlyTo`,
  `ConvergesRLinearlyWithFactor.convergesRLinearlyTo`,
  `convergesRLinearlyTo_iff_strictly_or_superlinear`,
  `ConvergesStrictlyRLinearlyTo.not_convergesRSuperlinearlyTo`,
  `ConvergesRLinearlyWithFactor.not_convergesRSuperlinearlyTo`,
  `ConvergesStrictlyRLinearlyTo.not_convergesQSuperlinearlyTo`,
  `ConvergesRLinearlyWithFactor.not_convergesQSuperlinearlyTo`.
- `le_rootConvergenceFactor_of_subseq_geom_lower`,
  `not_convergesRSuperlinearlyTo_of_subseq_geom_lower`, `tendsto_root_of_periodic_dist_mul`,
  `rootConvergenceFactor_eq_of_periodic_dist_mul`,
  `convergesRLinearlyWithFactor_of_periodic_dist_mul`, `rootConvergenceFactor_sub_zero`,
  `convergesRSuperlinearlyTo_sub_zero_iff`, `convergesRLinearlyWithFactor_sub_zero_iff`,
  `convergesStrictlyRLinearlyTo_sub_zero_iff`,
  `le_rootConvergenceFactor_zero_of_subseq_norm_geom_lower`,
  `not_convergesRSuperlinearlyTo_zero_of_subseq_norm_geom_lower`,
  `tendsto_root_zero_of_periodic_norm_mul`, `rootConvergenceFactor_zero_of_periodic_norm_mul`,
  `convergesRLinearlyWithFactor_zero_of_periodic_norm_mul`,
  `convergesRLinearlyWithFactor_zero_of_periodic_smul`,
  `convergesRLinearlyWithFactor_zero_of_norm_succ_eq_mul`,
  `not_convergesRSuperlinearlyTo_zero_of_norm_succ_eq_mul`.
- `rootConvergenceFactor_pow`, `convergesRLinearlyWithFactor_pow`, `abs_half_pow_rpow_inv`,
  `convergesRLinearlyWithFactor_half_pow`, `convergesStrictlyRLinearlyTo_half_pow`,
  `not_convergesRSuperlinearlyTo_half_pow`, `stalledSuperlinearSeq`, `stalledSuperlinearSeq_def`,
  `stalledSuperlinearSeq_two_mul`, `stalledSuperlinearSeq_two_mul_add_one`,
  `convergesRSuperlinearlyTo_stalledSuperlinearSeq`,
  `not_convergesQLinearlyTo_stalledSuperlinearSeq`,
  `isBoundedUnder_ratio_stalledSuperlinearSeq`, `limsup_ennreal_ratio_stalledSuperlinearSeq`,
  `limsup_ratio_stalledSuperlinearSeq`,
  `exists_convergesRSuperlinearlyTo_and_not_convergesQLinearlyTo`, `abs_two_pow_sq_rpow_inv`,
  `tendsto_root_two_pow_sq_atTop`, `rootConvergenceFactor_two_pow_sq`,
  `not_convergesRSuperlinearlyTo_two_pow_sq`, `real_limsup_root_two_pow_sq_eq_zero`.

## References

* Yu Li, Qihang Wang, *Counterexamples to $R$-superlinear convergence of cyclic steepest
  descent*, arXiv:2610.00939 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Optimization

/-! ### Private analytic helpers for `k`-th root sequences -/

private lemma tendsto_inv_natCast_atTop_zero :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun k ↦ (one_div (k : ℝ)).symm

private lemma tendsto_const_rpow_inv_natCast {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ c ^ t) 0 :=
    Real.continuousAt_const_rpow hc.ne'
  have h := hcont.tendsto.comp tendsto_inv_natCast_atTop_zero
  rwa [Real.rpow_zero] at h

private lemma rpow_inv_natCast_pow_eq {a : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : 1 ≤ k) :
    (a ^ (1 / (k : ℝ))) ^ (k : ℝ) = a := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_mul ha, one_div_mul_cancel hk0, Real.rpow_one]

private lemma pow_rpow_inv_natCast_eq {a : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : 1 ≤ k) :
    (a ^ k) ^ (1 / (k : ℝ)) = a := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hk0, Real.rpow_one]

private lemma limsup_comp_tendsto_atTop_le {u : ℕ → ℝ≥0∞} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Filter.limsup (u ∘ φ) atTop ≤ Filter.limsup u atTop := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hφ.eventually ha

private lemma tendsto_div_nat_div_cast {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k : ℕ ↦ ((k / m : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlow_lim : Tendsto (fun k : ℕ ↦ 1 / (m : ℝ) - 1 / (k : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_natCast_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmod_lt : ((k % m : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt k hm)
    have hdiv_mod : (m : ℝ) * ((k / m : ℕ) : ℝ) + ((k % m : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.div_add_mod k m
    have hineq : (k : ℝ) - (m : ℝ) ≤ (m : ℝ) * ((k / m : ℕ) : ℝ) := by linarith
    have hsub : 1 / (m : ℝ) - 1 / (k : ℝ) = ((k : ℝ) - (m : ℝ)) / ((m : ℝ) * (k : ℝ)) := by
      field_simp [hm_pos.ne', hk_pos.ne']
    rw [hsub, div_le_div_iff₀ (mul_pos hm_pos hk_pos) hk_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmod_nn : (0 : ℝ) ≤ ((k % m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdiv_mod : (m : ℝ) * ((k / m : ℕ) : ℝ) + ((k % m : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.div_add_mod k m
    rw [div_le_div_iff₀ hk_pos hm_pos]
    linarith

private lemma tendsto_mul_pow_div_rpow_inv {m : ℕ} {c q : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun k : ℕ ↦ (c * q ^ (k / m)) ^ (1 / (k : ℝ))) atTop (𝓝 (q ^ (1 / (m : ℝ)))) := by
  have hq_cont : ContinuousAt (fun t : ℝ ↦ q ^ t) (1 / (m : ℝ)) :=
    Real.continuousAt_const_rpow hq.ne'
  have hq_lim :
      Tendsto (fun k : ℕ ↦ q ^ (((k / m : ℕ) : ℝ) / (k : ℝ))) atTop (𝓝 (q ^ (1 / (m : ℝ)))) :=
    hq_cont.tendsto.comp (tendsto_div_nat_div_cast hm)
  have hprod :
      Tendsto (fun k : ℕ ↦ c ^ (1 / (k : ℝ)) * q ^ (((k / m : ℕ) : ℝ) / (k : ℝ)))
        atTop (𝓝 (q ^ (1 / (m : ℝ)))) := by
    simpa only [one_mul] using (tendsto_const_rpow_inv_natCast hc).mul hq_lim
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  rw [Real.mul_rpow hc.le (pow_nonneg hq.le _), ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
    mul_one_div]

/-! ### Root-convergence factor and R-convergence rate definitions -/

section RootDefinitions

variable {H : Type*} [PseudoMetricSpace H]

/-- Ortega–Rheinboldt root-convergence factor of `x : ℕ → H` at `xStar`, valued in `ℝ≥0∞` as
`limsup_{k → ∞} ENNReal.ofReal (dist (x k) xStar ^ (1 / k))` so unbounded root sequences evaluate
to `⊤` rather than `sInf ∅ = 0`. -/
noncomputable def rootConvergenceFactor (x : ℕ → H) (xStar : H) : ℝ≥0∞ :=
  Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (dist (x k) xStar ^ (1 / (k : ℝ)))) atTop

/-- Definitional equality unfolding `Optimization.rootConvergenceFactor`. -/
lemma rootConvergenceFactor_def (x : ℕ → H) (xStar : H) :
    rootConvergenceFactor x xStar =
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (dist (x k) xStar ^ (1 / (k : ℝ)))) atTop :=
  rfl

/-- The root-convergence factor of the constant sequence at `xStar` is `0`. -/
@[simp, grind =]
theorem rootConvergenceFactor_const (xStar : H) :
    rootConvergenceFactor (fun _ ↦ xStar) xStar = 0 := by
  rw [rootConvergenceFactor_def]
  have hzero :
      (fun k : ℕ ↦ ENNReal.ofReal (dist xStar xStar ^ (1 / (k : ℝ)))) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (1 : ℝ) / (k : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [dist_self, Real.zero_rpow hk0, ENNReal.ofReal_zero]
  rw [Filter.limsup_congr hzero, Filter.limsup_const]

/-- The root-convergence factor is invariant under eventual equality of sequences. -/
theorem rootConvergenceFactor_congr {x y : ℕ → H} {xStar : H} (hxy : x =ᶠ[atTop] y) :
    rootConvergenceFactor x xStar = rootConvergenceFactor y xStar :=
  Filter.limsup_congr (hxy.mono fun _ hk ↦ by rw [hk])

/-- Eventual domination of distances yields monotonicity of `rootConvergenceFactor`. -/
theorem rootConvergenceFactor_le_of_eventually_dist_le
    {H₁ H₂ : Type*} [PseudoMetricSpace H₁] [PseudoMetricSpace H₂]
    {x : ℕ → H₁} {xStar : H₁} {y : ℕ → H₂} {yStar : H₂}
    (hle : ∀ᶠ k in atTop, dist (x k) xStar ≤ dist (y k) yStar) :
    rootConvergenceFactor x xStar ≤ rootConvergenceFactor y yStar := by
  refine Filter.limsup_le_limsup (hle.mono fun _ hk ↦ ENNReal.ofReal_le_ofReal ?_)
  exact Real.rpow_le_rpow dist_nonneg hk (by positivity)

/-- Guarded bridge to the real `Filter.limsup`: whenever the root sequence
`dist (x k) xStar ^ (1 / k)` is eventually bounded above in `ℝ`, `rootConvergenceFactor x xStar`
coincides with `ENNReal.ofReal` of its real `limsup`. -/
theorem rootConvergenceFactor_eq_ofReal_limsup {x : ℕ → H} {xStar : H}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ)))) :
    rootConvergenceFactor x xStar =
      ENNReal.ofReal (Filter.limsup (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ))) atTop) := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ))) :=
    Filter.IsCoboundedUnder.of_frequently_ge <|
      (Eventually.of_forall fun _ : ℕ ↦ Real.rpow_nonneg dist_nonneg _).frequently
  exact (ENNReal.ofReal_limsup hcobdd hbdd).symm

/-- Every convergent sequence `x → xStar` has an eventually bounded `k`-th root distance sequence
`dist (x k) xStar ^ (1 / k)`. -/
theorem isBoundedUnder_root_of_tendsto {x : ℕ → H} {xStar : H}
    (hx : Tendsto x atTop (𝓝 xStar)) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ))) := by
  have hdist : Tendsto (fun k ↦ dist (x k) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx
  refine Filter.isBoundedUnder_of_eventually_le (a := 1) ?_
  filter_upwards [hdist.eventually (Iio_mem_nhds zero_lt_one)] with k hk
  calc
    dist (x k) xStar ^ (1 / (k : ℝ))
        ≤ (1 : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow dist_nonneg hk.le (by positivity)
    _ = 1 := Real.one_rpow _

/-- For any sequence `x` converging to `xStar`, `rootConvergenceFactor x xStar` equals
`ENNReal.ofReal` of the real `Filter.limsup` of `dist (x k) xStar ^ (1 / k)`. -/
theorem rootConvergenceFactor_eq_ofReal_limsup_of_tendsto {x : ℕ → H} {xStar : H}
    (hx : Tendsto x atTop (𝓝 xStar)) :
    rootConvergenceFactor x xStar =
      ENNReal.ofReal (Filter.limsup (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ))) atTop) :=
  rootConvergenceFactor_eq_ofReal_limsup (isBoundedUnder_root_of_tendsto hx)

/-- If the `k`-th root sequence `dist (x k) xStar ^ (1 / k)` converges in `ℝ` to `ρ`, then
`rootConvergenceFactor x xStar = ENNReal.ofReal ρ`. -/
theorem rootConvergenceFactor_eq_of_tendsto_root {x : ℕ → H} {xStar : H} {ρ : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ))) atTop (𝓝 ρ)) :
    rootConvergenceFactor x xStar = ENNReal.ofReal ρ :=
  ((ENNReal.continuous_ofReal.tendsto ρ).comp hlim).limsup_eq

/-- A sequence `x : ℕ → H` converges R-superlinearly to `xStar` if its Ortega–Rheinboldt
root-convergence factor at `xStar` vanishes. -/
def ConvergesRSuperlinearlyTo (x : ℕ → H) (xStar : H) : Prop :=
  rootConvergenceFactor x xStar = 0

/-- Definitional equality unfolding `Optimization.ConvergesRSuperlinearlyTo`. -/
lemma convergesRSuperlinearlyTo_def (x : ℕ → H) (xStar : H) :
    ConvergesRSuperlinearlyTo x xStar = (rootConvergenceFactor x xStar = 0) :=
  rfl

/-- Simplification characterization of `Optimization.ConvergesRSuperlinearlyTo`. -/
@[simp, grind =]
lemma convergesRSuperlinearlyTo_iff {x : ℕ → H} {xStar : H} :
    ConvergesRSuperlinearlyTo x xStar ↔ rootConvergenceFactor x xStar = 0 :=
  Iff.rfl

/-- R-superlinear convergence is invariant under eventual equality of sequences. -/
theorem convergesRSuperlinearlyTo_congr {x y : ℕ → H} {xStar : H} (hxy : x =ᶠ[atTop] y) :
    ConvergesRSuperlinearlyTo x xStar ↔ ConvergesRSuperlinearlyTo y xStar := by
  simp only [convergesRSuperlinearlyTo_iff, rootConvergenceFactor_congr hxy]

/-- The constant sequence at `xStar` converges R-superlinearly to `xStar`. -/
theorem convergesRSuperlinearlyTo_const (xStar : H) :
    ConvergesRSuperlinearlyTo (fun _ ↦ xStar) xStar := by
  simp

/-- A sequence `x : ℕ → H` converges R-linearly to `xStar` with exact root factor `ρ` if
`0 < ρ < 1` and `rootConvergenceFactor x xStar = ENNReal.ofReal ρ`. -/
def ConvergesRLinearlyWithFactor (x : ℕ → H) (xStar : H) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ rootConvergenceFactor x xStar = ENNReal.ofReal ρ

/-- Definitional equality unfolding `Optimization.ConvergesRLinearlyWithFactor`. -/
lemma convergesRLinearlyWithFactor_def (x : ℕ → H) (xStar : H) (ρ : ℝ) :
    ConvergesRLinearlyWithFactor x xStar ρ =
      (0 < ρ ∧ ρ < 1 ∧ rootConvergenceFactor x xStar = ENNReal.ofReal ρ) :=
  rfl

/-- Simplification characterization of `Optimization.ConvergesRLinearlyWithFactor`. -/
@[simp, grind =]
lemma convergesRLinearlyWithFactor_iff {x : ℕ → H} {xStar : H} {ρ : ℝ} :
    ConvergesRLinearlyWithFactor x xStar ρ ↔
      0 < ρ ∧ ρ < 1 ∧ rootConvergenceFactor x xStar = ENNReal.ofReal ρ :=
  Iff.rfl

/-- R-linear convergence with a prescribed root factor is invariant under eventual equality. -/
theorem convergesRLinearlyWithFactor_congr {x y : ℕ → H} {xStar : H} {ρ : ℝ}
    (hxy : x =ᶠ[atTop] y) :
    ConvergesRLinearlyWithFactor x xStar ρ ↔ ConvergesRLinearlyWithFactor y xStar ρ := by
  simp only [convergesRLinearlyWithFactor_iff, rootConvergenceFactor_congr hxy]

/-- Uniqueness of the exact root-convergence factor `ρ` in `ConvergesRLinearlyWithFactor`. -/
theorem ConvergesRLinearlyWithFactor.factor_unique {x : ℕ → H} {xStar : H} {ρ₁ ρ₂ : ℝ}
    (h₁ : ConvergesRLinearlyWithFactor x xStar ρ₁)
    (h₂ : ConvergesRLinearlyWithFactor x xStar ρ₂) : ρ₁ = ρ₂ :=
  (ENNReal.ofReal_eq_ofReal_iff h₁.1.le h₂.1.le).mp (h₁.2.2.symm.trans h₂.2.2)

/-- A sequence `x : ℕ → H` converges strictly (or exactly) R-linearly to `xStar` in the sense of
Ortega–Rheinboldt if its root-convergence factor lies strictly in `(0, 1)`. -/
def ConvergesStrictlyRLinearlyTo (x : ℕ → H) (xStar : H) : Prop :=
  0 < rootConvergenceFactor x xStar ∧ rootConvergenceFactor x xStar < 1

/-- Definitional equality unfolding `Optimization.ConvergesStrictlyRLinearlyTo`. -/
lemma convergesStrictlyRLinearlyTo_def (x : ℕ → H) (xStar : H) :
    ConvergesStrictlyRLinearlyTo x xStar =
      (0 < rootConvergenceFactor x xStar ∧ rootConvergenceFactor x xStar < 1) :=
  rfl

/-- Simplification characterization of `Optimization.ConvergesStrictlyRLinearlyTo`. -/
@[simp, grind =]
lemma convergesStrictlyRLinearlyTo_iff {x : ℕ → H} {xStar : H} :
    ConvergesStrictlyRLinearlyTo x xStar ↔
      0 < rootConvergenceFactor x xStar ∧ rootConvergenceFactor x xStar < 1 :=
  Iff.rfl

/-- Strict R-linear convergence is invariant under eventual equality of sequences. -/
theorem convergesStrictlyRLinearlyTo_congr {x y : ℕ → H} {xStar : H} (hxy : x =ᶠ[atTop] y) :
    ConvergesStrictlyRLinearlyTo x xStar ↔ ConvergesStrictlyRLinearlyTo y xStar := by
  simp only [convergesStrictlyRLinearlyTo_iff, rootConvergenceFactor_congr hxy]

/-- R-linear convergence with exact factor `ρ ∈ (0, 1)` implies `ConvergesStrictlyRLinearlyTo`. -/
theorem ConvergesRLinearlyWithFactor.convergesStrictlyRLinearlyTo
    {x : ℕ → H} {xStar : H} {ρ : ℝ} (hx : ConvergesRLinearlyWithFactor x xStar ρ) :
    ConvergesStrictlyRLinearlyTo x xStar := by
  refine ⟨?_, ?_⟩
  · rw [hx.2.2]
    exact ENNReal.ofReal_pos.mpr hx.1
  · rw [hx.2.2, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx.2.1

/-- Strict R-linear convergence holds if and only if `x` converges R-linearly to `xStar` with some
exact factor `ρ ∈ (0, 1)`. -/
theorem convergesStrictlyRLinearlyTo_iff_exists_factor {x : ℕ → H} {xStar : H} :
    ConvergesStrictlyRLinearlyTo x xStar ↔ ∃ ρ : ℝ, ConvergesRLinearlyWithFactor x xStar ρ := by
  constructor
  · rintro ⟨hpos, hlt⟩
    have htop : rootConvergenceFactor x xStar ≠ ⊤ := ne_top_of_lt hlt
    refine ⟨(rootConvergenceFactor x xStar).toReal,
      ENNReal.toReal_pos hpos.ne' htop, ?_, (ENNReal.ofReal_toReal htop).symm⟩
    have hlt' : (rootConvergenceFactor x xStar).toReal < (1 : ℝ≥0∞).toReal :=
      (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt
    simpa using hlt'
  · rintro ⟨ρ, hρ⟩
    exact hρ.convergesStrictlyRLinearlyTo

end RootDefinitions

/-! ### Convergence, equivalences, and Q-to-R rate bridges -/

section EquivalencesAndBridges

variable {H : Type*} [PseudoMetricSpace H]

/-- An eventual geometric upper bound `dist (x k) xStar ≤ C * r ^ k` (`0 ≤ r`) bounds the
root-convergence factor by `ENNReal.ofReal r`. -/
theorem rootConvergenceFactor_le_of_eventually_le_mul_pow {x : ℕ → H} {xStar : H} {C r : ℝ}
    (hr : 0 ≤ r) (hle : ∀ᶠ k in atTop, dist (x k) xStar ≤ C * r ^ k) :
    rootConvergenceFactor x xStar ≤ ENNReal.ofReal r := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hzero :
        (fun k : ℕ ↦ ENNReal.ofReal (dist (x k) xStar ^ (1 / (k : ℝ)))) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [hle, eventually_ge_atTop 1] with k hk hk1
      have hd0 : dist (x k) xStar = 0 :=
        le_antisymm (by simpa [zero_pow (by omega : k ≠ 0)] using hk) dist_nonneg
      have hk0 : (1 : ℝ) / (k : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [hd0, Real.zero_rpow hk0, ENNReal.ofReal_zero]
    rw [rootConvergenceFactor_def, Filter.limsup_congr hzero, Filter.limsup_const,
      ENNReal.ofReal_zero]
  · let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hlim_rhs :
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C' ^ (1 / (k : ℝ)) * r)) atTop
          (𝓝 (ENNReal.ofReal r)) := by
      have hreal : Tendsto (fun k : ℕ ↦ C' ^ (1 / (k : ℝ)) * r) atTop (𝓝 r) := by
        simpa only [one_mul] using (tendsto_const_rpow_inv_natCast hC'_pos).mul_const r
      exact (ENNReal.continuous_ofReal.tendsto r).comp hreal
    rw [← hlim_rhs.limsup_eq, rootConvergenceFactor_def]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [hle, eventually_ge_atTop 1] with k hk hk1
    have hk' : dist (x k) xStar ≤ C' * r ^ k :=
      hk.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hrpos.le k))
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      dist (x k) xStar ^ (1 / (k : ℝ))
          ≤ (C' * r ^ k) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow dist_nonneg hk' (by positivity)
      _ = C' ^ (1 / (k : ℝ)) * (r ^ k) ^ (1 / (k : ℝ)) :=
            Real.mul_rpow hC'_pos.le (pow_nonneg hrpos.le k)
      _ = C' ^ (1 / (k : ℝ)) * r := by rw [pow_rpow_inv_natCast_eq hrpos.le hk1]

/-- An eventual power bound `dist (x k) xStar ≤ r ^ k` (`0 ≤ r`) bounds the root-convergence
factor by `ENNReal.ofReal r`. -/
theorem rootConvergenceFactor_le_of_eventually_le_pow {x : ℕ → H} {xStar : H} {r : ℝ}
    (hr : 0 ≤ r) (hle : ∀ᶠ k in atTop, dist (x k) xStar ≤ r ^ k) :
    rootConvergenceFactor x xStar ≤ ENNReal.ofReal r :=
  rootConvergenceFactor_le_of_eventually_le_mul_pow (C := 1) hr
    (hle.mono fun _ hk ↦ by simpa only [one_mul] using hk)

/-- Whenever `rootConvergenceFactor x xStar < ENNReal.ofReal r`, `dist (x k) xStar ≤ r ^ k` holds
eventually. -/
theorem eventually_dist_le_pow_of_rootConvergenceFactor_lt {x : ℕ → H} {xStar : H} {r : ℝ}
    (hlt : rootConvergenceFactor x xStar < ENNReal.ofReal r) :
    ∀ᶠ k in atTop, dist (x k) xStar ≤ r ^ k := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt)
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt, eventually_ge_atTop 1] with k hk hk1
  have hk_real : dist (x k) xStar ^ (1 / (k : ℝ)) < r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mp hk
  calc
    dist (x k) xStar
        = (dist (x k) xStar ^ (1 / (k : ℝ))) ^ (k : ℝ) :=
          (rpow_inv_natCast_pow_eq dist_nonneg hk1).symm
    _ ≤ r ^ (k : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hk_real.le (Nat.cast_nonneg k)
    _ = r ^ k := Real.rpow_natCast r k

/-- Exact root-factor characterization of geometric-envelope R-linear convergence:
`ConvergesRLinearlyTo x xStar` holds if and only if `rootConvergenceFactor x xStar < 1`. -/
theorem convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one {x : ℕ → H} {xStar : H} :
    ConvergesRLinearlyTo x xStar ↔ rootConvergenceFactor x xStar < 1 := by
  constructor
  · rintro ⟨μ, ⟨hμ0, hμ1⟩, C, _, k₀, hk₀⟩
    have hle : rootConvergenceFactor x xStar ≤ ENNReal.ofReal μ :=
      rootConvergenceFactor_le_of_eventually_le_mul_pow hμ0.le (eventually_atTop.mpr ⟨k₀, hk₀⟩)
    have hlt : ENNReal.ofReal μ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hμ1
    exact lt_of_le_of_lt hle hlt
  · intro hlt
    have htop : rootConvergenceFactor x xStar ≠ ⊤ := ne_top_of_lt hlt
    let ρ : ℝ := (rootConvergenceFactor x xStar).toReal
    have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
    have hρ1 : ρ < 1 := by
      have hlt' := (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt
      simpa [ρ] using hlt'
    let μ : ℝ := (ρ + 1) / 2
    have hμ0 : 0 < μ := by dsimp [μ]; linarith
    have hμ1 : μ < 1 := by dsimp [μ]; linarith
    have hρμ : ρ < μ := by dsimp [μ]; linarith
    have hlt_μ : rootConvergenceFactor x xStar < ENNReal.ofReal μ := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hμ0).mpr hρμ
    exact convergesRLinearlyTo_of_eventually_le hμ0 hμ1 (C := 1)
      ((eventually_dist_le_pow_of_rootConvergenceFactor_lt hlt_μ).mono fun _ hk ↦ by
        simpa using hk)

/-- Global (`k ≥ 0`) geometric-envelope characterization of `rootConvergenceFactor x xStar < 1`:
there exist `μ ∈ (0, 1)` and `C₀ > 0` such that `dist (x k) xStar ≤ C₀ * μ ^ k` for all `k : ℕ`. -/
theorem rootConvergenceFactor_lt_one_iff_exists_forall_le_mul_pow {x : ℕ → H} {xStar : H} :
    rootConvergenceFactor x xStar < 1 ↔
      ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ > 0, ∀ k : ℕ, dist (x k) xStar ≤ C₀ * μ ^ k := by
  rw [← convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one, convergesRLinearlyTo_iff]
  constructor
  · rintro ⟨μ, hμ, C, hC, k₀, hk₀⟩
    have hne : (Finset.range (k₀ + 1)).Nonempty := Finset.nonempty_range_add_one
    let f : ℕ → ℝ := fun j ↦ max C (dist (x j) xStar / μ ^ j)
    let C₀ : ℝ := (Finset.range (k₀ + 1)).sup' hne f
    have h0mem : 0 ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k₀)
    have hC_le : C ≤ C₀ := (le_max_left C _).trans (Finset.le_sup' f h0mem)
    refine ⟨μ, hμ, C₀, lt_of_lt_of_le hC hC_le, fun k ↦ ?_⟩
    rcases lt_or_ge k k₀ with hk_lt | hk_ge
    · have hk_mem : k ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (by omega)
      have hdiv_le : dist (x k) xStar / μ ^ k ≤ C₀ :=
        (le_max_right C _).trans (Finset.le_sup' f hk_mem)
      exact (div_le_iff₀ (pow_pos hμ.1 k)).mp hdiv_le
    · exact (hk₀ k hk_ge).trans (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hμ.1.le k))
  · rintro ⟨μ, hμ, C₀, hC₀, hall⟩
    exact ⟨μ, hμ, C₀, hC₀, 0, fun k _ ↦ hall k⟩

/-- Any sequence with root-convergence factor strictly below `1` converges to `xStar`. -/
theorem tendsto_of_rootConvergenceFactor_lt_one {x : ℕ → H} {xStar : H}
    (h : rootConvergenceFactor x xStar < 1) : Tendsto x atTop (𝓝 xStar) :=
  (convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mpr h).tendsto

/-- Any sequence with root-convergence factor strictly below `1` has summable distances to
`xStar`. -/
theorem summable_dist_of_rootConvergenceFactor_lt_one {x : ℕ → H} {xStar : H}
    (h : rootConvergenceFactor x xStar < 1) : Summable (fun k ↦ dist (x k) xStar) :=
  (convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mpr h).summable_dist

/-- Any R-superlinearly convergent sequence converges to `xStar`. -/
theorem ConvergesRSuperlinearlyTo.tendsto {x : ℕ → H} {xStar : H}
    (hx : ConvergesRSuperlinearlyTo x xStar) : Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_rootConvergenceFactor_lt_one (by rw [hx]; exact zero_lt_one)

/-- Any sequence converging R-linearly with factor `ρ ∈ (0, 1)` converges to `xStar`. -/
theorem ConvergesRLinearlyWithFactor.tendsto {x : ℕ → H} {xStar : H} {ρ : ℝ}
    (hx : ConvergesRLinearlyWithFactor x xStar ρ) : Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_rootConvergenceFactor_lt_one hx.convergesStrictlyRLinearlyTo.2

/-- Any strictly R-linearly convergent sequence converges to `xStar`. -/
theorem ConvergesStrictlyRLinearlyTo.tendsto {x : ℕ → H} {xStar : H}
    (hx : ConvergesStrictlyRLinearlyTo x xStar) : Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_rootConvergenceFactor_lt_one hx.2

/-- Q-linear convergence with factor `r` bounds the root-convergence factor by
`ENNReal.ofReal r`. -/
theorem ConvergesQLinearlyTo.rootConvergenceFactor_le {x : ℕ → H} {xStar : H} {r : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r) :
    rootConvergenceFactor x xStar ≤ ENNReal.ofReal r := by
  obtain ⟨N, hN⟩ := hx.exists_geometric_tail_bound
  have hrN : 0 < r ^ N := pow_pos hx.1 N
  refine rootConvergenceFactor_le_of_eventually_le_mul_pow hx.1.le
    (C := dist (x N) xStar / r ^ N) (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc
    dist (x (N + m)) xStar
        ≤ r ^ m * dist (x N) xStar := hN m
    _ = (dist (x N) xStar / r ^ N) * r ^ (N + m) := by
          rw [pow_add]
          field_simp [hrN.ne']

/-- Q-linear convergence implies `rootConvergenceFactor x xStar < 1`. -/
theorem ConvergesQLinearlyTo.rootConvergenceFactor_lt_one {x : ℕ → H} {xStar : H} {r : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r) : rootConvergenceFactor x xStar < 1 :=
  convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mp hx.convergesRLinearlyTo

/-- Asymptotic quotient-`limsup` bound (extended-real form): if `0 ≤ r`, `0 < dist (x k) xStar`
eventually, and the `ℝ≥0∞` `limsup` of consecutive error ratios is at most `ENNReal.ofReal r`, then
`rootConvergenceFactor x xStar ≤ ENNReal.ofReal r`. -/
theorem rootConvergenceFactor_le_of_limsup_ennreal_dist_div_le {x : ℕ → H} {xStar : H} {r : ℝ}
    (hr : 0 ≤ r) (hpos : ∀ᶠ k in atTop, 0 < dist (x k) xStar)
    (hlim : Filter.limsup
      (fun k : ℕ ↦ ENNReal.ofReal (dist (x (k + 1)) xStar / dist (x k) xStar)) atTop ≤
        ENNReal.ofReal r) :
    rootConvergenceFactor x xStar ≤ ENNReal.ofReal r := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hr' : 0 < r + (ε : ℝ) := add_pos_of_nonneg_of_pos hr hε_real
  have hlt_lim :
      Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (dist (x (k + 1)) xStar / dist (x k) xStar))
        atTop < ENNReal.ofReal (r + (ε : ℝ)) :=
    lt_of_le_of_lt hlim ((ENNReal.ofReal_lt_ofReal_iff hr').mpr (lt_add_of_pos_right r hε_real))
  have hstep : ∀ᶠ k in atTop, dist (x (k + 1)) xStar ≤ (r + (ε : ℝ)) * dist (x k) xStar := by
    filter_upwards [hpos, Filter.eventually_lt_of_limsup_lt hlt_lim] with k hkpos hklt
    exact (div_le_iff₀ hkpos).mp ((ENNReal.ofReal_lt_ofReal_iff hr').mp hklt).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep
  have hrN : 0 < (r + (ε : ℝ)) ^ N := pow_pos hr' N
  have hle_r' : rootConvergenceFactor x xStar ≤ ENNReal.ofReal (r + (ε : ℝ)) := by
    refine rootConvergenceFactor_le_of_eventually_le_mul_pow hr'.le
      (C := dist (x N) xStar / (r + (ε : ℝ)) ^ N) (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc
      dist (x (N + m)) xStar
          ≤ (r + (ε : ℝ)) ^ m * dist (x N) xStar := dist_le_pow_mul_of_forall_ge hr'.le hN m
      _ = (dist (x N) xStar / (r + (ε : ℝ)) ^ N) * (r + (ε : ℝ)) ^ (N + m) := by
            rw [pow_add]
            field_simp [hrN.ne']
  rwa [ENNReal.ofReal_add hr hε_real.le, ENNReal.ofReal_coe_nnreal] at hle_r'

/-- If `0 ≤ r < 1`, `0 < dist (x k) xStar` eventually, and the `ℝ≥0∞` `limsup` of consecutive
error ratios is at most `ENNReal.ofReal r`, then `rootConvergenceFactor x xStar < 1`. -/
theorem rootConvergenceFactor_lt_one_of_limsup_ennreal_dist_div_le {x : ℕ → H} {xStar : H} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hpos : ∀ᶠ k in atTop, 0 < dist (x k) xStar)
    (hlim : Filter.limsup
      (fun k : ℕ ↦ ENNReal.ofReal (dist (x (k + 1)) xStar / dist (x k) xStar)) atTop ≤
        ENNReal.ofReal r) :
    rootConvergenceFactor x xStar < 1 := by
  refine lt_of_le_of_lt (rootConvergenceFactor_le_of_limsup_ennreal_dist_div_le hr0 hpos hlim) ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1

/-- Guarded real-`limsup` quotient bound: if `0 ≤ r`, `0 < dist (x k) xStar` eventually, the ratio
sequence `dist (x (k + 1)) xStar / dist (x k) xStar` is eventually bounded above in `ℝ`, and its
real `Filter.limsup` is at most `r`, then `rootConvergenceFactor x xStar ≤ ENNReal.ofReal r`. -/
theorem rootConvergenceFactor_le_of_limsup_dist_div_le {x : ℕ → H} {xStar : H} {r : ℝ}
    (hr : 0 ≤ r) (hpos : ∀ᶠ k in atTop, 0 < dist (x k) xStar)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ dist (x (k + 1)) xStar / dist (x k) xStar))
    (hlim : Filter.limsup (fun k : ℕ ↦ dist (x (k + 1)) xStar / dist (x k) xStar) atTop ≤ r) :
    rootConvergenceFactor x xStar ≤ ENNReal.ofReal r := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ dist (x (k + 1)) xStar / dist (x k) xStar) :=
    Filter.IsCoboundedUnder.of_frequently_ge <|
      (Eventually.of_forall fun _ : ℕ ↦ div_nonneg dist_nonneg dist_nonneg).frequently
  refine rootConvergenceFactor_le_of_limsup_ennreal_dist_div_le hr hpos ?_
  rw [← ENNReal.ofReal_limsup hcobdd hbdd]
  exact ENNReal.ofReal_le_ofReal hlim

/-- Guarded real-`limsup` strict root contraction: if `0 ≤ r < 1`, `0 < dist (x k) xStar`
eventually, the consecutive error ratios are eventually bounded above in `ℝ`, and their real
`Filter.limsup` is at most `r`, then `rootConvergenceFactor x xStar < 1`. -/
theorem rootConvergenceFactor_lt_one_of_limsup_dist_div_le {x : ℕ → H} {xStar : H} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hpos : ∀ᶠ k in atTop, 0 < dist (x k) xStar)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ dist (x (k + 1)) xStar / dist (x k) xStar))
    (hlim : Filter.limsup (fun k : ℕ ↦ dist (x (k + 1)) xStar / dist (x k) xStar) atTop ≤ r) :
    rootConvergenceFactor x xStar < 1 := by
  refine lt_of_le_of_lt (rootConvergenceFactor_le_of_limsup_dist_div_le hr0 hpos hbdd hlim) ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1

/-- Every Q-superlinearly convergent sequence is R-superlinearly convergent. -/
theorem ConvergesQSuperlinearlyTo.convergesRSuperlinearlyTo {x : ℕ → H} {xStar : H}
    (hx : ConvergesQSuperlinearlyTo x xStar) : ConvergesRSuperlinearlyTo x xStar := by
  rw [convergesRSuperlinearlyTo_iff]
  by_contra hne
  have hpos : 0 < rootConvergenceFactor x xStar := pos_iff_ne_zero.mpr hne
  have hlt1 : rootConvergenceFactor x xStar < 1 :=
    (hx.convergesQLinearlyTo (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)).rootConvergenceFactor_lt_one
  have htop : rootConvergenceFactor x xStar ≠ ⊤ := ne_top_of_lt hlt1
  let ρ : ℝ := (rootConvergenceFactor x xStar).toReal
  have hρ0 : 0 < ρ := ENNReal.toReal_pos hpos.ne' htop
  have hρ1 : ρ / 2 < 1 := by
    have hlt' := (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt1
    have h1 : ρ < 1 := by simpa [ρ] using hlt'
    linarith
  have hle := (hx.convergesQLinearlyTo (half_pos hρ0) hρ1).rootConvergenceFactor_le
  rw [← ENNReal.ofReal_toReal htop] at hle
  have hle_real : ρ ≤ ρ / 2 := (ENNReal.ofReal_le_ofReal_iff (half_pos hρ0).le).mp hle
  linarith

/-- R-superlinear convergence implies geometric-envelope R-linear convergence
(`ConvergesRLinearlyTo`). -/
theorem ConvergesRSuperlinearlyTo.convergesRLinearlyTo {x : ℕ → H} {xStar : H}
    (hx : ConvergesRSuperlinearlyTo x xStar) : ConvergesRLinearlyTo x xStar :=
  convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mpr (by rw [hx]; exact zero_lt_one)

/-- Strict R-linear convergence (`rootConvergenceFactor ∈ (0, 1)`) implies geometric-envelope
R-linear convergence (`ConvergesRLinearlyTo`). -/
theorem ConvergesStrictlyRLinearlyTo.convergesRLinearlyTo {x : ℕ → H} {xStar : H}
    (hx : ConvergesStrictlyRLinearlyTo x xStar) : ConvergesRLinearlyTo x xStar :=
  convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mpr hx.2

/-- R-linear convergence with exact factor `ρ ∈ (0, 1)` implies `ConvergesRLinearlyTo`. -/
theorem ConvergesRLinearlyWithFactor.convergesRLinearlyTo {x : ℕ → H} {xStar : H} {ρ : ℝ}
    (hx : ConvergesRLinearlyWithFactor x xStar ρ) : ConvergesRLinearlyTo x xStar :=
  hx.convergesStrictlyRLinearlyTo.convergesRLinearlyTo

/-- Geometric-envelope R-linear convergence (`rootConvergenceFactor < 1`) decomposes into strict
Ortega–Rheinboldt R-linear convergence (`rootConvergenceFactor ∈ (0, 1)`) or R-superlinear
convergence (`rootConvergenceFactor = 0`). -/
theorem convergesRLinearlyTo_iff_strictly_or_superlinear {x : ℕ → H} {xStar : H} :
    ConvergesRLinearlyTo x xStar ↔
      ConvergesStrictlyRLinearlyTo x xStar ∨ ConvergesRSuperlinearlyTo x xStar := by
  rw [convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one, convergesStrictlyRLinearlyTo_iff,
    convergesRSuperlinearlyTo_iff]
  constructor
  · intro hlt
    rcases eq_or_lt_of_le (zero_le : 0 ≤ rootConvergenceFactor x xStar) with h0 | hpos
    · exact Or.inr h0.symm
    · exact Or.inl ⟨hpos, hlt⟩
  · rintro (⟨_, hlt⟩ | h0)
    · exact hlt
    · rw [h0]; exact zero_lt_one

/-- Strict R-linear convergence and R-superlinear convergence are mutually exclusive. -/
theorem ConvergesStrictlyRLinearlyTo.not_convergesRSuperlinearlyTo {x : ℕ → H} {xStar : H}
    (hx : ConvergesStrictlyRLinearlyTo x xStar) : ¬ ConvergesRSuperlinearlyTo x xStar :=
  hx.1.ne'

/-- R-linear convergence with an exact factor `ρ ∈ (0, 1)` precludes R-superlinear convergence. -/
theorem ConvergesRLinearlyWithFactor.not_convergesRSuperlinearlyTo
    {x : ℕ → H} {xStar : H} {ρ : ℝ} (hx : ConvergesRLinearlyWithFactor x xStar ρ) :
    ¬ ConvergesRSuperlinearlyTo x xStar :=
  hx.convergesStrictlyRLinearlyTo.not_convergesRSuperlinearlyTo

/-- Strict R-linear convergence precludes Q-superlinear convergence. -/
theorem ConvergesStrictlyRLinearlyTo.not_convergesQSuperlinearlyTo {x : ℕ → H} {xStar : H}
    (hx : ConvergesStrictlyRLinearlyTo x xStar) : ¬ ConvergesQSuperlinearlyTo x xStar :=
  fun hq ↦ hx.not_convergesRSuperlinearlyTo hq.convergesRSuperlinearlyTo

/-- R-linear convergence with an exact factor `ρ ∈ (0, 1)` precludes Q-superlinear convergence. -/
theorem ConvergesRLinearlyWithFactor.not_convergesQSuperlinearlyTo
    {x : ℕ → H} {xStar : H} {ρ : ℝ} (hx : ConvergesRLinearlyWithFactor x xStar ρ) :
    ¬ ConvergesQSuperlinearlyTo x xStar :=
  hx.convergesStrictlyRLinearlyTo.not_convergesQSuperlinearlyTo

/-- R-superlinear convergence holds if and only if the `k`-th root distance sequence
`dist (x k) xStar ^ (1 / k)` tends to `0`. -/
theorem convergesRSuperlinearlyTo_iff_tendsto_root_zero {x : ℕ → H} {xStar : H} :
    ConvergesRSuperlinearlyTo x xStar ↔
      Tendsto (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ))) atTop (𝓝 0) := by
  constructor
  · intro hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : rootConvergenceFactor x xStar < ENNReal.ofReal (ε / 2) := by
      rw [hx]
      exact ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hnn : 0 ≤ dist (x k) xStar ^ (1 / (k : ℝ)) := Real.rpow_nonneg dist_nonneg _
    have hlt_real : dist (x k) xStar ^ (1 / (k : ℝ)) < ε / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp (hN k hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · intro hlim
    rw [convergesRSuperlinearlyTo_iff, rootConvergenceFactor_eq_of_tendsto_root hlim,
      ENNReal.ofReal_zero]

/-- Guarded real-`limsup` characterization of R-superlinear convergence: `x` converges
R-superlinearly to `xStar` if and only if `x → xStar` and the real `limsup` of
`dist (x k) xStar ^ (1 / k)` is `0`. -/
theorem convergesRSuperlinearlyTo_iff_tendsto_and_limsup_zero {x : ℕ → H} {xStar : H} :
    ConvergesRSuperlinearlyTo x xStar ↔
      Tendsto x atTop (𝓝 xStar) ∧
        Filter.limsup (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ))) atTop = 0 := by
  constructor
  · intro hx
    exact ⟨hx.tendsto, (convergesRSuperlinearlyTo_iff_tendsto_root_zero.mp hx).limsup_eq⟩
  · rintro ⟨htend, hlimsup⟩
    rw [convergesRSuperlinearlyTo_iff, rootConvergenceFactor_eq_ofReal_limsup_of_tendsto htend,
      hlimsup, ENNReal.ofReal_zero]

/-- Power-envelope characterization of R-superlinear convergence: `x` converges R-superlinearly to
`xStar` if and only if for every `r > 0`, `dist (x k) xStar ≤ r ^ k` holds eventually. -/
theorem convergesRSuperlinearlyTo_iff_forall_eventually_le_pow {x : ℕ → H} {xStar : H} :
    ConvergesRSuperlinearlyTo x xStar ↔
      ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, dist (x k) xStar ≤ r ^ k := by
  constructor
  · intro hx r hr
    refine eventually_dist_le_pow_of_rootConvergenceFactor_lt ?_
    rw [hx]
    exact ENNReal.ofReal_pos.mpr hr
  · intro hall
    rw [convergesRSuperlinearlyTo_iff]
    by_contra hne
    have hpos : 0 < rootConvergenceFactor x xStar := pos_iff_ne_zero.mpr hne
    have hle1 : rootConvergenceFactor x xStar ≤ 1 := by
      simpa using rootConvergenceFactor_le_of_eventually_le_pow zero_le_one (hall 1 zero_lt_one)
    have htop : rootConvergenceFactor x xStar ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    let ρ : ℝ := (rootConvergenceFactor x xStar).toReal
    have hρ0 : 0 < ρ := ENNReal.toReal_pos hpos.ne' htop
    have hle_half : rootConvergenceFactor x xStar ≤ ENNReal.ofReal (ρ / 2) :=
      rootConvergenceFactor_le_of_eventually_le_pow (half_pos hρ0).le (hall (ρ / 2) (half_pos hρ0))
    rw [← ENNReal.ofReal_toReal htop] at hle_half
    have hcontrad : ρ ≤ ρ / 2 := (ENNReal.ofReal_le_ofReal_iff (half_pos hρ0).le).mp hle_half
    linarith

/-- **Ortega–Rheinboldt Q-superlinear majorant characterization** (strictly positive majorant):
`x` converges R-superlinearly to `xStar` if and only if `dist (x k) xStar` is majorized for all `k`
by a strictly positive scalar sequence `v : ℕ → ℝ` that converges Q-superlinearly to `0`. -/
theorem convergesRSuperlinearlyTo_iff_exists_qSuperlinear_majorant {x : ℕ → H} {xStar : H} :
    ConvergesRSuperlinearlyTo x xStar ↔
      ∃ v : ℕ → ℝ, (∀ k, 0 < v k) ∧ ConvergesQSuperlinearlyTo v 0 ∧
        ∀ k, dist (x k) xStar ≤ v k := by
  constructor
  · intro hx
    have hu : Tendsto (fun j : ℕ ↦ dist (x j) xStar ^ (1 / (j : ℝ))) atTop (𝓝 0) :=
      convergesRSuperlinearlyTo_iff_tendsto_root_zero.mp hx
    let β : ℕ → ℝ := fun j ↦ max (dist (x j) xStar ^ (1 / (j : ℝ))) (1 / ((j : ℝ) + 1))
    have hβ_pos : ∀ j, 0 < β j := fun j ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)) (le_max_right _ _)
    have hβ_lim : Tendsto β atTop (𝓝 0) := by
      simpa [β] using hu.max tendsto_one_div_add_atTop_nhds_zero_nat
    have hβ_bdd : ∀ k, BddAbove (β '' Set.Ici k) := fun k ↦
      hβ_lim.bddAbove_range.mono (Set.image_subset_range β (Set.Ici k))
    let α : ℕ → ℝ := fun k ↦ sSup (β '' Set.Ici k)
    have hβ_le_α : ∀ k, β k ≤ α k := fun k ↦
      le_csSup (hβ_bdd k) ⟨k, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hα_pos : ∀ k, 0 < α k := fun k ↦ lt_of_lt_of_le (hβ_pos k) (hβ_le_α k)
    have hα_anti : Antitone α := fun k₁ k₂ hk ↦
      csSup_le_csSup (hβ_bdd k₁) ⟨β k₂, k₂, Set.mem_Ici.mpr le_rfl, rfl⟩
        (Set.image_mono (Set.Ici_subset_Ici.mpr hk))
    have hα_lim : Tendsto α atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hβ_lim) (ε / 2) (half_pos hε)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle_half : α k ≤ ε / 2 := by
        refine csSup_le ⟨β k, k, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
        rintro _ ⟨j, hj, rfl⟩
        have hdist := hN j (hk.trans hj)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos j)] at hdist
        exact hdist.le
      rw [Real.dist_eq, sub_zero, abs_of_pos (hα_pos k)]
      linarith
    let v : ℕ → ℝ := fun k ↦
      match k with
      | 0 => max (dist (x 0) xStar) 1
      | k + 1 => α (k + 1) ^ (k + 1)
    have hv_pos : ∀ k, 0 < v k := by
      intro k
      cases k with
      | zero => exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      | succ k => exact pow_pos (hα_pos (k + 1)) (k + 1)
    have hv_maj : ∀ k, dist (x k) xStar ≤ v k := by
      intro k
      cases k with
      | zero => exact le_max_left _ _
      | succ k =>
        have hroot_le : dist (x (k + 1)) xStar ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ α (k + 1) :=
          (le_max_left _ _).trans (hβ_le_α (k + 1))
        calc
          dist (x (k + 1)) xStar
              = (dist (x (k + 1)) xStar ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ ((k + 1 : ℕ) : ℝ) :=
                (rpow_inv_natCast_pow_eq dist_nonneg (Nat.succ_le_succ (Nat.zero_le k))).symm
          _ ≤ α (k + 1) ^ ((k + 1 : ℕ) : ℝ) :=
                Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hroot_le (Nat.cast_nonneg _)
          _ = v (k + 1) := Real.rpow_natCast (α (k + 1)) (k + 1)
    have hv_qsup : ConvergesQSuperlinearlyTo v 0 := by
      refine convergesQSuperlinearlyTo_of_eventually_le_mul
        (ε := fun l ↦ α (l + 1)) (hα_lim.comp (tendsto_add_atTop_nat 1)) ?_
      filter_upwards [eventually_ge_atTop 1] with l hl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
      have hpow_le : α (k + 2) ^ (k + 1) ≤ α (k + 1) ^ (k + 1) :=
        pow_le_pow_left₀ (hα_pos (k + 2)).le (hα_anti (Nat.le_succ (k + 1))) (k + 1)
      have hv1 : dist (v (1 + k)) 0 = α (k + 1) ^ (k + 1) := by
        have hp := hv_pos (1 + k)
        rw [Real.dist_eq, sub_zero, abs_of_pos hp]
        simp [v, Nat.add_comm]
      have hv2 : dist (v (1 + k + 1)) 0 = α (k + 2) * α (k + 2) ^ (k + 1) := by
        have hp := hv_pos (1 + k + 1)
        rw [Real.dist_eq, sub_zero, abs_of_pos hp]
        have hidx : 1 + k + 1 = (k + 1) + 1 := by omega
        rw [hidx]
        dsimp [v]
        rw [pow_succ']
      rw [hv1, hv2, show 1 + k + 1 = k + 2 by omega]
      exact mul_le_mul_of_nonneg_left hpow_le (hα_pos (k + 2)).le
    exact ⟨v, hv_pos, hv_qsup, hv_maj⟩
  · rintro ⟨v, hv_pos, hv_qsup, hv_maj⟩
    have hv_rsup : ConvergesRSuperlinearlyTo v 0 := hv_qsup.convergesRSuperlinearlyTo
    have hle : rootConvergenceFactor x xStar ≤ rootConvergenceFactor v 0 := by
      refine rootConvergenceFactor_le_of_eventually_dist_le (Eventually.of_forall fun k ↦ ?_)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hv_pos k)]
      exact hv_maj k
    rw [convergesRSuperlinearlyTo_iff] at hv_rsup ⊢
    exact le_antisymm (hle.trans_eq hv_rsup) zero_le

/-- Nonnegative Q-superlinear majorant characterization of R-superlinear convergence. -/
theorem convergesRSuperlinearlyTo_iff_exists_nonneg_qSuperlinear_majorant
    {x : ℕ → H} {xStar : H} :
    ConvergesRSuperlinearlyTo x xStar ↔
      ∃ v : ℕ → ℝ, (∀ k, 0 ≤ v k) ∧ ConvergesQSuperlinearlyTo v 0 ∧
        ∀ k, dist (x k) xStar ≤ v k := by
  constructor
  · intro hx
    obtain ⟨v, hv_pos, hv_qsup, hv_maj⟩ :=
      convergesRSuperlinearlyTo_iff_exists_qSuperlinear_majorant.mp hx
    exact ⟨v, fun k ↦ (hv_pos k).le, hv_qsup, hv_maj⟩
  · rintro ⟨v, hv_nn, hv_qsup, hv_maj⟩
    have hv_rsup : ConvergesRSuperlinearlyTo v 0 := hv_qsup.convergesRSuperlinearlyTo
    have hle : rootConvergenceFactor x xStar ≤ rootConvergenceFactor v 0 := by
      refine rootConvergenceFactor_le_of_eventually_dist_le (Eventually.of_forall fun k ↦ ?_)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv_nn k)]
      exact hv_maj k
    rw [convergesRSuperlinearlyTo_iff] at hv_rsup ⊢
    exact le_antisymm (hle.trans_eq hv_rsup) zero_le

end EquivalencesAndBridges

section MetricLimits

variable {H : Type*} [MetricSpace H]

/-- Uniqueness of points at which a sequence has root-convergence factor strictly below `1` in a
metric space. -/
theorem eq_of_rootConvergenceFactor_lt_one {x : ℕ → H} {x₁ x₂ : H}
    (h₁ : rootConvergenceFactor x x₁ < 1) (h₂ : rootConvergenceFactor x x₂ < 1) : x₁ = x₂ :=
  tendsto_nhds_unique (tendsto_of_rootConvergenceFactor_lt_one h₁)
    (tendsto_of_rootConvergenceFactor_lt_one h₂)

/-- Uniqueness of R-superlinear limits in a metric space. -/
theorem ConvergesRSuperlinearlyTo.unique_limit {x : ℕ → H} {x₁ x₂ : H}
    (h₁ : ConvergesRSuperlinearlyTo x x₁) (h₂ : ConvergesRSuperlinearlyTo x x₂) : x₁ = x₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Uniqueness of R-linear limits with prescribed root factors in a metric space. -/
theorem ConvergesRLinearlyWithFactor.unique_limit {x : ℕ → H} {x₁ x₂ : H} {ρ₁ ρ₂ : ℝ}
    (h₁ : ConvergesRLinearlyWithFactor x x₁ ρ₁)
    (h₂ : ConvergesRLinearlyWithFactor x x₂ ρ₂) : x₁ = x₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Uniqueness of strict R-linear limits in a metric space. -/
theorem ConvergesStrictlyRLinearlyTo.unique_limit {x : ℕ → H} {x₁ x₂ : H}
    (h₁ : ConvergesStrictlyRLinearlyTo x x₁) (h₂ : ConvergesStrictlyRLinearlyTo x x₂) :
    x₁ = x₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

end MetricLimits

/-! ### Fixed-stride subsequence lower bounds and periodic contraction root factors -/

section SubsequenceAndPeriodic

variable {H : Type*} [PseudoMetricSpace H]

/-- **Fixed-stride subsequence geometric lower bound**: if `0 < m`, `0 < c`, `0 < q`, and
`c * q ^ ℓ ≤ dist (x (m * ℓ)) xStar` eventually, then the root-convergence factor of `x` at
`xStar` is bounded below by `ENNReal.ofReal (q ^ (1 / m))`. -/
theorem le_rootConvergenceFactor_of_subseq_geom_lower {x : ℕ → H} {xStar : H}
    {m : ℕ} {c q : ℝ} (hm : 0 < m) (hc : 0 < c) (hq : 0 < q)
    (hle : ∀ᶠ ℓ in atTop, c * q ^ ℓ ≤ dist (x (m * ℓ)) xStar) :
    ENNReal.ofReal (q ^ (1 / (m : ℝ))) ≤ rootConvergenceFactor x xStar := by
  have hφ : Tendsto (fun ℓ : ℕ ↦ m * ℓ) atTop atTop :=
    Filter.tendsto_atTop_mono (fun ℓ : ℕ ↦ Nat.le_mul_of_pos_left ℓ hm) tendsto_id
  have ht : Tendsto (fun ℓ : ℕ ↦ 1 / ((m * ℓ : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_natCast_atTop_zero.comp hφ
  have hc_lim : Tendsto (fun ℓ : ℕ ↦ c ^ (1 / ((m * ℓ : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow hc.ne').tendsto.comp ht
    rwa [Real.rpow_zero] at h
  have hlhs_lim :
      Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal (c ^ (1 / ((m * ℓ : ℕ) : ℝ)) * q ^ (1 / (m : ℝ))))
        atTop (𝓝 (ENNReal.ofReal (q ^ (1 / (m : ℝ))))) := by
    have hreal :
        Tendsto (fun ℓ : ℕ ↦ c ^ (1 / ((m * ℓ : ℕ) : ℝ)) * q ^ (1 / (m : ℝ)))
          atTop (𝓝 (q ^ (1 / (m : ℝ)))) := by
      simpa only [one_mul] using hc_lim.mul_const (q ^ (1 / (m : ℝ)))
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hsub_le :
      Filter.limsup
          (fun ℓ : ℕ ↦ ENNReal.ofReal (dist (x (m * ℓ)) xStar ^ (1 / ((m * ℓ : ℕ) : ℝ)))) atTop ≤
        rootConvergenceFactor x xStar :=
    limsup_comp_tendsto_atTop_le
      (u := fun k : ℕ ↦ ENNReal.ofReal (dist (x k) xStar ^ (1 / (k : ℝ)))) hφ
  refine (le_of_eq hlhs_lim.limsup_eq.symm).trans (le_trans ?_ hsub_le)
  refine Filter.limsup_le_limsup ?_
  filter_upwards [hle, eventually_ge_atTop 1] with ℓ hℓ hℓ1
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (ℓ : ℝ) * (1 / ((m * ℓ : ℕ) : ℝ)) = 1 / (m : ℝ) := by
    push_cast
    field_simp [hm0, hℓ0]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    c ^ (1 / ((m * ℓ : ℕ) : ℝ)) * q ^ (1 / (m : ℝ))
        = c ^ (1 / ((m * ℓ : ℕ) : ℝ)) * (q ^ ℓ) ^ (1 / ((m * ℓ : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, hexp]
    _ = (c * q ^ ℓ) ^ (1 / ((m * ℓ : ℕ) : ℝ)) :=
          (Real.mul_rpow hc.le (pow_nonneg hq.le ℓ)).symm
    _ ≤ dist (x (m * ℓ)) xStar ^ (1 / ((m * ℓ : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hq.le ℓ)) hℓ (by positivity)

/-- **Fixed-stride geometric obstruction to R-superlinear convergence**: an eventual positive
geometric lower bound along any fixed-stride subsequence `x (m * ℓ)` (`m > 0`) rules out
`ConvergesRSuperlinearlyTo x xStar`. -/
theorem not_convergesRSuperlinearlyTo_of_subseq_geom_lower {x : ℕ → H} {xStar : H}
    {m : ℕ} {c q : ℝ} (hm : 0 < m) (hc : 0 < c) (hq : 0 < q)
    (hle : ∀ᶠ ℓ in atTop, c * q ^ ℓ ≤ dist (x (m * ℓ)) xStar) :
    ¬ ConvergesRSuperlinearlyTo x xStar := by
  rw [convergesRSuperlinearlyTo_iff]
  have hpos : 0 < ENNReal.ofReal (q ^ (1 / (m : ℝ))) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hq _)
  exact (lt_of_lt_of_le hpos (le_rootConvergenceFactor_of_subseq_geom_lower hm hc hq hle)).ne'

private lemma dist_periodic_mul_eq_pow_mul {x : ℕ → H} {xStar : H} {m : ℕ} {q : ℝ}
    (hrec : ∀ k, dist (x (k + m)) xStar = q * dist (x k) xStar) (r ℓ : ℕ) :
    dist (x (m * ℓ + r)) xStar = q ^ ℓ * dist (x r) xStar := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hidx : m * (ℓ + 1) + r = (m * ℓ + r) + m := by ring
    rw [hidx, hrec, ih, pow_succ', mul_assoc]

/-- **Exact `k`-th root limit for `m`-step scaled sequences**: if `dist (x (k + m)) xStar = q *
dist (x k) xStar` with `0 < m`, `0 < q`, and `0 < dist (x r) xStar` for all `r < m`, then
`dist (x k) xStar ^ (1 / k)` converges to `q ^ (1 / m)`. -/
theorem tendsto_root_of_periodic_dist_mul {x : ℕ → H} {xStar : H} {m : ℕ} {q : ℝ}
    (hm : 0 < m) (hq : 0 < q)
    (hrec : ∀ k, dist (x (k + m)) xStar = q * dist (x k) xStar)
    (hpos : ∀ r < m, 0 < dist (x r) xStar) :
    Tendsto (fun k : ℕ ↦ dist (x k) xStar ^ (1 / (k : ℝ))) atTop (𝓝 (q ^ (1 / (m : ℝ)))) := by
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  let cMin : ℝ := (Finset.range m).inf' hne (fun r ↦ dist (x r) xStar)
  let cMax : ℝ := (Finset.range m).sup' hne (fun r ↦ dist (x r) xStar)
  have hcMin : 0 < cMin :=
    (Finset.lt_inf'_iff hne).mpr fun r hr ↦ hpos r (Finset.mem_range.mp hr)
  have h0mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  have hcMax : 0 < cMax := lt_of_lt_of_le hcMin
    ((Finset.inf'_le _ h0mem).trans (Finset.le_sup' (fun r ↦ dist (x r) xStar) h0mem))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_mul_pow_div_rpow_inv hm hcMin hq)
    (tendsto_mul_pow_div_rpow_inv hm hcMax hq) (fun k ↦ ?_) (fun k ↦ ?_)
  · have hmem : k % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt k hm)
    have hdk : dist (x k) xStar = q ^ (k / m) * dist (x (k % m)) xStar := by
      conv_lhs => rw [← Nat.div_add_mod k m]
      exact dist_periodic_mul_eq_pow_mul hrec (k % m) (k / m)
    have hlow : cMin * q ^ (k / m) ≤ dist (x k) xStar := by
      rw [hdk, mul_comm (q ^ (k / m))]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ hmem) (pow_nonneg hq.le _)
    exact Real.rpow_le_rpow (mul_nonneg hcMin.le (pow_nonneg hq.le _)) hlow (by positivity)
  · have hmem : k % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt k hm)
    have hdk : dist (x k) xStar = q ^ (k / m) * dist (x (k % m)) xStar := by
      conv_lhs => rw [← Nat.div_add_mod k m]
      exact dist_periodic_mul_eq_pow_mul hrec (k % m) (k / m)
    have hhigh : dist (x k) xStar ≤ cMax * q ^ (k / m) := by
      rw [hdk, mul_comm]
      exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun r ↦ dist (x r) xStar) hmem)
        (pow_nonneg hq.le _)
    exact Real.rpow_le_rpow dist_nonneg hhigh (by positivity)

/-- Exact root-convergence factor `ENNReal.ofReal (q ^ (1 / m))` for an `m`-step scaled sequence
with positive initial cycle errors. -/
theorem rootConvergenceFactor_eq_of_periodic_dist_mul {x : ℕ → H} {xStar : H} {m : ℕ} {q : ℝ}
    (hm : 0 < m) (hq : 0 < q)
    (hrec : ∀ k, dist (x (k + m)) xStar = q * dist (x k) xStar)
    (hpos : ∀ r < m, 0 < dist (x r) xStar) :
    rootConvergenceFactor x xStar = ENNReal.ofReal (q ^ (1 / (m : ℝ))) :=
  rootConvergenceFactor_eq_of_tendsto_root (tendsto_root_of_periodic_dist_mul hm hq hrec hpos)

/-- If `dist (x (k + m)) xStar = q * dist (x k) xStar` with `0 < m`, `0 < q < 1`, and positive
initial cycle errors `0 < dist (x r) xStar` for `r < m`, then `x` converges R-linearly to `xStar`
with exact factor `q ^ (1 / m)`. -/
theorem convergesRLinearlyWithFactor_of_periodic_dist_mul {x : ℕ → H} {xStar : H} {m : ℕ} {q : ℝ}
    (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1)
    (hrec : ∀ k, dist (x (k + m)) xStar = q * dist (x k) xStar)
    (hpos : ∀ r < m, 0 < dist (x r) xStar) :
    ConvergesRLinearlyWithFactor x xStar (q ^ (1 / (m : ℝ))) :=
  ⟨Real.rpow_pos_of_pos hq0 _,
    Real.rpow_lt_one hq0.le hq1 (one_div_pos.mpr (Nat.cast_pos.mpr hm)),
    rootConvergenceFactor_eq_of_periodic_dist_mul hm hq0 hrec hpos⟩

end SubsequenceAndPeriodic

/-! ### Seminormed and normed group specializations -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Translation invariance of `rootConvergenceFactor` between `x` at `xStar` and the error sequence
`fun k ↦ x k - xStar` at `0`. -/
@[simp]
theorem rootConvergenceFactor_sub_zero (x : ℕ → E) (xStar : E) :
    rootConvergenceFactor (fun k ↦ x k - xStar) 0 = rootConvergenceFactor x xStar := by
  rw [rootConvergenceFactor_def, rootConvergenceFactor_def]
  congr 1
  ext k
  rw [dist_zero_right, dist_eq_norm]

/-- Translation invariance of `ConvergesRSuperlinearlyTo` between `x` at `xStar` and
`fun k ↦ x k - xStar` at `0`. -/
theorem convergesRSuperlinearlyTo_sub_zero_iff {x : ℕ → E} {xStar : E} :
    ConvergesRSuperlinearlyTo (fun k ↦ x k - xStar) 0 ↔ ConvergesRSuperlinearlyTo x xStar := by
  simp only [convergesRSuperlinearlyTo_iff, rootConvergenceFactor_sub_zero]

/-- Translation invariance of `ConvergesRLinearlyWithFactor` between `x` at `xStar` and
`fun k ↦ x k - xStar` at `0`. -/
theorem convergesRLinearlyWithFactor_sub_zero_iff {x : ℕ → E} {xStar : E} {ρ : ℝ} :
    ConvergesRLinearlyWithFactor (fun k ↦ x k - xStar) 0 ρ ↔
      ConvergesRLinearlyWithFactor x xStar ρ := by
  simp only [convergesRLinearlyWithFactor_iff, rootConvergenceFactor_sub_zero]

/-- Translation invariance of `ConvergesStrictlyRLinearlyTo` between `x` at `xStar` and
`fun k ↦ x k - xStar` at `0`. -/
theorem convergesStrictlyRLinearlyTo_sub_zero_iff {x : ℕ → E} {xStar : E} :
    ConvergesStrictlyRLinearlyTo (fun k ↦ x k - xStar) 0 ↔
      ConvergesStrictlyRLinearlyTo x xStar := by
  simp only [convergesStrictlyRLinearlyTo_iff, rootConvergenceFactor_sub_zero]

/-- Subsequence geometric norm lower bound at `0` in a seminormed group. -/
theorem le_rootConvergenceFactor_zero_of_subseq_norm_geom_lower {e : ℕ → E}
    {m : ℕ} {c q : ℝ} (hm : 0 < m) (hc : 0 < c) (hq : 0 < q)
    (hle : ∀ᶠ ℓ in atTop, c * q ^ ℓ ≤ ‖e (m * ℓ)‖) :
    ENNReal.ofReal (q ^ (1 / (m : ℝ))) ≤ rootConvergenceFactor e 0 :=
  le_rootConvergenceFactor_of_subseq_geom_lower hm hc hq
    (by simpa only [dist_zero_right] using hle)

/-- Fixed-stride geometric norm obstruction to R-superlinear convergence to `0`. -/
theorem not_convergesRSuperlinearlyTo_zero_of_subseq_norm_geom_lower {e : ℕ → E}
    {m : ℕ} {c q : ℝ} (hm : 0 < m) (hc : 0 < c) (hq : 0 < q)
    (hle : ∀ᶠ ℓ in atTop, c * q ^ ℓ ≤ ‖e (m * ℓ)‖) :
    ¬ ConvergesRSuperlinearlyTo e 0 :=
  not_convergesRSuperlinearlyTo_of_subseq_geom_lower hm hc hq
    (by simpa only [dist_zero_right] using hle)

/-- Exact `k`-th root norm limit `q ^ (1 / m)` for an `m`-step norm-scaled sequence in a
seminormed group. -/
theorem tendsto_root_zero_of_periodic_norm_mul {e : ℕ → E} {m : ℕ} {q : ℝ}
    (hm : 0 < m) (hq : 0 < q)
    (hrec : ∀ k, ‖e (k + m)‖ = q * ‖e k‖)
    (hpos : ∀ r < m, 0 < ‖e r‖) :
    Tendsto (fun k : ℕ ↦ ‖e k‖ ^ (1 / (k : ℝ))) atTop (𝓝 (q ^ (1 / (m : ℝ)))) := by
  simpa only [dist_zero_right] using
    tendsto_root_of_periodic_dist_mul (x := e) (xStar := 0) hm hq
      (by simpa only [dist_zero_right] using hrec)
      (by simpa only [dist_zero_right] using hpos)

/-- Exact root-convergence factor at `0` for an `m`-step norm-scaled sequence. -/
theorem rootConvergenceFactor_zero_of_periodic_norm_mul {e : ℕ → E} {m : ℕ} {q : ℝ}
    (hm : 0 < m) (hq : 0 < q)
    (hrec : ∀ k, ‖e (k + m)‖ = q * ‖e k‖)
    (hpos : ∀ r < m, 0 < ‖e r‖) :
    rootConvergenceFactor e 0 = ENNReal.ofReal (q ^ (1 / (m : ℝ))) :=
  rootConvergenceFactor_eq_of_periodic_dist_mul hm hq
    (by simpa only [dist_zero_right] using hrec)
    (by simpa only [dist_zero_right] using hpos)

/-- R-linear convergence to `0` with exact factor `q ^ (1 / m)` for an `m`-step norm-scaled
sequence with `0 < q < 1` and positive initial cycle norms. -/
theorem convergesRLinearlyWithFactor_zero_of_periodic_norm_mul {e : ℕ → E} {m : ℕ} {q : ℝ}
    (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1)
    (hrec : ∀ k, ‖e (k + m)‖ = q * ‖e k‖)
    (hpos : ∀ r < m, 0 < ‖e r‖) :
    ConvergesRLinearlyWithFactor e 0 (q ^ (1 / (m : ℝ))) :=
  convergesRLinearlyWithFactor_of_periodic_dist_mul hm hq0 hq1
    (by simpa only [dist_zero_right] using hrec)
    (by simpa only [dist_zero_right] using hpos)

/-- Single-step (`m = 1`) exact norm contraction `‖e (k + 1)‖ = ρ * ‖e k‖` with `0 < ρ < 1` and
`‖e 0‖ ≠ 0` implies R-linear convergence to `0` with exact factor `ρ`. -/
theorem convergesRLinearlyWithFactor_zero_of_norm_succ_eq_mul {e : ℕ → E} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (he0 : ‖e 0‖ ≠ 0)
    (hrec : ∀ k, ‖e (k + 1)‖ = ρ * ‖e k‖) :
    ConvergesRLinearlyWithFactor e 0 ρ := by
  have h1 := convergesRLinearlyWithFactor_zero_of_periodic_norm_mul zero_lt_one hρ0 hρ1 hrec
    fun r hr ↦ by
      obtain rfl : r = 0 := by omega
      exact lt_of_le_of_ne (norm_nonneg _) he0.symm
  simpa using h1

/-- Single-step (`m = 1`) positive norm scaling `‖e (k + 1)‖ = ρ * ‖e k‖` with `0 < ρ` and
`‖e 0‖ ≠ 0` precludes R-superlinear convergence to `0`. -/
theorem not_convergesRSuperlinearlyTo_zero_of_norm_succ_eq_mul {e : ℕ → E} {ρ : ℝ}
    (hρ0 : 0 < ρ) (he0 : ‖e 0‖ ≠ 0)
    (hrec : ∀ k, ‖e (k + 1)‖ = ρ * ‖e k‖) :
    ¬ ConvergesRSuperlinearlyTo e 0 := by
  have he0_pos : 0 < ‖e 0‖ := lt_of_le_of_ne (norm_nonneg _) he0.symm
  refine not_convergesRSuperlinearlyTo_zero_of_subseq_norm_geom_lower zero_lt_one he0_pos hρ0 ?_
  refine Eventually.of_forall fun ℓ ↦ le_of_eq ?_
  have hpow := dist_periodic_mul_eq_pow_mul (x := e) (xStar := 0) (m := 1) (q := ρ)
    (by simpa only [dist_zero_right] using hrec) 0 ℓ
  simpa [dist_zero_right, mul_comm] using hpow.symm

end Seminormed

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Periodic scalar contraction `e (k + m) = q • e k` (`0 < m`, `0 < q < 1`) with nonzero initial
cycle vectors `e r ≠ 0` (`r < m`) yields `ConvergesRLinearlyWithFactor e 0 (q ^ (1 / m))`. -/
theorem convergesRLinearlyWithFactor_zero_of_periodic_smul {e : ℕ → E} {m : ℕ} {q : ℝ}
    (hm : 0 < m) (hq0 : 0 < q) (hq1 : q < 1)
    (hrec : ∀ k, e (k + m) = q • e k)
    (hne : ∀ r < m, e r ≠ 0) :
    ConvergesRLinearlyWithFactor e 0 (q ^ (1 / (m : ℝ))) :=
  convergesRLinearlyWithFactor_zero_of_periodic_norm_mul hm hq0 hq1
    (fun k ↦ by rw [hrec k, norm_smul, Real.norm_of_nonneg hq0.le])
    (fun r hr ↦ norm_pos_iff.mpr (hne r hr))

end NormedSpace

/-! ### Concrete sharpness witnesses on `ℝ` -/

section Witnesses

/-- For every `q > 0`, the geometric sequence `fun k ↦ q ^ k` has root-convergence factor
`ENNReal.ofReal q` at `0`. -/
theorem rootConvergenceFactor_pow {q : ℝ} (hq : 0 < q) :
    rootConvergenceFactor (fun k : ℕ ↦ q ^ k) 0 = ENNReal.ofReal q := by
  have h1 := rootConvergenceFactor_zero_of_periodic_norm_mul
    (e := fun k : ℕ ↦ q ^ k) zero_lt_one hq
    (fun k ↦ by simp [pow_succ', abs_of_pos hq])
    (fun r hr ↦ by
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero, norm_one]
      exact zero_lt_one)
  simpa using h1

/-- For `0 < q < 1`, `fun k ↦ q ^ k` converges R-linearly to `0` with exact factor `q`. -/
theorem convergesRLinearlyWithFactor_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ConvergesRLinearlyWithFactor (fun k : ℕ ↦ q ^ k) 0 q :=
  ⟨hq0, hq1, rootConvergenceFactor_pow hq0⟩

/-- For every `k ≥ 1`, the `k`-th root of `|(1 / 2) ^ k|` equals `1 / 2`. -/
theorem abs_half_pow_rpow_inv {k : ℕ} (hk : 1 ≤ k) :
    |((1 / 2 : ℝ) ^ k)| ^ (1 / (k : ℝ)) = 1 / 2 := by
  rw [abs_of_pos (by positivity)]
  exact pow_rpow_inv_natCast_eq (by positivity) hk

/-- Positive witness: `fun k ↦ (1 / 2 : ℝ) ^ k` converges R-linearly to `0` with exact factor
`1 / 2`. -/
theorem convergesRLinearlyWithFactor_half_pow :
    ConvergesRLinearlyWithFactor (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 (1 / 2) :=
  convergesRLinearlyWithFactor_pow (by norm_num) (by norm_num)

/-- Positive witness: `fun k ↦ (1 / 2 : ℝ) ^ k` converges strictly R-linearly to `0`. -/
theorem convergesStrictlyRLinearlyTo_half_pow :
    ConvergesStrictlyRLinearlyTo (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 :=
  convergesRLinearlyWithFactor_half_pow.convergesStrictlyRLinearlyTo

/-- Negative witness: `fun k ↦ (1 / 2 : ℝ) ^ k` does **not** converge R-superlinearly to `0`. -/
theorem not_convergesRSuperlinearlyTo_half_pow :
    ¬ ConvergesRSuperlinearlyTo (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 :=
  convergesRLinearlyWithFactor_half_pow.not_convergesRSuperlinearlyTo

/-- Stalled superlinear witness sequence on `ℝ`: `stalledSuperlinearSeq (2 * m) =
stalledSuperlinearSeq (2 * m + 1) = (1 / 2) ^ ((2 * m) ^ 2)`. -/
noncomputable def stalledSuperlinearSeq (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((2 * (k / 2)) ^ 2)

/-- Definitional equality unfolding `Optimization.stalledSuperlinearSeq`. -/
lemma stalledSuperlinearSeq_def (k : ℕ) :
    stalledSuperlinearSeq k = (1 / 2 : ℝ) ^ ((2 * (k / 2)) ^ 2) :=
  rfl

/-- Evaluation of `stalledSuperlinearSeq` at even indices `2 * m`. -/
@[simp, grind =]
theorem stalledSuperlinearSeq_two_mul (m : ℕ) :
    stalledSuperlinearSeq (2 * m) = (1 / 2 : ℝ) ^ ((2 * m) ^ 2) := by
  simp [stalledSuperlinearSeq_def]

/-- Evaluation of `stalledSuperlinearSeq` at odd indices `2 * m + 1`. -/
@[simp, grind =]
theorem stalledSuperlinearSeq_two_mul_add_one (m : ℕ) :
    stalledSuperlinearSeq (2 * m + 1) = (1 / 2 : ℝ) ^ ((2 * m) ^ 2) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [stalledSuperlinearSeq_def, hdiv]

/-- `stalledSuperlinearSeq` converges R-superlinearly to `0`. -/
theorem convergesRSuperlinearlyTo_stalledSuperlinearSeq :
    ConvergesRSuperlinearlyTo stalledSuperlinearSeq 0 := by
  rw [convergesRSuperlinearlyTo_iff_tendsto_root_zero]
  have hdiv_atTop : Tendsto (fun k : ℕ ↦ k / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k / 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hdiv_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg dist_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hexp : k * (k / 2) ≤ (2 * (k / 2)) ^ 2 := by
    have hq : 1 ≤ k / 2 := by omega
    have hle3 : k ≤ 3 * (k / 2) := by omega
    calc
      k * (k / 2) ≤ (3 * (k / 2)) * (k / 2) := Nat.mul_le_mul_right _ hle3
      _ ≤ 4 * (k / 2) ^ 2 := by nlinarith
      _ = (2 * (k / 2)) ^ 2 := by ring
  have hpos : 0 < stalledSuperlinearSeq k := by
    rw [stalledSuperlinearSeq_def]
    positivity
  have hval_le : dist (stalledSuperlinearSeq k) 0 ≤ ((1 / 2 : ℝ) ^ (k / 2)) ^ k := by
    have hpow_eq : ((1 / 2 : ℝ) ^ (k / 2)) ^ k = (1 / 2 : ℝ) ^ (k * (k / 2)) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos, stalledSuperlinearSeq_def, hpow_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  calc
    dist (stalledSuperlinearSeq k) 0 ^ (1 / (k : ℝ))
        ≤ (((1 / 2 : ℝ) ^ (k / 2)) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow dist_nonneg hval_le (by positivity)
    _ = (1 / 2 : ℝ) ^ (k / 2) :=
          pow_rpow_inv_natCast_eq (by positivity) (by omega)

/-- `stalledSuperlinearSeq` fails Q-linear convergence to `0` for every factor `r : ℝ`, because
every even-to-odd step leaves the error unchanged. -/
theorem not_convergesQLinearlyTo_stalledSuperlinearSeq (r : ℝ) :
    ¬ ConvergesQLinearlyTo stalledSuperlinearSeq 0 r := by
  intro hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hq.2.2
  have hstep := hN (2 * N) (by omega)
  rw [stalledSuperlinearSeq_two_mul_add_one, stalledSuperlinearSeq_two_mul] at hstep
  have hpos : (0 : ℝ) < dist ((1 / 2 : ℝ) ^ ((2 * N) ^ 2)) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    positivity
  have h1le : 1 ≤ r := le_of_mul_le_mul_right (by simpa using hstep) hpos
  linarith [hq.2.1]

private lemma ratio_stalledSuperlinearSeq_le_one (k : ℕ) :
    |stalledSuperlinearSeq (k + 1)| / |stalledSuperlinearSeq k| ≤ 1 := by
  have hk_pos : 0 < stalledSuperlinearSeq k := by rw [stalledSuperlinearSeq_def]; positivity
  have hk1_pos : 0 < stalledSuperlinearSeq (k + 1) := by rw [stalledSuperlinearSeq_def]; positivity
  rw [abs_of_pos hk1_pos, abs_of_pos hk_pos, div_le_one hk_pos, stalledSuperlinearSeq_def,
    stalledSuperlinearSeq_def]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_left (by omega) 2)

/-- Consecutive magnitude ratios of `stalledSuperlinearSeq` are bounded above in `ℝ`. -/
theorem isBoundedUnder_ratio_stalledSuperlinearSeq :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ |stalledSuperlinearSeq (k + 1)| / |stalledSuperlinearSeq k|) :=
  Filter.isBoundedUnder_of_eventually_le (Eventually.of_forall ratio_stalledSuperlinearSeq_le_one)

/-- The `ℝ≥0∞`-valued `limsup` of consecutive magnitude ratios of `stalledSuperlinearSeq` is `1`. -/
theorem limsup_ennreal_ratio_stalledSuperlinearSeq :
    Filter.limsup
      (fun k : ℕ ↦ ENNReal.ofReal (|stalledSuperlinearSeq (k + 1)| / |stalledSuperlinearSeq k|))
        atTop = 1 := by
  refine le_antisymm ?_ ?_
  · refine Filter.limsup_le_of_le ?_ (Eventually.of_forall fun k ↦ ?_)
    · isBoundedDefault
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (ratio_stalledSuperlinearSeq_le_one k)
  · refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N, ?_, ?_⟩)
    · omega
    · have hne : |stalledSuperlinearSeq (2 * N)| ≠ 0 :=
        abs_ne_zero.mpr (by rw [stalledSuperlinearSeq_def]; positivity)
      have heq : stalledSuperlinearSeq (2 * N + 1) = stalledSuperlinearSeq (2 * N) := by
        rw [stalledSuperlinearSeq_two_mul_add_one, stalledSuperlinearSeq_two_mul]
      rw [heq, div_self hne, ENNReal.ofReal_one]

/-- The real `Filter.limsup` of consecutive magnitude ratios of `stalledSuperlinearSeq` is `1`. -/
theorem limsup_ratio_stalledSuperlinearSeq :
    Filter.limsup (fun k : ℕ ↦ |stalledSuperlinearSeq (k + 1)| / |stalledSuperlinearSeq k|)
      atTop = 1 := by
  let u : ℕ → ℝ := fun k ↦ |stalledSuperlinearSeq (k + 1)| / |stalledSuperlinearSeq k|
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    Filter.IsCoboundedUnder.of_frequently_ge (Eventually.of_forall hu_nn).frequently
  have hofReal : ENNReal.ofReal (Filter.limsup u atTop) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_limsup hcobdd isBoundedUnder_ratio_stalledSuperlinearSeq, ENNReal.ofReal_one]
    exact limsup_ennreal_ratio_stalledSuperlinearSeq
  have hls_nn : 0 ≤ Filter.limsup u atTop :=
    Filter.le_limsup_of_frequently_le (Eventually.of_forall hu_nn).frequently
      isBoundedUnder_ratio_stalledSuperlinearSeq
  exact (ENNReal.ofReal_eq_ofReal_iff hls_nn zero_le_one).mp hofReal

/-- Sharpness separation between R-superlinear and Q-linear convergence: there exists a scalar
sequence converging R-superlinearly to `0` that is not Q-linearly convergent for any `r : ℝ`. -/
theorem exists_convergesRSuperlinearlyTo_and_not_convergesQLinearlyTo :
    ∃ x : ℕ → ℝ, ConvergesRSuperlinearlyTo x 0 ∧ ∀ r : ℝ, ¬ ConvergesQLinearlyTo x 0 r :=
  ⟨stalledSuperlinearSeq, convergesRSuperlinearlyTo_stalledSuperlinearSeq,
    not_convergesQLinearlyTo_stalledSuperlinearSeq⟩

/-- For every `k ≥ 1`, the `k`-th root of `|2 ^ (k ^ 2)|` equals `2 ^ k`. -/
theorem abs_two_pow_sq_rpow_inv {k : ℕ} (hk : 1 ≤ k) :
    |((2 : ℝ) ^ (k ^ 2))| ^ (1 / (k : ℝ)) = (2 : ℝ) ^ k := by
  rw [abs_of_pos (by positivity), sq, pow_mul]
  exact pow_rpow_inv_natCast_eq (by positivity) hk

/-- On the unbounded witness `k ↦ 2 ^ (k ^ 2)`, the `k`-th roots `|2 ^ (k ^ 2)| ^ (1 / k)` diverge
to `+∞` (`atTop`). -/
theorem tendsto_root_two_pow_sq_atTop :
    Tendsto (fun k : ℕ ↦ |((2 : ℝ) ^ (k ^ 2))| ^ (1 / (k : ℝ))) atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [abs_two_pow_sq_rpow_inv hk]
  exact_mod_cast k.lt_two_pow_self.le

/-- Unbounded superexponential witness: `fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)` has `ℝ≥0∞`-valued
`rootConvergenceFactor` equal to `⊤`. -/
theorem rootConvergenceFactor_two_pow_sq :
    rootConvergenceFactor (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) 0 = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun B ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (B : ℝ)
  have hfreq :
      ∃ᶠ k : ℕ in atTop,
        (B : ℝ≥0∞) ≤ ENNReal.ofReal (dist ((2 : ℝ) ^ (k ^ 2)) 0 ^ (1 / (k : ℝ))) := by
    refine (eventually_ge_atTop (max N 1)).frequently.mono fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
    have hkN : N ≤ k := (le_max_left N 1).trans hk
    have hroot : dist ((2 : ℝ) ^ (k ^ 2)) 0 ^ (1 / (k : ℝ)) = (2 : ℝ) ^ k := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ (k ^ 2) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos hp, sq, pow_mul]
      exact pow_rpow_inv_natCast_eq (by positivity) hk1
    rw [hroot, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
    linarith
  exact Filter.le_limsup_of_frequently_le hfreq

/-- `fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)` does not converge R-superlinearly to `0`. -/
theorem not_convergesRSuperlinearlyTo_two_pow_sq :
    ¬ ConvergesRSuperlinearlyTo (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) 0 := by
  rw [convergesRSuperlinearlyTo_iff, rootConvergenceFactor_two_pow_sq]
  exact ENNReal.top_ne_zero

/-- Totalization-pitfall benchmark: on the unbounded sequence `fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)`,
Mathlib's unguarded real `Filter.limsup` of `dist (x k) 0 ^ (1 / k)` evaluates to `0` (via
`sInf ∅ = 0`), contrasting with `rootConvergenceFactor_two_pow_sq` (`= ⊤`). -/
theorem real_limsup_root_two_pow_sq_eq_zero :
    Filter.limsup (fun k : ℕ ↦ dist ((2 : ℝ) ^ (k ^ 2)) 0 ^ (1 / (k : ℝ))) atTop = 0 := by
  rw [Filter.limsup_eq]
  have hempty :
      { a : ℝ | ∀ᶠ k : ℕ in atTop, dist ((2 : ℝ) ^ (k ^ 2)) 0 ^ (1 / (k : ℝ)) ≤ a } = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp ha
    obtain ⟨M, hM⟩ := exists_nat_gt a
    let k : ℕ := max (max N M) 1
    have hk1 : 1 ≤ k := le_max_right _ 1
    have hkN : N ≤ k := (le_max_left N M).trans (le_max_left _ 1)
    have hkM : M ≤ k := (le_max_right N M).trans (le_max_left _ 1)
    have hle := hN k hkN
    have hp : (0 : ℝ) < (2 : ℝ) ^ (k ^ 2) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hp, sq, pow_mul,
      pow_rpow_inv_natCast_eq (by positivity) hk1] at hle
    have hlt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
    have hMk : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkM
    linarith
  rw [hempty, Real.sInf_empty]

end Witnesses

end Optimization
